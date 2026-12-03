import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices

/-! Classify the marked triples for the fixed six-heavy-line layout. Four interchangeable
points normalize the triples through point zero. Every remaining positive edge
branches over its compatible triangles. The 568 complete choices are identified
with the 50 registered representatives by explicit point and line permutations. -/

namespace MarkedExteriorPairs
open private Valid from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
abbrev R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
abbrev P := Fin 19 ⊕ Fin 92
abbrev Model := R → P → Bool
abbrev heavy (a : Fin 6) : R := .inl a
abbrev med (b : Fin 37) : R := .inr (.inl b)
theorem unique_intersection {M : Model} (h : Valid M) {l k : R} (ne : l ≠ k)
    {p q : P} (hlp : M l p = true) (hkp : M k p = true)
    (hlq : M l q = true) (hkq : M k q = true) : p=q := by
  obtain ⟨_,_,only⟩ := h.2.2.1 l k ne
  exact (only _ ⟨hlp,hkp⟩).trans (only _ ⟨hlq,hkq⟩).symm
end MarkedExteriorPairs

namespace KernelRup

structure Clause where
  pos : Nat
  neg : Nat

def Clause.Sat (c : Clause) (a : Nat → Bool) : Prop :=
  (∃ i, c.pos.testBit i = true ∧ a i = true) ∨
    (∃ i, c.neg.testBit i = true ∧ a i = false)

def InSet (a : Nat → Bool) (sign : Bool) (set : Nat) : Prop :=
  ∀ i, set.testBit i = true → a i = sign

def subset (s t : Nat) : Bool := (s &&& t) == s

theorem subset_bit {s t : Nat} (h : subset s t = true) {i} (hi : s.testBit i = true) :
    t.testBit i = true := by
  have eq : s &&& t = s := by simpa [subset] using h
  have := congrArg (fun n : Nat => n.testBit i) eq
  simpa [hi] using this


end KernelRup

namespace MarkedTripleDesign
open Finset MarkedExteriorPairs
open private layout representativeRow markedMiddle Valid HasLayout Recorded column from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
abbrev Point := Fin 19
abbrev Triple := Finset Point
abbrev Family := Finset Triple
def free (p q : Point) := Disjoint (layout p) (layout q)
instance (p q : Point) : Decidable (free p q) := by unfold free; infer_instance
structure Design (F : Family) : Prop where
  count : F.card = 37
  size : ∀ t ∈ F, t.card = 3
  pair : ∀ p q : Point, p ≠ q →
    (F.filter (fun t => p ∈ t ∧ q ∈ t)).card = if free p q then 1 else 0
  degree : ∀ p : Point, (F.filter (fun t => p ∈ t)).card + 2 * (layout p).card = 9
def actual (M : Model) : Family := univ.image (markedMiddle M)
private theorem marked_injective {M : Model} (vm : Valid M) : Function.Injective (markedMiddle M) := by
  intro a b same
  by_contra ne
  have card : (markedMiddle M a).card = 3 := vm.2.2.2.2.2.1 a
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < (markedMiddle M a).card by omega)
  have hp' := same ▸ hp
  have hq' := same ▸ hq
  have uniq := unique_intersection vm (l := med a) (k := med b) (by simpa using ne)
    (mem_filter.mp hp).2 (mem_filter.mp hp').2 (mem_filter.mp hq).2 (mem_filter.mp hq').2
  exact pq (Sum.inl.inj uniq)
private theorem card_actual {M : Model} (vm : Valid M) (pred : Triple → Prop) [DecidablePred pred] :
    ((actual M).filter pred).card = (univ.filter fun b => pred (markedMiddle M b)).card := by
  have e : (actual M).filter pred = (univ.filter fun b => pred (markedMiddle M b)).image (markedMiddle M) := by
    ext t
    simp only [actual,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,ok⟩
      exact ⟨a,ok,rfl⟩
    · rintro ⟨a,ok,rfl⟩
      exact ⟨⟨a,rfl⟩,ok⟩
  rw [e,card_image_of_injective _ (marked_injective vm)]
theorem design {M : Model} (hm : HasLayout M) : Design (actual M) := by
  obtain ⟨vm,chart⟩ := hm
  have onHeavy (a : Fin 6) (p : Point) : a ∈ layout p ↔ M (heavy a) (.inl p) = true := by
    rw [← chart p]
    simp [column]
  refine ⟨?_,?_,?_,?_⟩
  · simp [actual,card_image_of_injective _ (marked_injective vm)]
  · intro t ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    exact vm.2.2.2.2.2.1 b
  · intro p q ne
    rw [card_actual vm]
    let bs := univ.filter (fun b => p ∈ markedMiddle M b ∧ q ∈ markedMiddle M b)
    obtain ⟨l,both,unique⟩ := vm.2.2.2.1 (.inl p) (.inl q) (by simpa using ne)
    have atMost (b : Fin 37) (hb : b ∈ bs) : med b = l := by
      obtain ⟨bp,bq⟩ := (mem_filter.mp hb).2
      exact unique _ ⟨(mem_filter.mp bp).2,(mem_filter.mp bq).2⟩
    change bs.card = if free p q then 1 else 0
    split
    next apart =>
      cases l with
      | inl a => exact False.elim (disjoint_left.mp apart ((onHeavy a p).mpr both.1) ((onHeavy a q).mpr both.2))
      | inr r =>
        cases r with
        | inl b =>
          apply card_eq_one.mpr
          refine ⟨b,eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
          · simpa [bs,markedMiddle] using both
          · intro c hc
            simpa using atMost c hc
        | inr c =>
          let marked := univ.filter (fun v : Point => M (.inr (.inr c)) (.inl v) = true)
          have one : marked.card = 1 := vm.2.2.2.2.2.2.1 c
          obtain ⟨v,hv⟩ := card_eq_one.mp one
          have pts (x : Point) (hx : M (.inr (.inr c)) (.inl x) = true) : x = v :=
            mem_singleton.mp (hv ▸ (show x ∈ marked from mem_filter.mpr ⟨mem_univ _,hx⟩))
          exact False.elim (ne ((pts p both.1).trans (pts q both.2).symm))
    next shared =>
      obtain ⟨a,ap,aq⟩ := Finset.not_disjoint_iff.mp shared
      have h := unique (heavy a) ⟨(onHeavy a p).mp ap,(onHeavy a q).mp aq⟩
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      cases (atMost b hb).trans h.symm
  · intro p
    rw [card_actual vm,←chart p]
    simpa [markedMiddle,column] using vm.2.2.2.2.2.2.2.1 p
def Catalogued (F : Family) : Prop :=
  ∃ (i : Fin 50) (move : Equiv.Perm Point) (rows : Equiv.Perm (Fin 6)),
    (∀ p a, a ∈ layout p ↔ rows a ∈ layout (move p)) ∧
    ∀ t ∈ F, ∃ b : Fin 37, t = (representativeRow i b).map move.toEmbedding
theorem classification (classify : ∀ F, Design F → Catalogued F) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro M hm
  obtain ⟨i,move,rows,heavyMap,each⟩ := classify (actual M) (design hm)
  choose index eq using fun b : Fin 37 => each (markedMiddle M b) (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
  have inj : Function.Injective index := by
    intro b c same
    exact marked_injective hm.1 <| (eq b).trans (same ▸ (eq c).symm)
  let middle := Equiv.ofBijective index ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨i,move,rows,middle,?_,fun b => eq b⟩
  intro p a
  rw [heavyMap,←hm.2 (move p)]
  simp [column]
end MarkedTripleDesign

namespace MarkedTripleDesign
open Finset
open private layout from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
def outer (j : Fin 4) : Point := ⟨15+j.val,by omega⟩
def near (j : Fin 4) : Point := ![5,8,13,14] j
def pin (j : Fin 4) : Triple := {0,near j,outer j}
def Normal (F : Family) := ∀ j, pin j ∈ F
theorem Design.unique {F} (d : Design F) {p q : Point} (ne : p ≠ q)
    {t u : Triple} (ht : t ∈ F) (hu : u ∈ F) (tp : p ∈ t) (tq : q ∈ t)
    (up : p ∈ u) (uq : q ∈ u) : t = u := by
  let both := F.filter (fun t => p ∈ t ∧ q ∈ t)
  have small : both.card ≤ 1 := by change (F.filter _).card ≤ 1; rw [d.pair p q ne]; split <;> decide
  exact card_le_one.mp small _ (mem_filter.mpr ⟨ht,tp,tq⟩) _ (mem_filter.mpr ⟨hu,up,uq⟩)
theorem Design.free_of {F} (d : Design F) {t : Triple} (ht : t ∈ F) {p q : Point}
    (ne : p ≠ q) (hp : p ∈ t) (hq : q ∈ t) : free p q := by
  by_contra h
  have count := d.pair p q ne
  rw [if_neg h] at count
  have pos := Finset.card_pos.mpr (show (F.filter (fun t => p ∈ t ∧ q ∈ t)).Nonempty from
    ⟨t,mem_filter.mpr ⟨ht,hp,hq⟩⟩)
  omega
theorem Design.through {F} (d : Design F) {p q : Point} (ne : p ≠ q) (ok : free p q) :
    ∃ t ∈ F, p ∈ t ∧ q ∈ t := by
  have n := d.pair p q ne
  rw [if_pos ok] at n
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (F.filter (fun t => p ∈ t ∧ q ∈ t)).card by omega)
  exact ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
theorem Design.third {F} (d : Design F) {t : Triple} (ht : t ∈ F) {p q : Point}
    (pq : p ≠ q) (hp : p ∈ t) (hq : q ∈ t) :
    ∃ v : Point, v ≠ p ∧ v ≠ q ∧ t = {p,q,v} ∧ free p v ∧ free q v := by
  have card := d.size t ht
  have extra : ∃ v ∈ t, v ∉ ({p,q} : Triple) := by
    by_contra! no
    have sub : t ⊆ ({p,q} : Triple) := no
    have small := Finset.card_le_card sub
    simp [pq,card] at small
  obtain ⟨v,hv,rest⟩ := extra
  have vp : v ≠ p := by rintro rfl; simp at rest
  have vq : v ≠ q := by rintro rfl; simp at rest
  have sub : ({p,q,v} : Triple) ⊆ t := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hp (And.intro hq hv)
  have n : ({p,q,v} : Triple).card = 3 := by simp [pq,vp.symm,vq.symm]
  exact ⟨v,vp,vq,(eq_of_subset_of_card_le sub (by omega)).symm,
    d.free_of ht vp.symm hp hv,d.free_of ht vq.symm hq hv⟩
private theorem at_zero : free 0 9 ∧ (∀ v : Point, free 0 v → free 9 v → v = 12) ∧
    (∀ s : Fin 4, (0 : Point) ≠ outer s ∧ free 0 (outer s)) ∧
    (∀ s : Fin 4, ∀ v : Point, free 0 v → free (outer s) v → v = 12 ∨ ∃ j : Fin 4, v = near j) ∧
    (∀ s : Fin 4, outer s ∉ ({0,9,12} : Triple)) ∧
    (∀ s : Fin 4, ∀ j : Fin 4, outer s ≠ 0 ∧ outer s ≠ near j ∧ near j ≠ 0) := by decide +kernel
private theorem assigned {F} (d : Design F) :
    ∃ f : Equiv.Perm (Fin 4), ∀ s, ({0,near (f s),outer s} : Triple) ∈ F := by
  obtain ⟨nine,v9,ext,menu,away,sep⟩ := at_zero
  obtain ⟨z,hz,pz,qz⟩ := d.through (p:=0) (q:=9) (by decide) nine
  obtain ⟨x,_,_,rfl,hx,kx⟩ := d.third hz (by decide : (0 : Point) ≠ 9) pz qz
  obtain rfl := v9 x hx kx
  have choose (s : Fin 4) : ∃ j, ({0,near j,outer s} : Triple) ∈ F := by
    obtain ⟨t,ht,a,b⟩ := d.through (ext s).1 (ext s).2
    obtain ⟨v,_,_,ht',av,bv⟩ := d.third ht (ext s).1 a b
    rcases menu s v av bv with rfl | ⟨j,rfl⟩
    · have eq := d.unique (by decide : (0 : Point) ≠ 12) ht hz a (by simp [ht']) (by simp) (by simp)
      exact False.elim (away s (eq ▸ b))
    · have sets : ({0,outer s,near j} : Triple) = {0,near j,outer s} := by
        ext v
        simp only [Finset.mem_insert,Finset.mem_singleton]
        tauto
      exact ⟨j,(ht'.trans sets) ▸ ht⟩
  choose f chosen using choose
  have inj : Function.Injective f := by
    intro a b eq
    have same := d.unique (sep a (f a)).2.2.symm (chosen a) (chosen b)
      (by simp) (by simp) (by simp) (by simp [eq])
    have mem : outer a ∈ ({0,near (f b),outer b} : Triple) := same ▸ (show outer a ∈ ({0,near (f a),outer a} : Triple) by simp)
    have points : outer a = outer b := by simpa [(sep a (f b)).1,(sep a (f b)).2.1] using mem
    exact Fin.ext (by simpa [outer] using congrArg Fin.val points)
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,chosen⟩
def moveOuter (e : Equiv.Perm (Fin 4)) (p : Point) : Point :=
  if h : p.val < 15 then p else outer (e ⟨p.val-15,by omega⟩)
@[simp] theorem move_outer (e : Equiv.Perm (Fin 4)) (s : Fin 4) :
    moveOuter e (outer s) = outer (e s) := by simp [moveOuter,outer]
private theorem move_inv (e : Equiv.Perm (Fin 4)) (p : Point) : moveOuter e.symm (moveOuter e p) = p := by
  by_cases h : p.val < 15
  · simp [moveOuter,h]
  · let j : Fin 4 := ⟨p.val-15,by omega⟩
    have eq : p = outer j := Fin.ext (by dsimp [j,outer]; omega)
    simp [eq]
def outerPerm (e : Equiv.Perm (Fin 4)) : Equiv.Perm Point :=
  ⟨moveOuter e,moveOuter e.symm,move_inv e,move_inv e.symm⟩
theorem outer_layout (e : Equiv.Perm (Fin 4)) (p : Point) : layout (outerPerm e p) = layout p := by
  change layout (moveOuter _ _) = _
  by_cases h : p.val < 15
  · simp [moveOuter,h]
  · have constant : ∀ i : Fin 4, layout (outer i) = {5} := by decide +kernel
    let j : Fin 4 := ⟨p.val-15,by omega⟩
    have eq : p = outer j := Fin.ext (by dsimp [j,outer]; omega)
    simp [eq,constant]
def rename (e : Equiv.Perm Point) (F : Family) := F.image (Finset.map e.toEmbedding)
theorem design_rename {F} (d : Design F) (e : Equiv.Perm Point) (ok : ∀ p, layout (e p) = layout p) :
    Design (rename e F) := by
  have card (pred : Triple → Prop) [DecidablePred pred] :
      ((rename e F).filter pred).card = (F.filter fun t => pred (t.map e.toEmbedding)).card := by
    rw [rename,Finset.filter_image,Finset.card_image_of_injective _ (Finset.map_injective _)]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [rename,Finset.card_image_of_injective _ (Finset.map_injective _)] using d.count
  · rintro _ ht
    obtain ⟨t,h,rfl⟩ := mem_image.mp ht
    simpa using d.size t h
  · intro p q ne
    rw [card]
    have r := d.pair (e.symm p) (e.symm q) (e.symm.injective.ne ne)
    simpa [free,←ok (e.symm p),←ok (e.symm q)] using r
  · intro p
    rw [card]
    simpa [←ok (e.symm p)] using d.degree (e.symm p)
theorem normalized {F} (d : Design F) :
    ∃ e : Equiv.Perm Point, (∀ p, layout (e p) = layout p) ∧ Design (rename e F) ∧ Normal (rename e F) := by
  obtain ⟨f,hf⟩ := assigned d
  refine ⟨outerPerm f,outer_layout f,design_rename d _ (outer_layout f),?_⟩
  intro j
  refine mem_image.mpr ⟨_,hf (f.symm j),?_⟩
  have small : ∀ k : Fin 4, (near k).val < 15 := by decide +kernel
  simp [pin,outerPerm,moveOuter,outer,small]
theorem catalogued_of_rename {F} {e : Equiv.Perm Point} (ok : ∀ p, layout (e p) = layout p)
    (h : Catalogued (rename e F)) : Catalogued F := by
  obtain ⟨i,m,r,he,hm⟩ := h
  refine ⟨i,m.trans e.symm,r,?_,?_⟩
  · intro p a
    simpa [←ok (e.symm (m p))] using he p a
  · intro t ht
    obtain ⟨j,eq⟩ := hm _ (mem_image.mpr ⟨t,ht,rfl⟩)
    exact ⟨j,by simpa [Finset.map_map] using congrArg (Finset.map e.symm.toEmbedding) eq⟩
end MarkedTripleDesign

namespace MarkedTripleDesign
open Finset KernelRup
open private layout representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
def decode (code : Nat) : Triple := univ.filter (fun p => code.testBit p.val)
def bits (a b c : Point) := 2^a.val ||| 2^b.val ||| 2^c.val
@[simp] theorem mem_decode (code : Nat) (p : Point) : p ∈ decode code ↔ code.testBit p.val = true := by simp [decode]
@[simp] theorem decode_bits (a b c : Point) : decode (bits a b c) = {a,b,c} := by
  ext p
  simp only [mem_decode,bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj,mem_insert,mem_singleton]
  grind
def assignment (table : Nat → Nat) (F : Family) (i : Nat) : Bool := decide (decode (table i) ∈ F)
theorem positive_rule {table : Nat → Nat} {F} (d : Design F) (cl : Clause) (p q : Point)
    (choose : Point → Nat) (pq : p ≠ q) (apart : free p q)
    (checked : ∀ v : Point, v ≠ p → v ≠ q → free p v → free q v →
      cl.pos.testBit (choose v) = true ∧ table (choose v) = bits p q v) :
    cl.Sat (assignment table F) := by
  obtain ⟨t,ht,hp,hq⟩ := d.through pq apart
  obtain ⟨v,vp,vq,eq,f₁,f₂⟩ := d.third ht pq hp hq
  obtain ⟨bit,value⟩ := checked v vp vq f₁ f₂
  exact Or.inl ⟨choose v,bit,by simpa [assignment,value,←eq] using ht⟩
theorem negative_rule {table : Nat → Nat} {F} (d : Design F) (cl : Clause) (i j : Nat)
    (p q w : Point) (pq : p ≠ q)
    (checked : cl.neg.testBit i = true ∧ cl.neg.testBit j = true ∧
      (table i).testBit p.val = true ∧ (table i).testBit q.val = true ∧
      (table j).testBit p.val = true ∧ (table j).testBit q.val = true ∧
      (table i).testBit w.val ≠ (table j).testBit w.val) :
    cl.Sat (assignment table F) := by
  obtain ⟨bi,bj,ip,iq,jp,jq,diff⟩ := checked
  by_cases hi : decode (table i) ∈ F
  · have no : decode (table j) ∉ F := by
      intro hj
      have same := d.unique pq hi hj ((mem_decode _ _).mpr ip) ((mem_decode _ _).mpr iq)
        ((mem_decode _ _).mpr jp) ((mem_decode _ _).mpr jq)
      have equal : (table i).testBit w.val = true ↔ (table j).testBit w.val = true := by
        rw [←mem_decode,←mem_decode,same]
      cases a : (table i).testBit w.val <;> cases b : (table j).testBit w.val <;> simp_all
    exact Or.inr ⟨j,bj,by simp [assignment,no]⟩
  · exact Or.inr ⟨i,bi,by simp [assignment,hi]⟩
theorem pin_rule {table : Nat → Nat} {F} (normal : Normal F) (cl : Clause) (j : Fin 4) (i : Nat)
    (checked : cl.pos.testBit i = true ∧ table i = bits 0 (near j) (outer j)) :
    cl.Sat (assignment table F) :=
  Or.inl ⟨i,checked.1,by simpa [assignment,checked.2,pin] using normal j⟩
structure Chart where
  move : Equiv.Perm Point
  rows : Equiv.Perm (Fin 6)
  preserves : ∀ p a, a ∈ layout p ↔ rows a ∈ layout (move p)
abbrev ThreePoints := Point × Point × Point
def toTriple (t : ThreePoints) : Triple := {t.1,t.2.1,t.2.2}
structure Registered (i : Fin 50) where
  points : Fin 37 → ThreePoints
  represents : ∀ b, toTriple (points b) = representativeRow i b
  distinct : Function.Injective (representativeRow i)
theorem pattern_rule {table : Nat → Nat} {F} (d : Design F) (missing : ¬ Catalogued F)
    (cl : Clause) (i : Fin 50) (g : Chart) (repr : Registered i) (ids : Fin 37 → Nat)
    (checked : ∀ b, let t := repr.points b; cl.neg.testBit (ids b) = true ∧
      table (ids b) = bits (g.move t.1) (g.move t.2.1) (g.move t.2.2)) :
    cl.Sat (assignment table F) := by
  by_contra no
  have chosen (b : Fin 37) : (representativeRow i b).map g.move.toEmbedding ∈ F := by
    obtain ⟨bit,val⟩ := checked b
    have yes : assignment table F (ids b) = true := by
      cases h : assignment table F (ids b)
      · exact (no (Or.inr ⟨ids b,bit,h⟩)).elim
      · rfl
    have actual := of_decide_eq_true yes
    simpa [val,←repr.represents,toTriple] using actual
  let row (b : Fin 37) := (representativeRow i b).map g.move.toEmbedding
  have injective : Function.Injective row := (Finset.map_injective _).comp repr.distinct
  have sub : univ.image row ⊆ F := by
    rintro t ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp ht
    exact chosen b
  have same : univ.image row = F := eq_of_subset_of_card_le sub (by simp [d.count,card_image_of_injective _ injective])
  apply missing
  refine ⟨i,g.move,g.rows,g.preserves,?_⟩
  intro t ht
  obtain ⟨b,_,eq⟩ := mem_image.mp (same.symm ▸ ht)
  exact ⟨b,eq.symm⟩
-- A packed inverse table permits verifying each relabelling independently.
def permutation {n : Nat} (f g : Fin n → Fin n)
    (left : ∀ x, g (f x) = x) (right : ∀ x, f (g x) = x) : Equiv.Perm (Fin n) :=
  ⟨f,g,left,right⟩
theorem registered_distinct {i : Fin 50} (points : Fin 37 → ThreePoints)
    (rep : ∀ b, toTriple (points b) = representativeRow i b)
    (checked : (List.ofFn fun b => let t := points b; bits t.1 t.2.1 t.2.2).Nodup) :
    Function.Injective (representativeRow i) := by
  intro a b eq
  have same : toTriple (points a) = toTriple (points b) := (rep a).trans (eq.trans (rep b).symm)
  apply List.nodup_ofFn.mp checked
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < 19
  · let p : Point := ⟨k,h⟩
    have hh := Finset.ext_iff.mp same p
    have bit (r : ThreePoints) : (bits r.1 r.2.1 r.2.2).testBit k = true ↔ p ∈ toTriple r := by
      change (bits _ _ _).testBit p.val = true ↔ _
      rw [←mem_decode,decode_bits]
      rfl
    exact Bool.eq_iff_iff.mpr ((bit _).trans (hh.trans (bit _).symm))
  · have off (r : ThreePoints) : (bits r.1 r.2.1 r.2.2).testBit k = false := by
      have hx : r.1.val ≠ k := by omega
      have hy : r.2.1.val ≠ k := by omega
      have hz : r.2.2.val ≠ k := by omega
      simp [bits,Nat.testBit_or,hx,hy,hz]
    exact (off _).trans (off _).symm
end MarkedTripleDesign

namespace MarkedTripleDesign
open KernelRup
def digit (packed width i : Nat) : Nat := (packed >>> (width*i)) &&& (2^width-1)
def pointDigit (packed i : Nat) : Point := Fin.ofNat 19 (digit packed 5 i)
def heavyDigit (packed i : Nat) : Fin 6 := Fin.ofNat 6 (digit packed 3 i)
def threeDigits (packed : Nat) (b : Fin 37) : ThreePoints :=
  (pointDigit packed (3*b.val),pointDigit packed (3*b.val+1),pointDigit packed (3*b.val+2))
inductive Rule where
  | edge (p q : Point) (lookup : Nat)
  | overlap (i j : Nat) (p q w : Point)
  | anchor (j : Fin 4) (i : Nat)
  | pattern (i : Fin 50) (g lookup : Nat)
def validRule (table : Nat → Nat) (charts : Nat → Chart) (rows : ∀ i, Registered i)
    (cl : Clause) : Rule → Bool
  | .edge p q lookup => decide (p ≠ q ∧ free p q ∧ ∀ v : Point, v ≠ p → v ≠ q → free p v → free q v →
      cl.pos.testBit (digit lookup 8 v.val) = true ∧ table (digit lookup 8 v.val) = bits p q v)
  | .overlap i j p q w => decide (p ≠ q ∧ cl.neg.testBit i = true ∧ cl.neg.testBit j = true ∧
      (table i).testBit p.val = true ∧ (table i).testBit q.val = true ∧
      (table j).testBit p.val = true ∧ (table j).testBit q.val = true ∧
      (table i).testBit w.val ≠ (table j).testBit w.val)
  | .anchor j i => decide (cl.pos.testBit i = true ∧ table i = bits 0 (near j) (outer j))
  | .pattern i g lookup => (List.finRange 37).all fun b =>
      let t := (rows i).points b
      let j := digit lookup 8 b.val
      cl.neg.testBit j && (table j == bits ((charts g).move t.1) ((charts g).move t.2.1) ((charts g).move t.2.2))
theorem valid_rule_sat {table : Nat → Nat} {charts : Nat → Chart} {rows : ∀ i, Registered i}
    {F : Family} (d : Design F) (normal : Normal F) (no : ¬ Catalogued F)
    (cl : Clause) (r : Rule) (ok : validRule table charts rows cl r = true) :
    cl.Sat (assignment table F) := by
  cases r with
  | edge p q f =>
    obtain ⟨ne,apart,good⟩ := of_decide_eq_true ok
    exact positive_rule d cl p q (fun v => digit f 8 v.val) ne apart good
  | overlap i j p q w =>
    obtain ⟨ne,good⟩ := of_decide_eq_true ok
    exact negative_rule d cl i j p q w ne good
  | anchor j i => exact pin_rule normal cl j i (of_decide_eq_true ok)
  | pattern i g f =>
    apply pattern_rule d no cl i (charts g) (rows i) (fun b => digit f 8 b.val)
    intro b
    have h := List.all_eq_true.mp ok b (List.mem_finRange b)
    simpa only [Bool.and_eq_true,beq_iff_eq] using h
theorem coverage_from_rules {base : Nat} (db : Nat → Clause)
    (rule : Nat → Rule) (table : Nat → Nat) (charts : Nat → Chart) (rows : ∀ i, Registered i)
    (valid : ∀ i, i < base → validRule table charts rows (db i) (rule i) = true)
    (unsat : ∀ a : Nat → Bool, ¬ ∀ i, i < base → (db i).Sat a) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  apply classification
  intro F design
  obtain ⟨e,ok,d,hn⟩ := normalized design
  apply catalogued_of_rename ok
  by_contra missing
  apply unsat (assignment table (rename e F))
  intro i hi
  exact valid_rule_sat d hn missing _ _ (valid i hi)
end MarkedTripleDesign

namespace Sector212BitSupport
private def foldBits {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n = 0 then acc else
      let top := n.log2
      foldBits step fuel (n % (1 <<< top)) (step top acc)
def support (n : Nat) : List Nat :=
  foldBits List.cons (n.log2 + 1) n []
def popcount (n : Nat) : Nat :=
  foldBits (fun _ k => k + 1) (n.log2 + 1) n 0
private theorem mem_fold (fuel n : Nat) (acc : List Nat) (i : Nat)
    (enough : n ≠ 0 → n.log2 < fuel) :
    i ∈ foldBits List.cons fuel n acc ↔ i ∈ acc ∨ n.testBit i = true := by
  induction fuel generalizing n acc with
  | zero =>
    have hn : n = 0 := by by_contra h; have := enough h; omega
    simp [foldBits,hn]
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [foldBits,hn]
    have drop : (n % (1 <<< n.log2)) ≠ 0 → (n % (1 <<< n.log2)).log2 < fuel := by
      intro hr
      have below : n % (1 <<< n.log2) < 2 ^ n.log2 := by
        simpa [Nat.shiftLeft_eq] using (Nat.mod_lt n (Nat.two_pow_pos n.log2))
      have := (Nat.log2_lt hr).mpr below
      have := enough hn
      omega
    rw [foldBits,if_neg hn,ih _ _ drop]
    simp only [List.mem_cons,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ((rfl | h) | ⟨_,h⟩)
      · exact Or.inr (Nat.testBit_log2 hn)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · have bound := (Nat.le_log2 hn).mpr (Nat.ge_two_pow_of_testBit h)
        rcases Nat.lt_or_eq_of_le bound with lt | eq
        · exact Or.inr ⟨lt,h⟩
        · exact Or.inl (Or.inl eq)
@[simp] theorem mem_support {i n : Nat} : i ∈ support n ↔ n.testBit i = true := by
  simpa [support] using mem_fold (n.log2 + 1) n [] i (fun _ => Nat.lt_succ_self _)
private theorem length_fold (fuel n : Nat) (acc : List Nat) :
    (foldBits List.cons fuel n acc).length =
      foldBits (fun _ k => k + 1) fuel n acc.length := by
  induction fuel generalizing n acc with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [foldBits,h]
    · simp only [foldBits,if_neg h]
      exact ih _ (_ :: acc)
@[simp] theorem length_support (n : Nat) : (support n).length = popcount n :=
  length_fold (n.log2 + 1) n []
end Sector212BitSupport

namespace MarkedChoiceTree
open KernelRup
structure Data where
  varCount : Nat
  positives : Nat
  negatives : Nat
  pos : Nat → Nat
  neg : Nat → Nat
  kill : Nat → Nat
structure Model (d : Data) (a : Nat → Bool) : Prop where
  positive : ∀ r < d.positives, ∃ i < d.varCount, (d.pos r).testBit i = true ∧ a i = true
  negative : ∀ r < d.negatives, ∃ i, (d.neg r).testBit i = true ∧ a i = false
  conflict : ∀ i < d.varCount, ∀ j < d.varCount, a i = true → a j = true →
    (d.kill i).testBit j = true → i = j
structure Live (d : Data) (a : Nat → Bool) (active chosen : Nat) : Prop where
  used : ∀ i, chosen.testBit i = true → a i = true
  openVar : ∀ i < d.varCount, a i = true → chosen.testBit i = false → active.testBit i = true
def after (d : Data) (active i : Nat) := active ^^^ (active &&& d.kill i)
theorem advance {d a active chosen} (model : Model d a) (live : Live d a active chosen)
    {i} (lt : i < d.varCount) (yes : a i = true) : Live d a (after d active i) (chosen ||| 2^i) := by
  constructor
  · intro j h
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with old | rfl
    · exact live.used j old
    · exact yes
  · intro j bound present miss
    have old : chosen.testBit j = false := by
      cases v : chosen.testBit j <;> simp_all [Nat.testBit_or]
    have ne : i ≠ j := by rintro rfl; simp [Nat.testBit_or] at miss
    have off : (d.kill i).testBit j = false := Bool.eq_false_iff.mpr
      (fun h => ne (model.conflict i lt j bound yes present h))
    simp [after,Nat.testBit_xor,Nat.testBit_and,live.openVar j bound present old,off]
structure Page where
  -- Tags below the positive count split. Negative tags follow, then cut points.
  tag : Nat → Nat
  first : Nat → Nat
def check (d : Data) (pg : Page) (cut : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | depth+1, node, active, chosen =>
    let tag := pg.tag node
    if tag < d.positives then
      let opts := Sector212BitSupport.support ((d.pos tag) &&& active)
      ((d.pos tag &&& chosen) == 0) && opts.all (fun i =>
        check d pg cut depth (pg.first node + opts.idxOf i) (after d active i) (chosen ||| 2^i))
    else if tag - d.positives < d.negatives then
      subset (d.neg (tag-d.positives)) chosen
    else cut (tag - d.positives - d.negatives) active chosen
theorem check_sound {d a} (model : Model d a) (pg : Page) (cut : Nat → Nat → Nat → Bool)
    (cuts : ∀ k x y, cut k x y = true → Live d a x y → False)
    {depth node active chosen} (ok : check d pg cut depth node active chosen = true)
    (live : Live d a active chosen) : False := by
  induction depth generalizing node active chosen with
  | zero => simp [check] at ok
  | succ depth ih =>
    rw [check] at ok
    dsimp only at ok
    split at ok
    next positive =>
      obtain ⟨i,lt,hit,yes⟩ := model.positive _ positive
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      have miss : chosen.testBit i = false := by
        have bit := congrArg (fun n : Nat => n.testBit i) ok.1
        simpa [Nat.testBit_and,hit] using bit
      have offered : i ∈ Sector212BitSupport.support ((d.pos (pg.tag node)) &&& active) := by
        simp [Nat.testBit_and,hit,live.openVar i lt yes miss]
      exact ih (List.all_eq_true.mp ok.2 i offered) (advance model live lt yes)
    next notPositive =>
      split at ok
      next negative =>
        obtain ⟨i,inClause,no⟩ := model.negative _ negative
        rw [live.used i (subset_bit ok inClause)] at no
        contradiction
      next => exact cuts _ _ _ ok live
theorem initial (d : Data) (a : Nat → Bool) : Live d a (2^d.varCount-1) 0 := by
  constructor
  · simp
  · intro i lt _ _
    simpa only [Nat.testBit_two_pow_sub_one] using decide_eq_true lt
end MarkedChoiceTree

namespace MarkedTripleDesign
open KernelRup MarkedChoiceTree
def twoBits (i j : Nat) := 2^i ||| 2^j
def checkConflict (table : Nat → Nat) (i j : Nat) : Bool :=
  if i = j then true else
    let x := table i
    let y := table j
    let common := x &&& y
    let p : Point := Fin.ofNat 19 common.log2
    let q : Point := Fin.ofNat 19 (common ^^^ 2^common.log2).log2
    let w : Point := Fin.ofNat 19 (x ^^^ y).log2
    decide (p ≠ q ∧ x.testBit p.val ∧ x.testBit q.val ∧
      y.testBit p.val ∧ y.testBit q.val ∧ x.testBit w.val ≠ y.testBit w.val)
theorem check_conflict {table i j} {F} (d : Design F) (ok : checkConflict table i j = true)
    (yes : assignment table F i = true) (also : assignment table F j = true) : i = j := by
  unfold checkConflict at ok
  split at ok
  next same => exact same
  next diff =>
    obtain ⟨ne,ip,iq,jp,jq,different⟩ := of_decide_eq_true ok
    have same := d.unique ne (of_decide_eq_true yes) (of_decide_eq_true also)
      ((mem_decode _ _).mpr ip) ((mem_decode _ _).mpr iq) ((mem_decode _ _).mpr jp) ((mem_decode _ _).mpr jq)
    apply False.elim
    apply different
    apply Bool.eq_iff_iff.mpr
    rw [←mem_decode,←mem_decode,same]
theorem choice_model (sys : MarkedChoiceTree.Data) (table : Nat → Nat) (charts : Nat → Chart)
    (rows : ∀ i, Registered i) (posRule negRule : Nat → Rule)
    (positive : ∀ r, r < sys.positives → (sys.pos r < 2^sys.varCount) ∧
      validRule table charts rows ⟨sys.pos r,0⟩ (posRule r) = true)
    (negative : ∀ r, r < sys.negatives → validRule table charts rows ⟨0,sys.neg r⟩ (negRule r) = true)
    (compat : ∀ i, i < sys.varCount → (Sector212BitSupport.support (sys.kill i)).all (checkConflict table i) = true)
    {F} (d : Design F) (hn : Normal F) (missing : ¬ Catalogued F) :
    MarkedChoiceTree.Model sys (assignment table F) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨bounded,ok⟩ := positive r hr
    rcases valid_rule_sat d hn missing _ _ ok with ⟨i,bit,yes⟩ | ⟨i,bad,_⟩
    · have small : i < sys.varCount := by
        change (sys.pos r).testBit i = true at bit
        have n := Nat.ge_two_pow_of_testBit bit
        by_contra! ge
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
        omega
      exact ⟨i,small,bit,yes⟩
    · simp at bad
  · intro r hr
    rcases valid_rule_sat d hn missing _ _ (negative r hr) with ⟨i,bad,_⟩ | found
    · simp at bad
    · exact found
  · intro i hi j _ yes also hit
    exact check_conflict d (List.all_eq_true.mp (compat i hi) j (Sector212BitSupport.mem_support.mpr hit)) yes also
end MarkedTripleDesign

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def packedRows (i : Nat) : Nat := (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 0 then 0x39ac83172629eb535688a90f61daa3bda692cd1595ca2c8e5818b17120a249046189160dcb1bd0381c6f70a0d129228985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ac7b17162a4b535687a91261daa3bda682cd1595ca2c0e5918b17120a249046189060dcb1c50379c6f70a0d129228985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x39ab8316f62a4b53da88a91161daa3b5867acd1595ca2c8e5818ae6120a249048989070e4c1ad0379c6f70a0d129229185118a2e0c9a15a430385e40c9c08b40c4820803ca0 else 0x39ab8b17262a0b53da88a91061daa3b5867acd2595ca2c4e5818ae611ea249048989070dec1ad0391c6f70a0d129229185118a2e0c9a15a42f386040c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x39ab8317162a4b545686a90d61dea3c1a67b0d17160a2c8e5598b2611ca23d048988e60deb1c90381c70709ed1292291851189ee0c9a15a431386040c9c08b40c4820803ca0 else 0x39ab7b17062a2b549686a90d61dea3bda68b0d17164a2c0e5598b2611ca245048188e60e0b1bd0391c6f70a0d129229185118a0e0c9a15a431385e40c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x39ac8317162a4b53d686a91069dea3bd866acce5960a2c8e5898b2611ca245048188f70e2b1c90361c71709ed129229185018a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ac8b17262a0b53d686a91069dea3bd866acce5962a2c8e5818b0611ca249048988f70e4b1c50361c71709ed129229185018a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x39ac8317262a2b53d686a91069dea3bd866acce5960a2c8e5898b1611ca249048188f70e4b1c50361c71709ed129229185018a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ac8b16f62a4b53d686a90f69e0a3c9866acce5962a2c8e5818b0611ca249048988f70e0b1c50361c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x418b7355162a4b53da88ad0d61dea3bd866acce5960a2c8e5898b17124c229048188e60deb1c90381c6f70a0d129229185118a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ac93170629eb545686a90f69e4a3bd866acce5962a2c0e5918b1611ca249048189170e0b1bd0361c6f70a0d129228985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x39ac8b170629eb549686a90f69e4a3bd866acce5962a2c0e5918b2611ca245048189170e0b1bd0361c6f70a0d129228985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ac8b16f62a0b535688a91261daa3c1a67acd2595ca2c0e5898b17124a23d046189060dcb1c90379c70709ed1292291851189ee0c9a15a431386040c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3d8b7355162a0b535687a91069e4c3b5868acd17164b2a8e5818ae6124a245047989060dcb1c90379c70709ed1292291851189ee0c9a15a431386040c9c08b40c4820803ca0 else 0x458b7354f62a0b535688a91069e4c3b5867acd17164b2a8e5818ae6124a23d048989060dcb1c90379c70709ed1292291851189ee0c9a15a431386040c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x39ac8b172629eb535688a90f61daa3bda682cd2595ca2c0e5898b17120a249046189060dcb1bd0391c6f70a0d129229185118a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x39ab83172629eb53da88a90f61daa3b58692cd1595ca2c8e5818ae6120a249048988f70e2c1ad0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x39ac8b16f62a4b53d686a91069e2a3c1866acce5960a2c8e5898b2611ca245047988f70e0b1c90361c70709ed129229185118a2e0c9a15a42f386040c9c08b40c4820803ca0 else 0x39ac7b17162a4b545686a91069dea3c1866acce5960a2c4e5918b2611ca23d048988f70e0b1c90361c7070a4d129227985118a2e0bda15a432386040c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x39ac83172629eb545686a90f69e2a3bd866acce5960a2c8e5898b1611ca249048189070e4b1bd0361c6f70a0d129229185118a2e0c9a15a430385e40c9c08b40c4820803ca0 else 0x39ac8b172629eb549686a90f69e0a3bd866acce5962a2c8e5818b0611ca245049189170e0b1bd0361c6f70a0d129228985218a0e0c9a15a431385e40c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd83172629eb535688a90f61daa3b58692cd1595ca2c8e5818ae6120a249048989160dcb1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8317162a4b53d686a90d61dea3c9866acd1595ca2c8e5818ae6120a249048988f60dcb1c50381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd8b17062a4b535687a90f61daa3b5867acd0595ca2c8e5898ae6122a249048189260dcb1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8b17062a4b53d686a90d61dea3bd866acd0595ca2c8e5898ae6122a249048189260dcb1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd8317262a2b53d686a90d61dea3bd866acce5960a2c8e5898b1611ca249048188e60e4b1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8317262a2b535687a90f61daa3b5867acce5960a2c8e5898b1611ca249048188e60e4b1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd8b17262a0b535687a90f61daa3b5867acce5962a2c8e5818b0611ca249048988e60e4b1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8b17262a0b53d686a90d61dea3bd866acce5962a2c8e5818b0611ca249048988e60e4b1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd8317162a4b53d686a90d61dea3bd866acd1595ca2c8e5818ae6120a249048989260dcb1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8317162a4b535687a90f61daa3b5867acd1595ca2c8e5818ae6120a249048989260dcb1c50381c7170a0d129229184f18a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd7b17262a2b549686a90d61dea3c1866acd0595ca2c8e5898ae6120a245049189160dcb1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd7b17062a2b549686a90d61dea3c9866acd0595ca2c8e5898ae6124a245048189160dcb1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd7b17062a4b545686a90d61dea3c9866acd0595ca2c8e5898ae6122a249048189160dcb1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8b17062a4b53d686a90d61dea3c9866acd0595ca2c8e5898ae6122a249048188f60dcb1c50381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd8b16f62a4b53d686a90d61e0a3c9866acd0595ca2c8e5898ae6122a249048189060dcb1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8b16f62a0b53d686a90d61e4a3c9866acd2595ca2c0e5898ae6122a249048189060dcb1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd7b17162a4b535687a91261daa3b58682cd1595ca2c0e5918ae6120a249048989060dcb1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd9316f62a0b53d686a90d61e4a3c5866acd1595ca2c0e5918ae6122a249048189060dcb1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd7b17062a4b535687a91261daa3b5868acce5962a2c0e5918b1611ca249048188e60e0b1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd8b16f62a4b53d686a90d61e0a3c9866acce5962a2c8e5818b0611ca249048988e60e0b1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd8b17262a0b535687a90f61daa3b58692cce5962a2c8e5818b0611ca249048988e60deb1c50381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd7b17262a0b549686a90d61dea3c5866acce5962a2c8e5818b0611ca245049188e60e2b1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd7b17262a2b535687a91061daa3b58692cce5960a2c8e5898b1611ca249048188e60e0b1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd7b17062a2b535687a91261daa3b58692cce5964a2c0e5898b1611ca249048188e60e0b1c50379c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3dcd8317262a2b535687a90f61daa3b58692cce5960a2c8e5898b1611ca249048188e60deb1c50381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd83172629eb535688a90f61daa3b58692cce5960a2c8e5898b1611ca249048188e60e2b1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0) else (bif i.testBit 0 then 0x3dcd83171629eb535689290f61daa3b58692cce5960a2c8e5898b2611ca245048188e60e2b1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0 else 0x3dcd93171629eb535689290f61daa3b58682cce5960a2c8e5898b0611ca245049188e60e2b1bd0381c7170a0d129227985218a0e0c9a15a431385e40c9c08b40c4820803ca0))))))
def table (i : Nat) := digit 0x1180013000160001c001140012800150001a0010c001180013000160001c0022400248002900032002140022800250002a00034004180043000460004c00058000700111001220014400188010900112001240014800190020a002140022800250002a00034008180083000860008c00098000b0000e0001a0002c00038021080221002420028402048020900212002240014804050040a004140042800250001a01082011040120801410104201084011080121000c2020240204802090021200124001480840808810090200a04082080841008820090400608102101042010840110800a1000c204402048040500806010408204104042080441004820808408108082100842008840030820050200a02014020280025040060400c0401804030008608802090040a0080c01082020840408808090100a0210104102081041010820110400a08401104022040440408800510800a080140802808050020a1100212004140081801104021080411008120101402204042080821010220202404018088021080420808408108012110022100441008810110042222002240042800830012100222004240082801030024040440808410104202044040480801812002220044200882011010224000c400184003040060400c8800490008a0010c002840048800890010a0020c005020090401108021100412008140100a0280104802088041080820410500049000910012100241004a2000a400128002300061000a200124002280043000c1001420024400448008500106002048060080a010120202204041080c00214004240084401084021 19 i
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep0 : ∀ b, toTriple (threeDigits (packedRows 0) b) = representativeRow 0 b := by decide +kernel
theorem inj0 : Function.Injective (representativeRow 0) := registered_distinct _ rep0 (by decide +kernel)
theorem rep1 : ∀ b, toTriple (threeDigits (packedRows 1) b) = representativeRow 1 b := by decide +kernel
theorem inj1 : Function.Injective (representativeRow 1) := registered_distinct _ rep1 (by decide +kernel)
theorem rep2 : ∀ b, toTriple (threeDigits (packedRows 2) b) = representativeRow 2 b := by decide +kernel
theorem inj2 : Function.Injective (representativeRow 2) := registered_distinct _ rep2 (by decide +kernel)
theorem rep3 : ∀ b, toTriple (threeDigits (packedRows 3) b) = representativeRow 3 b := by decide +kernel
theorem inj3 : Function.Injective (representativeRow 3) := registered_distinct _ rep3 (by decide +kernel)
theorem rep4 : ∀ b, toTriple (threeDigits (packedRows 4) b) = representativeRow 4 b := by decide +kernel
theorem inj4 : Function.Injective (representativeRow 4) := registered_distinct _ rep4 (by decide +kernel)
theorem rep5 : ∀ b, toTriple (threeDigits (packedRows 5) b) = representativeRow 5 b := by decide +kernel
theorem inj5 : Function.Injective (representativeRow 5) := registered_distinct _ rep5 (by decide +kernel)
theorem rep6 : ∀ b, toTriple (threeDigits (packedRows 6) b) = representativeRow 6 b := by decide +kernel
theorem inj6 : Function.Injective (representativeRow 6) := registered_distinct _ rep6 (by decide +kernel)
theorem rep7 : ∀ b, toTriple (threeDigits (packedRows 7) b) = representativeRow 7 b := by decide +kernel
theorem inj7 : Function.Injective (representativeRow 7) := registered_distinct _ rep7 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep8 : ∀ b, toTriple (threeDigits (packedRows 8) b) = representativeRow 8 b := by decide +kernel
theorem inj8 : Function.Injective (representativeRow 8) := registered_distinct _ rep8 (by decide +kernel)
theorem rep9 : ∀ b, toTriple (threeDigits (packedRows 9) b) = representativeRow 9 b := by decide +kernel
theorem inj9 : Function.Injective (representativeRow 9) := registered_distinct _ rep9 (by decide +kernel)
theorem rep10 : ∀ b, toTriple (threeDigits (packedRows 10) b) = representativeRow 10 b := by decide +kernel
theorem inj10 : Function.Injective (representativeRow 10) := registered_distinct _ rep10 (by decide +kernel)
theorem rep11 : ∀ b, toTriple (threeDigits (packedRows 11) b) = representativeRow 11 b := by decide +kernel
theorem inj11 : Function.Injective (representativeRow 11) := registered_distinct _ rep11 (by decide +kernel)
theorem rep12 : ∀ b, toTriple (threeDigits (packedRows 12) b) = representativeRow 12 b := by decide +kernel
theorem inj12 : Function.Injective (representativeRow 12) := registered_distinct _ rep12 (by decide +kernel)
theorem rep13 : ∀ b, toTriple (threeDigits (packedRows 13) b) = representativeRow 13 b := by decide +kernel
theorem inj13 : Function.Injective (representativeRow 13) := registered_distinct _ rep13 (by decide +kernel)
theorem rep14 : ∀ b, toTriple (threeDigits (packedRows 14) b) = representativeRow 14 b := by decide +kernel
theorem inj14 : Function.Injective (representativeRow 14) := registered_distinct _ rep14 (by decide +kernel)
theorem rep15 : ∀ b, toTriple (threeDigits (packedRows 15) b) = representativeRow 15 b := by decide +kernel
theorem inj15 : Function.Injective (representativeRow 15) := registered_distinct _ rep15 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep16 : ∀ b, toTriple (threeDigits (packedRows 16) b) = representativeRow 16 b := by decide +kernel
theorem inj16 : Function.Injective (representativeRow 16) := registered_distinct _ rep16 (by decide +kernel)
theorem rep17 : ∀ b, toTriple (threeDigits (packedRows 17) b) = representativeRow 17 b := by decide +kernel
theorem inj17 : Function.Injective (representativeRow 17) := registered_distinct _ rep17 (by decide +kernel)
theorem rep18 : ∀ b, toTriple (threeDigits (packedRows 18) b) = representativeRow 18 b := by decide +kernel
theorem inj18 : Function.Injective (representativeRow 18) := registered_distinct _ rep18 (by decide +kernel)
theorem rep19 : ∀ b, toTriple (threeDigits (packedRows 19) b) = representativeRow 19 b := by decide +kernel
theorem inj19 : Function.Injective (representativeRow 19) := registered_distinct _ rep19 (by decide +kernel)
theorem rep20 : ∀ b, toTriple (threeDigits (packedRows 20) b) = representativeRow 20 b := by decide +kernel
theorem inj20 : Function.Injective (representativeRow 20) := registered_distinct _ rep20 (by decide +kernel)
theorem rep21 : ∀ b, toTriple (threeDigits (packedRows 21) b) = representativeRow 21 b := by decide +kernel
theorem inj21 : Function.Injective (representativeRow 21) := registered_distinct _ rep21 (by decide +kernel)
theorem rep22 : ∀ b, toTriple (threeDigits (packedRows 22) b) = representativeRow 22 b := by decide +kernel
theorem inj22 : Function.Injective (representativeRow 22) := registered_distinct _ rep22 (by decide +kernel)
theorem rep23 : ∀ b, toTriple (threeDigits (packedRows 23) b) = representativeRow 23 b := by decide +kernel
theorem inj23 : Function.Injective (representativeRow 23) := registered_distinct _ rep23 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep24 : ∀ b, toTriple (threeDigits (packedRows 24) b) = representativeRow 24 b := by decide +kernel
theorem inj24 : Function.Injective (representativeRow 24) := registered_distinct _ rep24 (by decide +kernel)
theorem rep25 : ∀ b, toTriple (threeDigits (packedRows 25) b) = representativeRow 25 b := by decide +kernel
theorem inj25 : Function.Injective (representativeRow 25) := registered_distinct _ rep25 (by decide +kernel)
theorem rep26 : ∀ b, toTriple (threeDigits (packedRows 26) b) = representativeRow 26 b := by decide +kernel
theorem inj26 : Function.Injective (representativeRow 26) := registered_distinct _ rep26 (by decide +kernel)
theorem rep27 : ∀ b, toTriple (threeDigits (packedRows 27) b) = representativeRow 27 b := by decide +kernel
theorem inj27 : Function.Injective (representativeRow 27) := registered_distinct _ rep27 (by decide +kernel)
theorem rep28 : ∀ b, toTriple (threeDigits (packedRows 28) b) = representativeRow 28 b := by decide +kernel
theorem inj28 : Function.Injective (representativeRow 28) := registered_distinct _ rep28 (by decide +kernel)
theorem rep29 : ∀ b, toTriple (threeDigits (packedRows 29) b) = representativeRow 29 b := by decide +kernel
theorem inj29 : Function.Injective (representativeRow 29) := registered_distinct _ rep29 (by decide +kernel)
theorem rep30 : ∀ b, toTriple (threeDigits (packedRows 30) b) = representativeRow 30 b := by decide +kernel
theorem inj30 : Function.Injective (representativeRow 30) := registered_distinct _ rep30 (by decide +kernel)
theorem rep31 : ∀ b, toTriple (threeDigits (packedRows 31) b) = representativeRow 31 b := by decide +kernel
theorem inj31 : Function.Injective (representativeRow 31) := registered_distinct _ rep31 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep32 : ∀ b, toTriple (threeDigits (packedRows 32) b) = representativeRow 32 b := by decide +kernel
theorem inj32 : Function.Injective (representativeRow 32) := registered_distinct _ rep32 (by decide +kernel)
theorem rep33 : ∀ b, toTriple (threeDigits (packedRows 33) b) = representativeRow 33 b := by decide +kernel
theorem inj33 : Function.Injective (representativeRow 33) := registered_distinct _ rep33 (by decide +kernel)
theorem rep34 : ∀ b, toTriple (threeDigits (packedRows 34) b) = representativeRow 34 b := by decide +kernel
theorem inj34 : Function.Injective (representativeRow 34) := registered_distinct _ rep34 (by decide +kernel)
theorem rep35 : ∀ b, toTriple (threeDigits (packedRows 35) b) = representativeRow 35 b := by decide +kernel
theorem inj35 : Function.Injective (representativeRow 35) := registered_distinct _ rep35 (by decide +kernel)
theorem rep36 : ∀ b, toTriple (threeDigits (packedRows 36) b) = representativeRow 36 b := by decide +kernel
theorem inj36 : Function.Injective (representativeRow 36) := registered_distinct _ rep36 (by decide +kernel)
theorem rep37 : ∀ b, toTriple (threeDigits (packedRows 37) b) = representativeRow 37 b := by decide +kernel
theorem inj37 : Function.Injective (representativeRow 37) := registered_distinct _ rep37 (by decide +kernel)
theorem rep38 : ∀ b, toTriple (threeDigits (packedRows 38) b) = representativeRow 38 b := by decide +kernel
theorem inj38 : Function.Injective (representativeRow 38) := registered_distinct _ rep38 (by decide +kernel)
theorem rep39 : ∀ b, toTriple (threeDigits (packedRows 39) b) = representativeRow 39 b := by decide +kernel
theorem inj39 : Function.Injective (representativeRow 39) := registered_distinct _ rep39 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep40 : ∀ b, toTriple (threeDigits (packedRows 40) b) = representativeRow 40 b := by decide +kernel
theorem inj40 : Function.Injective (representativeRow 40) := registered_distinct _ rep40 (by decide +kernel)
theorem rep41 : ∀ b, toTriple (threeDigits (packedRows 41) b) = representativeRow 41 b := by decide +kernel
theorem inj41 : Function.Injective (representativeRow 41) := registered_distinct _ rep41 (by decide +kernel)
theorem rep42 : ∀ b, toTriple (threeDigits (packedRows 42) b) = representativeRow 42 b := by decide +kernel
theorem inj42 : Function.Injective (representativeRow 42) := registered_distinct _ rep42 (by decide +kernel)
theorem rep43 : ∀ b, toTriple (threeDigits (packedRows 43) b) = representativeRow 43 b := by decide +kernel
theorem inj43 : Function.Injective (representativeRow 43) := registered_distinct _ rep43 (by decide +kernel)
theorem rep44 : ∀ b, toTriple (threeDigits (packedRows 44) b) = representativeRow 44 b := by decide +kernel
theorem inj44 : Function.Injective (representativeRow 44) := registered_distinct _ rep44 (by decide +kernel)
theorem rep45 : ∀ b, toTriple (threeDigits (packedRows 45) b) = representativeRow 45 b := by decide +kernel
theorem inj45 : Function.Injective (representativeRow 45) := registered_distinct _ rep45 (by decide +kernel)
theorem rep46 : ∀ b, toTriple (threeDigits (packedRows 46) b) = representativeRow 46 b := by decide +kernel
theorem inj46 : Function.Injective (representativeRow 46) := registered_distinct _ rep46 (by decide +kernel)
theorem rep47 : ∀ b, toTriple (threeDigits (packedRows 47) b) = representativeRow 47 b := by decide +kernel
theorem inj47 : Function.Injective (representativeRow 47) := registered_distinct _ rep47 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem rep48 : ∀ b, toTriple (threeDigits (packedRows 48) b) = representativeRow 48 b := by decide +kernel
theorem inj48 : Function.Injective (representativeRow 48) := registered_distinct _ rep48 (by decide +kernel)
theorem rep49 : ∀ b, toTriple (threeDigits (packedRows 49) b) = representativeRow 49 b := by decide +kernel
theorem inj49 : Function.Injective (representativeRow 49) := registered_distinct _ rep49 (by decide +kernel)
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
open private representativeRow from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
theorem allRows (i : Fin 50) : ∀ b, toTriple (threeDigits (packedRows i.val) b) = representativeRow i b := by
  fin_cases i
  · exact rep0
  · exact rep1
  · exact rep2
  · exact rep3
  · exact rep4
  · exact rep5
  · exact rep6
  · exact rep7
  · exact rep8
  · exact rep9
  · exact rep10
  · exact rep11
  · exact rep12
  · exact rep13
  · exact rep14
  · exact rep15
  · exact rep16
  · exact rep17
  · exact rep18
  · exact rep19
  · exact rep20
  · exact rep21
  · exact rep22
  · exact rep23
  · exact rep24
  · exact rep25
  · exact rep26
  · exact rep27
  · exact rep28
  · exact rep29
  · exact rep30
  · exact rep31
  · exact rep32
  · exact rep33
  · exact rep34
  · exact rep35
  · exact rep36
  · exact rep37
  · exact rep38
  · exact rep39
  · exact rep40
  · exact rep41
  · exact rep42
  · exact rep43
  · exact rep44
  · exact rep45
  · exact rep46
  · exact rep47
  · exact rep48
  · exact rep49
theorem allInjective (i : Fin 50) : Function.Injective (representativeRow i) := by
  fin_cases i
  · exact inj0
  · exact inj1
  · exact inj2
  · exact inj3
  · exact inj4
  · exact inj5
  · exact inj6
  · exact inj7
  · exact inj8
  · exact inj9
  · exact inj10
  · exact inj11
  · exact inj12
  · exact inj13
  · exact inj14
  · exact inj15
  · exact inj16
  · exact inj17
  · exact inj18
  · exact inj19
  · exact inj20
  · exact inj21
  · exact inj22
  · exact inj23
  · exact inj24
  · exact inj25
  · exact inj26
  · exact inj27
  · exact inj28
  · exact inj29
  · exact inj30
  · exact inj31
  · exact inj32
  · exact inj33
  · exact inj34
  · exact inj35
  · exact inj36
  · exact inj37
  · exact inj38
  · exact inj39
  · exact inj40
  · exact inj41
  · exact inj42
  · exact inj43
  · exact inj44
  · exact inj45
  · exact inj46
  · exact inj47
  · exact inj48
  · exact inj49
def registered (i : Fin 50) : Registered i := ⟨threeDigits (packedRows i.val),allRows i,allInjective i⟩
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def chart0 : Chart where
  move := permutation (fun x => pointDigit 0x4a307b9ac5a928398a418820 x.val) (fun x => pointDigit 0x4a307b9ac5a928398a418820 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c688 x.val) (fun x => heavyDigit 0x2c688 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart1 : Chart where
  move := permutation (fun x => pointDigit 0x464f835cc5a92520d0730820 x.val) (fun x => pointDigit 0x464f835cc5a92520d0730820 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b888 x.val) (fun x => heavyDigit 0x2b888 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart2 : Chart where
  move := permutation (fun x => pointDigit 0x4a307b9ac52d2831ca320440 x.val) (fun x => pointDigit 0x4a307b9ac52d2831ca320440 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c681 x.val) (fun x => heavyDigit 0x2c681 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart3 : Chart where
  move := permutation (fun x => pointDigit 0x464f835cc52d251910638440 x.val) (fun x => pointDigit 0x464f835cc52d251910638440 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b881 x.val) (fun x => heavyDigit 0x2b881 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart4 : Chart where
  move := permutation (fun x => pointDigit 0x46507b9ab629274188518801 x.val) (fun x => pointDigit 0x46507b9ab629274188518801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c650 x.val) (fun x => heavyDigit 0x2c650 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart5 : Chart where
  move := permutation (fun x => pointDigit 0x46127b9ab629274188518801 x.val) (fun x => pointDigit 0x42517b9ab629274188518801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c650 x.val) (fun x => heavyDigit 0x2c650 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart6 : Chart where
  move := permutation (fun x => pointDigit 0x464f839ab629274188518801 x.val) (fun x => pointDigit 0x464f839ab629274188518801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c650 x.val) (fun x => heavyDigit 0x2c650 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart7 : Chart where
  move := permutation (fun x => pointDigit 0x424f8b9ab629274188518801 x.val) (fun x => pointDigit 0x45f2839ab629274188518801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c650 x.val) (fun x => heavyDigit 0x2c650 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart8 : Chart where
  move := permutation (fun x => pointDigit 0x460f939ab629274188518801 x.val) (fun x => pointDigit 0x3e51839ab629274188518801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c650 x.val) (fun x => heavyDigit 0x2c650 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart9 : Chart where
  move := permutation (fun x => pointDigit 0x4a307b5cb6292428ce830801 x.val) (fun x => pointDigit 0x4a307b5cb6292428ce830801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b850 x.val) (fun x => heavyDigit 0x2b850 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart10 : Chart where
  move := permutation (fun x => pointDigit 0x4a2f835cb6292428ce830801 x.val) (fun x => pointDigit 0x4a2f835cb6292428ce830801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b850 x.val) (fun x => heavyDigit 0x2b850 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart11 : Chart where
  move := permutation (fun x => pointDigit 0x49f1835cb6292428ce830801 x.val) (fun x => pointDigit 0x4a0f8b5cb6292428ce830801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b850 x.val) (fun x => heavyDigit 0x2b850 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def chart12 : Chart where
  move := permutation (fun x => pointDigit 0x49f08b5cb6292428ce830801 x.val) (fun x => pointDigit 0x49f08b5cb6292428ce830801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b850 x.val) (fun x => heavyDigit 0x2b850 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart13 : Chart where
  move := permutation (fun x => pointDigit 0x3e30935cb6292428ce830801 x.val) (fun x => pointDigit 0x3e30935cb6292428ce830801 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b850 x.val) (fun x => heavyDigit 0x2b850 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart14 : Chart where
  move := permutation (fun x => pointDigit 0x42517b9ab531273208328041 x.val) (fun x => pointDigit 0x46127b9aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart15 : Chart where
  move := permutation (fun x => pointDigit 0x3e51839ab531273208328041 x.val) (fun x => pointDigit 0x460f939aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart16 : Chart where
  move := permutation (fun x => pointDigit 0x45f2839ab531273208328041 x.val) (fun x => pointDigit 0x424f8b9aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart17 : Chart where
  move := permutation (fun x => pointDigit 0x424f8b9ab531273208328041 x.val) (fun x => pointDigit 0x45f2839aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart18 : Chart where
  move := permutation (fun x => pointDigit 0x41f28b9ab531273208328041 x.val) (fun x => pointDigit 0x41f28b9aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart19 : Chart where
  move := permutation (fun x => pointDigit 0x41f1939ab531273208328041 x.val) (fun x => pointDigit 0x3e128b9aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart20 : Chart where
  move := permutation (fun x => pointDigit 0x3e11939ab531273208328041 x.val) (fun x => pointDigit 0x3e11939aa62d2641c6520402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c642 x.val) (fun x => heavyDigit 0x2c611 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart21 : Chart where
  move := permutation (fun x => pointDigit 0x4a117b5cb53124194e640041 x.val) (fun x => pointDigit 0x4a117b5ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart22 : Chart where
  move := permutation (fun x => pointDigit 0x42327b5cb53124194e640041 x.val) (fun x => pointDigit 0x42327b5ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart23 : Chart where
  move := permutation (fun x => pointDigit 0x3e32835cb53124194e640041 x.val) (fun x => pointDigit 0x422f935ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def chart24 : Chart where
  move := permutation (fun x => pointDigit 0x41f28b5cb53124194e640041 x.val) (fun x => pointDigit 0x41f28b5ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart25 : Chart where
  move := permutation (fun x => pointDigit 0x3e128b5cb53124194e640041 x.val) (fun x => pointDigit 0x41f1935ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart26 : Chart where
  move := permutation (fun x => pointDigit 0x3e30935cb53124194e640041 x.val) (fun x => pointDigit 0x3e30935ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart27 : Chart where
  move := permutation (fun x => pointDigit 0x3e11935cb53124194e640041 x.val) (fun x => pointDigit 0x3e11935ca62d23290c838402 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b842 x.val) (fun x => heavyDigit 0x2b811 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart28 : Chart where
  move := permutation (fun x => pointDigit 0x46507b9aa62d2641c6520402 x.val) (fun x => pointDigit 0x46507b9ab531273208328041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c611 x.val) (fun x => heavyDigit 0x2c642 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart29 : Chart where
  move := permutation (fun x => pointDigit 0x46127b9aa62d2641c6520402 x.val) (fun x => pointDigit 0x42517b9ab531273208328041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c611 x.val) (fun x => heavyDigit 0x2c642 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart30 : Chart where
  move := permutation (fun x => pointDigit 0x464f839aa62d2641c6520402 x.val) (fun x => pointDigit 0x464f839ab531273208328041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c611 x.val) (fun x => heavyDigit 0x2c642 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart31 : Chart where
  move := permutation (fun x => pointDigit 0x424f8b9aa62d2641c6520402 x.val) (fun x => pointDigit 0x45f2839ab531273208328041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c611 x.val) (fun x => heavyDigit 0x2c642 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart32 : Chart where
  move := permutation (fun x => pointDigit 0x460f939aa62d2641c6520402 x.val) (fun x => pointDigit 0x3e51839ab531273208328041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c611 x.val) (fun x => heavyDigit 0x2c642 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart33 : Chart where
  move := permutation (fun x => pointDigit 0x4a307b5ca62d23290c838402 x.val) (fun x => pointDigit 0x4a307b5cb53124194e640041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b811 x.val) (fun x => heavyDigit 0x2b842 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart34 : Chart where
  move := permutation (fun x => pointDigit 0x4a2f835ca62d23290c838402 x.val) (fun x => pointDigit 0x4a2f835cb53124194e640041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b811 x.val) (fun x => heavyDigit 0x2b842 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart35 : Chart where
  move := permutation (fun x => pointDigit 0x49f1835ca62d23290c838402 x.val) (fun x => pointDigit 0x4a0f8b5cb53124194e640041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b811 x.val) (fun x => heavyDigit 0x2b842 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def chart36 : Chart where
  move := permutation (fun x => pointDigit 0x49f08b5ca62d23290c838402 x.val) (fun x => pointDigit 0x49f08b5cb53124194e640041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b811 x.val) (fun x => heavyDigit 0x2b842 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart37 : Chart where
  move := permutation (fun x => pointDigit 0x3e30935ca62d23290c838402 x.val) (fun x => pointDigit 0x3e30935cb53124194e640041 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b811 x.val) (fun x => heavyDigit 0x2b842 x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart38 : Chart where
  move := permutation (fun x => pointDigit 0x42517b9aa5b1263a06428022 x.val) (fun x => pointDigit 0x46127b9aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart39 : Chart where
  move := permutation (fun x => pointDigit 0x3e51839aa5b1263a06428022 x.val) (fun x => pointDigit 0x460f939aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart40 : Chart where
  move := permutation (fun x => pointDigit 0x45f2839aa5b1263a06428022 x.val) (fun x => pointDigit 0x424f8b9aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart41 : Chart where
  move := permutation (fun x => pointDigit 0x424f8b9aa5b1263a06428022 x.val) (fun x => pointDigit 0x45f2839aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart42 : Chart where
  move := permutation (fun x => pointDigit 0x41f28b9aa5b1263a06428022 x.val) (fun x => pointDigit 0x41f28b9aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart43 : Chart where
  move := permutation (fun x => pointDigit 0x41f1939aa5b1263a06428022 x.val) (fun x => pointDigit 0x3e128b9aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart44 : Chart where
  move := permutation (fun x => pointDigit 0x3e11939aa5b1263a06428022 x.val) (fun x => pointDigit 0x3e11939aa5b1263a06428022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2c60a x.val) (fun x => heavyDigit 0x2c60a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart45 : Chart where
  move := permutation (fun x => pointDigit 0x4a117b5ca5b123214c740022 x.val) (fun x => pointDigit 0x4a117b5ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart46 : Chart where
  move := permutation (fun x => pointDigit 0x42327b5ca5b123214c740022 x.val) (fun x => pointDigit 0x42327b5ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart47 : Chart where
  move := permutation (fun x => pointDigit 0x3e32835ca5b123214c740022 x.val) (fun x => pointDigit 0x422f935ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def chart48 : Chart where
  move := permutation (fun x => pointDigit 0x41f28b5ca5b123214c740022 x.val) (fun x => pointDigit 0x41f28b5ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart49 : Chart where
  move := permutation (fun x => pointDigit 0x3e128b5ca5b123214c740022 x.val) (fun x => pointDigit 0x41f1935ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart50 : Chart where
  move := permutation (fun x => pointDigit 0x3e30935ca5b123214c740022 x.val) (fun x => pointDigit 0x3e30935ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
def chart51 : Chart where
  move := permutation (fun x => pointDigit 0x3e11935ca5b123214c740022 x.val) (fun x => pointDigit 0x3e11935ca5b123214c740022 x.val) (by decide +kernel) (by decide +kernel)
  rows := permutation (fun x => heavyDigit 0x2b80a x.val) (fun x => heavyDigit 0x2b80a x.val) (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel
end MarkedClassData

namespace MarkedClassData
open MarkedTripleDesign KernelRup
def charts (i : Nat) : Chart := (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 1 then (bif i.testBit 0 then chart51 else chart50) else (bif i.testBit 0 then chart49 else chart48)) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart47 else chart46) else (bif i.testBit 0 then chart45 else chart44)) else (bif i.testBit 1 then (bif i.testBit 0 then chart43 else chart42) else (bif i.testBit 0 then chart41 else chart40))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart39 else chart38) else (bif i.testBit 0 then chart37 else chart36)) else (bif i.testBit 1 then (bif i.testBit 0 then chart35 else chart34) else (bif i.testBit 0 then chart33 else chart32))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart31 else chart30) else (bif i.testBit 0 then chart29 else chart28)) else (bif i.testBit 1 then (bif i.testBit 0 then chart27 else chart26) else (bif i.testBit 0 then chart25 else chart24))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart23 else chart22) else (bif i.testBit 0 then chart21 else chart20)) else (bif i.testBit 1 then (bif i.testBit 0 then chart19 else chart18) else (bif i.testBit 0 then chart17 else chart16)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart15 else chart14) else (bif i.testBit 0 then chart13 else chart12)) else (bif i.testBit 1 then (bif i.testBit 0 then chart11 else chart10) else (bif i.testBit 0 then chart9 else chart8))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then chart7 else chart6) else (bif i.testBit 0 then chart5 else chart4)) else (bif i.testBit 1 then (bif i.testBit 0 then chart3 else chart2) else (bif i.testBit 0 then chart1 else chart0))))))
end MarkedClassData

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def positives (i : Nat) : Nat := (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 1 then 0x2000000 else (bif i.testBit 0 then 0x100000 else 0x80)) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2 else 0x440200040000000000000000100000080000040000020000008000002000000) else (bif i.testBit 0 then 0x220100020000000000000000080000040000020000010000004000001000000 else 0x110080010000000000000000040000020000010000008000002000000800000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x88040008000000000000000020000010000008000004000001000000400000 else 0x404020004000020004000800000000000000000000002000000800000200000) else (bif i.testBit 0 then 0x202010002000010002000400000000000000000000001000000400000100000 else 0x101008001000008001000200000000000000000000000800000200000080000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80804000800004000800100000000000000000000000400000100000040000 else 0x780402000400000000000000000000000000000000000200000080000020000) else (bif i.testBit 0 then 0x44001000200000000400080000000008000004000000000000000000010000 else 0x22000800100000000200040000000004000002000000000000000000008000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x11000400080000000100020000000002000001000000000000000000004000 else 0x8800200040000000080010000000001000000800000000000000000002000) else (bif i.testBit 0 then 0x78400100020000000000000000000000800000400000000000000000001000 else 0x7c00080010000000040008000000000000000000000000000000000000800))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x221000008002000000004010000000000000200000000000040000000000 else 0x110800004001000000002008000000000000100000000000020000000000) else (bif i.testBit 0 then 0x88400002000800000001004000000000000080000000000010000000000 else 0x44200001000400000000802000000000000040000000000008000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3c2100000800000000000001000000000000020000000000004000000000 else 0x3e080000400200000000400000000000000000000000000002000000000) else (bif i.testBit 0 then 0x1f80000300000000000200000000000000010000000000000000000000 else 0x44208000100020000000800000400000000000100000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x22104000080010000000400000200000000000080000000000000000 else 0x11082000040008000000200000100000000000040000000000000000) else (bif i.testBit 0 then 0x8841000020004000000100000080000000000020000000000000000 else 0x78420800000000000000080000040000000000010000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x7c10400010002000000000000000000000000008000000000000000 else 0x3f0280000001000000000000020000000000000000000000000000) else (bif i.testBit 0 then 0xfe40008000000000040000000000000000000000000000000000 else 0x180000000000000000000000000000000000000000000000400)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x140000000000000000000000000000000000000001000000000 else 0xc0000000000000000000000000000000004000000000000000) else (bif i.testBit 0 then 0x22100000000000000000010000008000000000000000000200 else 0x11080000000000000000008000004000000000000000000100)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8840000000000000000004000002000000000000000000080 else 0x4420000000000000000002000001000000000000000000040) else (bif i.testBit 0 then 0x3c210000000000000000000000000000000000000000000020 else 0x3e08000000000000000000000000800000000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1f8000000000000000001000000000000000000000000000 else 0x4420000000020000000000000400000000000800000000) else (bif i.testBit 0 then 0x2210000000010000000000000200000000000400000000 else 0x1108000000008000000000000100000000000200000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x884000000004000000000000080000000000100000000 else 0x7842000000000000000000000000000000000080000000) else (bif i.testBit 0 then 0x7c1000000000000000000000040000000000000000000 else 0x3f000000002000000000000000000000000000000000)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x884000001000000800000000002000000000000000 else 0x442000000800000400000000001000000000000000) else (bif i.testBit 0 then 0x221000000400000200000000000800000000000000 else 0x110800000200000100000000000400000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0xf08400000000000000000000000200000000000000 else 0xf8200000000000080000000000000000000000000) else (bif i.testBit 0 then 0x7e00000100000000000000000000000000000000 else 0x110821000000000000000000000000000000010))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x88410800000000000000000000000000000008 else 0x44208400000000000000000000000000000004) else (bif i.testBit 0 then 0x22104200000000000000000000000000000002 else 0x1e1080000000000000000000000000000000001)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1f040100000000000000000000000000000000 else 0xfc2000000000000000000000000000000000) else (bif i.testBit 0 then 0x3e000000000000000000000000000000000 else 0x1f00000000000000000000000000000000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x88410800000000000000000040000000 else 0x44208400000000000000000020000000) else (bif i.testBit 0 then 0x22104200000000000000000010000000 else 0x11082100000000000000000008000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0xf0840000000000000000000004000000 else 0xf820080000000000000000000000000) else (bif i.testBit 0 then 0x7e1000000000000000000000000000 else 0x1f000000000000000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0xf80000000000000000000000000 else 0x44208400000100000000000000) else (bif i.testBit 0 then 0x22104200000080000000000000 else 0x11082100000040000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8841080000020000000000000 else 0x78420000000010000000000000) else (bif i.testBit 0 then 0x7c10040000000000000000000 else 0x3f0800000000000000000000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0xf800000000000000000000 else 0x7c0000000000000000000) else (bif i.testBit 0 then 0x22102100000000000000 else 0x11081080000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8840840000000000000 else 0x4420420000000000000) else (bif i.testBit 0 then 0x3c210010000000000000 else 0x3e08200000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1fc000000000000000 else 0x4000000000000000) else (bif i.testBit 0 then 0x3e00000000000000 else 0x1f0000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8840840000000 else 0x4420420000000) else (bif i.testBit 0 then 0x2210210000000 else 0x1108108000000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0xf084004000000 else 0xf82080000000) else (bif i.testBit 0 then 0x7f000000000 else 0x1000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0xf80000000 else 0x7c000000) else (bif i.testBit 0 then 0x2210210 else 0x1108108))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x884084 else 0x442042) else (bif i.testBit 0 then 0x3c21001 else 0x3e0820)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1fc00 else 0x400) else (bif i.testBit 0 then 0x3e0 else 0x1f)))))))
def negatives (i : Nat) : Nat := (bif i.testBit 9 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2400204002010044810080220104042200444108405101201442100482 else 0x2800202002010044810040420102042400444110404901201442100482) else (bif i.testBit 0 then 0x2400204002010044210080220104042800444108405101801412100482 else 0x2400108001010044210080220108042400448108406081801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x2200202002010044840040420102048100501110404901201442100482 else 0x2200108001010044280080220102050100481208405101801222100482) else (bif i.testBit 0 then 0x2200202001010044240040420102050100601210406041801222100482 else 0x2200084002010044240080808108048100481408406081801412100482))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2800081002010050810080808108042200484088405101201822100482 else 0x2800201002010048810040420102042400484090404901201442100482) else (bif i.testBit 0 then 0x2800201002010050210080220102042800484088405101801222100482 else 0x3000044000410048840040810102050100484090404901201822100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x2800048000410050280080220102050100484088405101801222100482 else 0x2400048000410048240040420108048100508090406041801412100482) else (bif i.testBit 0 then 0x240010800041004418008022010104820050810a005021201442100482 else 0x3000084000410044140040810101050200484410806021801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2800202000410044120040420101050400604110806021801412100482 else 0x220008400201004418008080810404220048440a005021201442100482) else (bif i.testBit 0 then 0x2200084002010044140040810108042200484410806021801222100482 else 0x2200088001010044140040420108042200488210806021801222100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x2400204002010044810080220104042200444104805102101442100482 else 0x3000102001010044210080808102042800448206005042101822100482) else (bif i.testBit 0 then 0x2200102002010044280080808102048100501406005042101442100482 else 0x2200102001010044280080808102050100601206005042101822100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2200102002010044280040810102048100501406005044101242100482 else 0x2200102002010044820040810108048100501104805104101812100482) else (bif i.testBit 0 then 0x2800081002010050810080808108042200484084805102101822100482 else 0x2800042000410050280080808102050100604086005042101822100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3000044000410048820040810104050100484084805104101812100482 else 0x2400044000410048280040810104050100604086005044101812100482) else (bif i.testBit 0 then 0x2400048001010050140080220108042200448104806082801122100482 else 0x2400044002010048180040810104042200444406005044201142100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2400048001010048180040420104042200448206005044201142100482 else 0x3000081001010050140080808101050200481404806082801122100482) else (bif i.testBit 0 then 0x2400201001010050140080220101050200601104806082801122100482 else 0x2400101002010048180040810101048200501406005044201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x2800201002010048120040420101048800481204805104801112100482 else 0x3000101001010048120040810101050400481404806084801112100482) else (bif i.testBit 0 then 0x220008400201004414008080810804820048140480608280140a100482 else 0x220010200101004418004081010205040060110600488420180a100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x220008800101004418004042010405020048120480510480120a100482 else 0x220008400201004414004081010804820048140480608480120a100482) else (bif i.testBit 0 then 0x300004400041004814004081010204880048808600488420180a100482 else 0x240004400041004818004081010405020060408600504420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x10000100010200022008200a001810402050100444410406041801222100482 else 0x10000040020400022008200c001220804050100444110404901801412100482) else (bif i.testBit 0 then 0x100001000084000220082009001808804050100444410406041801412100482 else 0x10000080020100028008200c001220802050100481210404901801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000800201000280082009001220802050100601210406041801222100482 else 0x10000040020100028008200c001220804050100501110404901801412100482) else (bif i.testBit 0 then 0x10000040010100030008200c001220808048100501110404901801412100482 else 0x100001000081000280082009001808804050100501410406041801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400204000220202008801220801050200604090406041801222100482 else 0x100000800088000220402008801409001050400484090404901801412100482) else (bif i.testBit 0 then 0x100000800202000220102008801420401050400604090406041801412100482 else 0x100001000044000300202008801220802042800484090404901801222100482)))))) else (bif i.testBit 8 then (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400048000280202008801220808042200508090406041801222100482 else 0x100000400044000300202008801220808042200604090406041801222100482) else (bif i.testBit 0 then 0x100001000044000300102008801220804042800484090404901801412100482 else 0x100000800042000300102008801420408042400604090406041801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x10000020010800022040200a001211002050100484090404901801222100482 else 0x10000020020400022020200c001220802050100484090404901801222100482) else (bif i.testBit 0 then 0x100000200204000220202009001220802050100604090406041801222100482 else 0x10000020020200022020200a001420402050100604090406041801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x10000020010200022040200a001810402050100604090406041801222100482 else 0x10000020020400022010200c001220804050100484090404901801412100482) else (bif i.testBit 0 then 0x10000020008800022040200a001409004050100484090404901801412100482 else 0x10000020008400022040200c001808804050100484090404901801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000200108000220102009001220808048100508090406041801412100482 else 0x100000200204000220102009001220804050100604090406041801412100482) else (bif i.testBit 0 then 0x100000200084000220402009001808804050100604090406041801412100482 else 0x10000020020200022010200a001420404050100604090406041801412100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x10000080020200022008200c001420402048100448206005044101242100482 else 0x10000040010800022008200a001211008048100448106004884101812100482) else (bif i.testBit 0 then 0x100000800088000220082009001409008048100448206005044101812100482 else 0x10000100010100030008200a001211002048100481406004884101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000101000300082009001211002048100501406005044101242100482 else 0x10000040020100028008200a001211004050100601106004884101812100482) else (bif i.testBit 0 then 0x10000040010100030008200a001211008048100601106004884101812100482 else 0x100000800081000300082009001409008048100601206005044101812100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400108000220402008801211001048200508086005044101242100482 else 0x100001000084000220202008801808801048800488086004884101812100482) else (bif i.testBit 0 then 0x100001000102000220102008801810401048800508086005044101812100482 else 0x100000800048000280402008801211002042400488086004884101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400048000280402008801211004042200508086005044101242100482 else 0x100000400044000300402008801211004042200604086005044101242100482) else (bif i.testBit 0 then 0x100000800048000280102008801211008042400488086004884101812100482 else 0x100001000042000280102008801810404042800508086005044101812100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x10000020010800022040200a001211002048100488086004884101242100482 else 0x10000020020400022020200c001220802048100488086004884101242100482) else (bif i.testBit 0 then 0x100000200108000220402009001211002048100508086005044101242100482 else 0x10000020020200022020200c001420402048100508086005044101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x10000020010200022040200c001810402048100508086005044101242100482 else 0x10000020010800022010200a001211008048100488086004884101812100482) else (bif i.testBit 0 then 0x10000020008800022020200a001409008048100488086004884101812100482 else 0x10000020008400022020200c001808808048100488086004884101812100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000200108000220102009001211008048100508086005044101812100482 else 0x100000200204000220102009001211004050100604086005044101812100482) else (bif i.testBit 0 then 0x100000200088000220202009001409008048100508086005044101812100482 else 0x10000020010200022010200c001810408048100508086005044101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040010800022040200a001211001050200444110804502801122100482 else 0x8000040020400022020200c001220801050200444110804502801122100482) else (bif i.testBit 0 then 0x8000040010800022040200a00121100104820044810a004484201142100482 else 0x8000040020400022020200c00122080104820044810a004484201142100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000044000300202009001220802042800444110804502801122100482 else 0x8000100004200030020200a001420402042800444110804502801122100482) else (bif i.testBit 0 then 0x8000040004400030020200c001220808042200444110804502801122100482 else 0x8000080004800028040200900121100204240044810a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000080004200028040200c00181040204240044810a004484201142100482 else 0x8000040004800028040200a00121100404220044810a004484201142100482) else (bif i.testBit 0 then 0x8000080020100028010200c001220801050200481210804502801122100482 else 0x8000080008100028040200c001808801050200481210804502801122100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040020100028020200c001220801050200501110804502801122100482 else 0x8000100010100030010200a00121100104820048140a004484201142100482) else (bif i.testBit 0 then 0x8000100008100030020200a00140900104820048140a004484201142100482 else 0x8000040010100030040200a00121100104820060110a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000084000220202008801808801050200484410806022801122100482 else 0x80000400204000220202008801220801050200604110806022801122100482) else (bif i.testBit 0 then 0x8000080008800022040200880140900104820048820a005024201142100482 else 0x8000040010800022040200880121100104820050810a005024201142100482)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800048000280102008801220808042200488210806022801122100482 else 0x80000400048000280202008801220808042200508110806022801122100482) else (bif i.testBit 0 then 0x80000400044000300202008801220808042200604110806022801122100482 else 0x8000100004400030010200880121100404220048440a005024201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040004800028040200880121100404220050810a005024201142100482 else 0x8000040004400030040200880121100404220060410a005024201142100482) else (bif i.testBit 0 then 0x80000200204000220202009001220802050100604110806022801122100482 else 0x8000020020200022020200a001420402050100604110806022801122100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000020010200022040200a001810402050100604110806022801122100482 else 0x8000020010800022040200900121100204810050810a005024201142100482) else (bif i.testBit 0 then 0x8000020020200022020200c00142040204810050810a005024201142100482 else 0x8000020010200022040200c00181040204810050810a005024201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000080020200022008200c00142040205040044411080450280140a100482 else 0x8000040020400022008200c00122080405020044411080450280140a100482) else (bif i.testBit 0 then 0x8000100010200022008200a00181040204880044810a00448420180a100482 else 0x8000040010800022008200a00121100804820044810a00448420180a100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000100010100030008200900122080204880050111080450280140a100482 else 0x8000040020100028008200c00122080405020050111080450280140a100482) else (bif i.testBit 0 then 0x8000040010100030008200c00122080804820050111080450280140a100482 else 0x8000080020100028008200900121100205040060110a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040020100028008200a00121100405020060110a00448420180a100482 else 0x8000040010100030008200a00121100804820060110a00448420180a100482) else (bif i.testBit 0 then 0x8000020020400022010200c00122080405020048409080450280140a100482 else 0x8000020008800022040200a00140900405020048409080450280140a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000020008400022040200c00180880405020048409080450280140a100482 else 0x8000020010800022010200a00121100804820048808a00448420180a100482) else (bif i.testBit 0 then 0x8000020008800022020200a00140900804820048808a00448420180a100482 else 0x8000020008400022020200c00180880804820048808a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000100008400022008200880180880405020048441080602280140a100482 else 0x8000080020200022008200880142040205040060411080602280140a100482) else (bif i.testBit 0 then 0x8000040010800022008200880122080804820050811080602280140a100482 else 0x8000040020400022008200880122080405020060411080602280140a100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000080008800022008200880140900804820048820a00502420180a100482 else 0x8000100010200022008200880181040204880050810a00502420180a100482) else (bif i.testBit 0 then 0x8000040010800022008200880121100804820050810a00502420180a100482 else 0x8000040020400022008200880121100405020060410a00502420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400108001010044010401220808042200448210406041801222100482 else 0x100000400204002010044010401220804042800444110404901801412100482) else (bif i.testBit 0 then 0x100000200108001010044080401220802050100481210404901801222100482 else 0x100000200202001010044040401420402050100601210406041801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000200102002010044020401808808048100501410406041801412100482 else 0x100000800201002010050010401220802042800484090404901801222100482) else (bif i.testBit 0 then 0x100000800081002010060010401409008042400484090404901801412100482 else 0x100001000044000410060040401211002050100484090404901801222100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000800048000410050080401220802050100484090404901801222100482 else 0x100000400048000410048040401420408048100508090406041801412100482) else (bif i.testBit 0 then 0x100000400204002010044010401211004042200444406005044101242100482 else 0x100000400108001010044010401211008042400448106004884101812100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000200204002010044040401211002048100481406004884101242100482 else 0x100000200102002010044080401810402048100501406005044101242100482) else (bif i.testBit 0 then 0x100000200202001010044020401409004050100601206005044101812100482 else 0x100001000101001010060010401211002042400488086004884101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000081001010050010401808804042800488086004884101812100482 else 0x100001000044000410060040401211002048100488086004884101242100482) else (bif i.testBit 0 then 0x100000800048000410050080401220802048100488086004884101242100482 else 0x100000400044000410048080401810404050100604086005044101812100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80000400044002010060040401211008042200444110804502801122100482 else 0x8000040004800101005008040122080404220044810a004484201142100482) else (bif i.testBit 0 then 0x80001000081001010060040401409001050200481210804502801122100482 else 0x8000080008100201005008040180880104820048140a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800081002010050010401808808042200484410806022801122100482 else 0x8000100008100101006001040140900404220048820a005024201142100482) else (bif i.testBit 0 then 0x80001000044000410048040401810402050100484410806022801122100482 else 0x8000080004800041004808040142040204810048820a005024201142100482))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000020020200201004404040142040204880050111080450280140a100482 else 0x8000020010200101004408040181040205040060110a00448420180a100482) else (bif i.testBit 0 then 0x8000080004800041004808040142040205040048409080450280140a100482 else 0x8000100004400041004804040181040204880048808a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000100008400041004401040180880405020048441080602280140a100482 else 0x8000080020200041004401040142040205040060411080602280140a100482) else (bif i.testBit 0 then 0x8000040010800041004401040122080804820050811080602280140a100482 else 0x8000040020400041004401040122080405020060411080602280140a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000080008800041004401040140900804820048820a00502420180a100482 else 0x8000100010200041004401040181040204880050810a00502420180a100482) else (bif i.testBit 0 then 0x8000040010800041004401040121100804820050810a00502420180a100482 else 0x8000040020400041004401040121100405020060410a00502420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x200602021000044040401420442001100601108406081201442100482 else 0x200488021000044040401409028001100481210404901201822100482) else (bif i.testBit 0 then 0x200502021000044020401808828001100601210406041201822100482 else 0x800448020400048080401420442001100484088405101201442100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800442020400050020401808828001100604090406041201822100482 else 0x400444020400048040401810428001100604090406041201822100482) else (bif i.testBit 0 then 0x40050800500004408040122084100120044810a004481201442100482 else 0x800602006000044020401409021001400444412004441201442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000502005000044020401808821001800448212004441201822100482 else 0x100048100500006004040140904100120048808a004481201442100482) else (bif i.testBit 0 then 0x800601006000050020401220821001800484090804501801222100482 else 0x200484006000044080401808824001100484412004821201442100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x200488005000044040401409028001100488212004821201822100482 else 0x200508005000044020401220828001100488210806021801222100482) else (bif i.testBit 0 then 0x200484006000044040401810428001100484410806021801222100482 else 0x200488005000044040401420428001100488210806021801222100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x200602021000044040401420442001100601104806082101442100482 else 0x200488021000044080401420424001100481204805104101242100482) else (bif i.testBit 0 then 0x800448020400048080401420442001100484084805102101442100482 else 0x1000444020400060020401211024001100484084805104101242100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x200488021000044040401409018001200481210804502101822100482 else 0x800448020400048080401420412001400484090804502101442100482) else (bif i.testBit 0 then 0x1000444020400048040401810412001800484090804502101822100482 else 0x1000484020400044010401808814001200484410806022101442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x800602020400044010401420412001400604110806022101442100482 else 0x400604020400044010401220814001200604110806022101442100482) else (bif i.testBit 0 then 0x400448005000050080401220824001100448106004884201142100482 else 0x1000442005000060020401409024001100448206005044201142100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400444006000048080401810424001100444406005044201142100482 else 0x400448005000048080401420424001100448206005044201142100482) else (bif i.testBit 0 then 0x1000501021000048010401810412001400481408406084201142100482 else 0x1000481021000060010401409014001200481208405104201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000481021000050010401808814001200481408406084201142100482 else 0x400601021000050010401220814001200601108406084201142100482) else (bif i.testBit 0 then 0x400444006000060040401211018001200444110804502801122100482 else 0x40044800500005008040122081400120044810a004484201142100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800481006000050010401808818001200484410806022801122100482 else 0x100048100500006001040140901400120048820a005024201142100482) else (bif i.testBit 0 then 0x80060200600004401040142044200180044410480510280140a100482 else 0x40050800500004401040122084800120044810480608280140a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x40050800500004401040121102800140044810600488420180a100482 else 0x80060100600004801040142044200180048408480510280140a100482) else (bif i.testBit 0 then 0x80048100600006001040140904800120048408480510280140a100482 else 0x100048100500005001040180882400180048808600488420180a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400800202000280082800810088820090081021210404901201822100482 else 0x4010000840003000828008040a0820088082021110404901201442100482) else (bif i.testBit 0 then 0x4008000880002800822008040a0820090084021210406041801222100482 else 0x400800202000280082200810088840090081021408406081801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x4008000880002800822008040a0840090084021108406081801412100482 else 0x400800042000300402800810088820202081024090404901201442100482) else (bif i.testBit 0 then 0x400800042000280402200810088840402081028088406081801412100482 else 0x40100010100030008210100808904010208102440a005021201442100482)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x4004002010002800821040080a044010208202810a005021201442100482 else 0x4004001010003000821040080a044010208402410a005021201442100482) else (bif i.testBit 0 then 0x4008000810003000821040040a0820202084024112004821201442100482 else 0x401000081000280082102004091020402082028112004821201822100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x4010001020003000828008080a0420088081021204805104101242100482 else 0x401000084000300082200804091020088082021406005044101242100482) else (bif i.testBit 0 then 0x400400048000280402200808089040102082028086005042101442100482 else 0x4010000420003002028008080a0420202081024084805104101242100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400800042000300402800810090420202081024084805104101242100482 else 0x400800201000280082801010088810110081021210804502101822100482) else (bif i.testBit 0 then 0x400400201000280082802010090410110082021110804502101822100482 else 0x40100010100030008220200409101010808102140a004484101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x400200204000220202801010088810110081024090804502101822100482 else 0x4002002040002201022040040a0810108082028092004442101442100482) else (bif i.testBit 0 then 0x400200108000220102202004091010110084024092004442101822100482 else 0x40020010800022040220200409101010808102808a004484101242100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x4002002040002202022040040a081010808102808a004484101242100482 else 0x40100010200022008220080808901040808102820a005024101812100482) else (bif i.testBit 0 then 0x40100008400022008220080409101040808202810a005024101812100482 else 0x40080008800022008220080409101021008402410a005024101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x401000081000300202101008089020202080824406005044201142100482 else 0x4002000840003002021040040a0820088084021106004884201142100482) else (bif i.testBit 0 then 0x4002001020003001021040080a0420088084021206005044201142100482 else 0x400400204000220202200810088810110080824410406042801122100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400800088000220402200804091010210080824108405104801112100482 else 0x4010000840002202022008040a0810408080828108406084801112100482) else (bif i.testBit 0 then 0x4008000480002801022008040a0810110084021210406042801122100482 else 0x400400044000300402800810090410108082021108405104201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x400200204000220202101010088810110081024410806022801122100482 else 0x40020010800022040210100808901010808102820a005024201142100482) else (bif i.testBit 0 then 0x40080020100028008210101008884011008102140480608280140a100482 else 0x4004002010002800821040080a044011008202110480510280140a100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x40020010800022040210100808904011008102408480510280140a100482 else 0x40020008800022020210100808902021008402408600504420180a100482) else (bif i.testBit 0 then 0x4002002020002202021040080a042021008102408480510480120a100482 else 0x40020010200022040210201009042040808102808480608480120a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000008000880002800820088040a0800890204021210406041801222100482 else 0x1000010000840003000820088040a0800888802021110404901801412100482) else (bif i.testBit 0 then 0x10000080020100028008200c0040a0800910101021210404901801222100482 else 0x10000040020100028008200a010090400910102021410406041801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1000010000440003002020088040a0800902801024090404901801222100482 else 0x100000800042000300402008810088800a02801024090404901801412100482) else (bif i.testBit 0 then 0x1000010000420002801020088080a0400c02402028090406041801412100482 else 0x10000020010800022040200a004091000910101024090404901801222100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x10000020020400022020200c0040a0800910101024090404901801222100482 else 0x100000200084000220402009010088800c08102028090406041801412100482) else (bif i.testBit 0 then 0x100001000084000300082008804091000888202021406005044101242100482 else 0x100000800088000280082008804091000890404021106004884101812100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x10000100010100030008200a004091000908101021406004884101242100482 else 0x10000040010100030008200c0080a0400908104021206005044101242100482) else (bif i.testBit 0 then 0x100000800048000280402008804091000902401028086004884101242100482 else 0x100001000042000280202008808089000c02401028086004884101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000800042000300102008810090400a02804024086005044101812100482 else 0x10000020010800022040200a004091000908101028086004884101242100482) else (bif i.testBit 0 then 0x10000020020400022020200c0040a0800908101028086004884101242100482 else 0x100000200088000220202009008089000a10104024086005044101812100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040010100030040200a010090400902800824110804502801122100482 else 0x8000040020100028020200c0080a040090240082810a004484201142100482) else (bif i.testBit 0 then 0x8000020008800028040200a004091000890202021110804502801122100482 else 0x8000020008400030020200c0040a080088820402110a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800042000280402008810088800c02201028210806022801122100482 else 0x80001000042000300202008808089000a0220102440a005024201142100482) else (bif i.testBit 0 then 0x80000200204000220202009010088800910101024410806022801122100482 else 0x8000020010800022040200900808900090810102820a005024201142100482)))))))) else (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040020100028008200c0080a040091040202111080450280140a100482 else 0x8000040010100030008200a01009040090880402110a00448420180a100482) else (bif i.testBit 0 then 0x8000020010800022040200900808900091040102409080450280140a100482 else 0x8000020020400022020200901008880090880102808a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800202000220082008810088800a1020102441080602280140a100482 else 0x800004001080002200820088080a040091040402411080602280140a100482) else (bif i.testBit 0 then 0x800010000840002200820088040a0800c0820202811080602280140a100482 else 0x800008000880002200820088040a0800a1020402411080602280140a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000102000220082008808089000c0820102820a00502420180a100482 else 0x8000040020400022008200881009040090880202810a00502420180a100482) else (bif i.testBit 0 then 0x80001000084000220082008804091000c0820202810a00502420180a100482 else 0x80000800088000220082008804091000a1020402410a00502420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400204000410044040410090400910100824410406041801222100482 else 0x1000008000880004100440804040a0800a10100824110404901801412100482) else (bif i.testBit 0 then 0x100000800202000410044020410088800a10100824410406041801412100482 else 0x1000002001080010100440804040a0800910101021210404901801222100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1000002001080010100440204040a0800910104021210406041801222100482 else 0x1000002000880010100440804040a0800a10102021110404901801412100482) else (bif i.testBit 0 then 0x1000002000840020100440804040a0800c08102021110404901801412100482 else 0x100000200202001010044020410088800a10102021410406041801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000008000880004100500104040a0800890204024090406041801222100482 else 0x100001000102000410060010408089000890401024090404901801412100482) else (bif i.testBit 0 then 0x1000004001080004100480104080a0400890404024090406041801412100482 else 0x1000008002010020100500104040a0800902801024090404901801222100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1000010000810010100500104040a0800c02202028090406041801222100482 else 0x1000008000810020100500104040a0800c02204024090406041801222100482) else (bif i.testBit 0 then 0x1000008002010020100480104040a0800a02801024090404901801412100482 else 0x1000004001010020100480104080a0400c02404024090406041801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000044000410060040404091000910101024090404901801222100482 else 0x1000008000480004100500804040a0800910101024090404901801222100482) else (bif i.testBit 0 then 0x1000008000480004100500204040a0800910104024090406041801222100482 else 0x1000004000480004100500404080a0400910104024090406041801222100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400044000410060040410090400910104024090406041801222100482 else 0x1000008000480004100480804040a0800a10101024090404901801412100482) else (bif i.testBit 0 then 0x100001000042000410060040408089000a10101024090404901801412100482 else 0x100000800042000410060080410088800a10101024090404901801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000010000440004100480204040a0800c08102028090406041801412100482 else 0x1000008000480004100480204040a0800a10104024090406041801412100482) else (bif i.testBit 0 then 0x100000800042000410060020410088800a10104024090406041801412100482 else 0x1000004000480004100480404080a0400a10104024090406041801412100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1000004001080004100440804080a0400908100828206005044101242100482 else 0x100001000084000410044040404091000c08100828106004884101812100482) else (bif i.testBit 0 then 0x100001000102000410044020408089000c08100828206005044101812100482 else 0x100000200204002010044040404091000908101021406004884101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000200204002010044020404091000908102021406005044101242100482 else 0x100000200088001010044040404091000a10104021106004884101812100482) else (bif i.testBit 0 then 0x100000200084002010044040404091000c08104021106004884101812100482 else 0x100000200102002010044020408089000c08104021206005044101812100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000084000410060010404091000888202028086005044101242100482 else 0x100000800202000410050010410088800888801028086004884101812100482) else (bif i.testBit 0 then 0x100000400204000410048010410090400888802028086005044101812100482 else 0x100001000101001010060010404091000902401028086004884101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000081001010060010404091000a02202028086005044101242100482 else 0x100000800081002010060010404091000a02204024086005044101242100482) else (bif i.testBit 0 then 0x100001000101001010048010404091000c02401028086004884101812100482 else 0x100000400201001010048010410090400a02802028086005044101812100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000044000410060040404091000908101028086004884101242100482 else 0x1000008000480004100500804040a0800908101028086004884101242100482) else (bif i.testBit 0 then 0x100001000044000410060020404091000908102028086005044101242100482 else 0x1000004000480004100500804080a0400908102028086005044101242100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x100000400044000410060080410090400908102028086005044101242100482 else 0x100001000044000410048040404091000c08101028086004884101812100482) else (bif i.testBit 0 then 0x100001000042000410050040408089000c08101028086004884101812100482 else 0x100000800042000410050080410088800c08101028086004884101812100482)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x100001000044000410048020404091000c08102028086005044101812100482 else 0x100000800048000410048020404091000a10104024086005044101812100482) else (bif i.testBit 0 then 0x100001000042000410050020408089000c08102028086005044101812100482 else 0x100000400044000410048080410090400c08102028086005044101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000084000410060040404091000890200824110804502801122100482 else 0x800008000880004100500804040a0800890200824110804502801122100482) else (bif i.testBit 0 then 0x8000100008400041006004040409100088820082810a004484201142100482 else 0x800008000880004100500804040a080088820082810a004484201142100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800008002010020100500204040a0800902800824110804502801122100482 else 0x800004002010020100500404080a0400902800824110804502801122100482) else (bif i.testBit 0 then 0x800008000810020100500804040a0800c02200824110804502801122100482 else 0x8000100010100101006002040409100090240082810a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8000040010100101006008041009040090240082810a004484201142100482 else 0x80001000081001010060040404091000a0220082810a004484201142100482) else (bif i.testBit 0 then 0x800002001080010100480804040a0800890201021210804502801122100482 else 0x80000200102001010060080410088800890201021210804502801122100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800002000880010100500804040a0800890202021110804502801122100482 else 0x8000020020400201004804040409100088820102140a004484201142100482) else (bif i.testBit 0 then 0x8000020020200201005004040808900088820102140a004484201142100482 else 0x8000020008400201006004040409100088820402110a004484201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800202000410050010410088800890201024410806022801122100482 else 0x800008000880004100500104040a0800890204024110806022801122100482) else (bif i.testBit 0 then 0x8000100010200041006001040808900088820102820a005024201142100482 else 0x8000100008400041006001040409100088820202810a005024201142100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800010001010010100480104040a0800c02201028210806022801122100482 else 0x800010000810010100500104040a0800c02202028110806022801122100482) else (bif i.testBit 0 then 0x800008000810020100500104040a0800c02204024110806022801122100482 else 0x80000800201002010048010404091000a0220102440a005024201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000081001010060010404091000a0220202810a005024201142100482 else 0x80000800081002010060010404091000a0220402410a005024201142100482) else (bif i.testBit 0 then 0x800008000480004100500204040a0800910104024110806022801122100482 else 0x800004000480004100500404080a0400910104024110806022801122100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80000400044000410060040410090400910104024110806022801122100482 else 0x8000100004400041006002040409100090810202810a005024201142100482) else (bif i.testBit 0 then 0x800004000480004100500804080a040090810202810a005024201142100482 else 0x8000040004400041006008041009040090810202810a005024201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x800004001080004100440804080a040091040082411080450280140a100482 else 0x800008000880004100440804040a0800a1020082411080450280140a100482) else (bif i.testBit 0 then 0x8000040020400041004404041009040090880082810a00448420180a100482 else 0x80001000084000410044040404091000c0820082810a00448420180a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800002002040020100440204040a080090880202111080450280140a100482 else 0x800002000880010100440804040a0800a1020202111080450280140a100482) else (bif i.testBit 0 then 0x800002000840020100440804040a0800c0820202111080450280140a100482 else 0x8000020010800101004402040409100091040402110a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000200088001010044040404091000a1020402110a00448420180a100482 else 0x80000200084002010044040404091000c0820402110a00448420180a100482) else (bif i.testBit 0 then 0x800008000480004100480804040a0800a1020102409080450280140a100482 else 0x80001000042000410060040408089000a1020102409080450280140a100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800042000410060080410088800a1020102409080450280140a100482 else 0x80001000044000410048040404091000c0820102808a00448420180a100482) else (bif i.testBit 0 then 0x80001000042000410050040408089000c0820102808a00448420180a100482 else 0x80000800042000410050080410088800c0820102808a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x80000800202000410044010410088800a1020102441080602280140a100482 else 0x800004001080004100440104080a040091040402411080602280140a100482) else (bif i.testBit 0 then 0x800010000840004100440104040a0800c0820202811080602280140a100482 else 0x800008000880004100440104040a0800a1020402411080602280140a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x80001000102000410044010408089000c0820102820a00502420180a100482 else 0x8000040020400041004401041009040090880202810a00502420180a100482) else (bif i.testBit 0 then 0x80001000084000410044010404091000c0820202810a00502420180a100482 else 0x80000800088000410044010404091000a1020402410a00502420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000484000304080008884003000888202021108405101201442100482 else 0x800602000281080008890002400890401021408406081801412100482) else (bif i.testBit 0 then 0x40050100030408000a090002400908104021108406081201442100482 else 0x800442000304100008850002800a02204024090406041201442100482))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x800442000301400008890002400a02801024088405101801412100482 else 0x800442000281400008890002400c02401028088406081801412100482) else (bif i.testBit 0 then 0x800442000301400008850002800a02801024090404901801412100482 else 0x200604000224100009050002800908102028090406041201442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x20050200022140000a090002400c08101028088406081801412100482 else 0x200484000221400009050002800c08102028090406041801412100482) else (bif i.testBit 0 then 0x400601000280a0000a09000240090280082810a004481201822100482 else 0x1000481000280a0000a084003000c0220082810a004481201822100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1000501000300900009048003000902400824412004441201442100482 else 0x800601000280900009050002800902800828212004441201822100482) else (bif i.testBit 0 then 0x800481000300c00009050002800a02800824110804501801412100482 else 0x200488000280a0000a08400300089020402110a004481201822100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x200484000300c00009050002800888802021110804501801412100482 else 0x200488000280c00009048003000890402021110804501801412100482) else (bif i.testBit 0 then 0x400444000300a0000889000240090280402410a005021201822100482 else 0x400448000280c00008848003000902402028112004821201442100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400444000300a00008850002800902804024112004821201822100482 else 0x800442000280c00008850002800c02201028210806021801222100482) else (bif i.testBit 0 then 0x200604000220a00009050002800910101024410806021801222100482 else 0x200484000220c00009050002800c08102028110806021801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000484000304080008884003000888202021104805102101442100482 else 0x1000484000301080008884003000888202021406005042101442100482) else (bif i.testBit 0 then 0x800488000281080008884003000890204021206005042101822100482 else 0x1000502000304080008848003000888201021204805104101242100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x40050100030408000a090002400908104021104806082101442100482 else 0x100050100030108000a084003000908101021406004882101442100482) else (bif i.testBit 0 then 0x1000501000304080009048003000908101021204805104101242100482 else 0x800448000281400008884003000902401028086004882101442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x400444000301200008890002400902804024086005042101822100482 else 0x1000442000304200008848003000a02201024084805104101242100482) else (bif i.testBit 0 then 0x1000442000281200008848003000c02401028086004884101812100482 else 0x20050800022140000a084003000908101028086004882101442100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x200604000224200009050002800908101028084806084101242100482 else 0x200488000221200009048003000a10104024086005044101812100482) else (bif i.testBit 0 then 0x800488000220c00008884003000a1020082410480510280140a100482 else 0x400604000220a0000885000280090880082810600488420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1000502000220900008848003000c0820082820600504420180a100482 else 0x400444000300c0000889000240090880202110480510280140a100482) else (bif i.testBit 0 then 0x400444000300a0000885000280090880402110600488420180a100482 else 0x400448000280a0000884800300091040402110600488420180a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3000042020080202008808089000c02221000888405101201822100482 else 0x2400048020080402008808089000902412000890404901201442100482) else (bif i.testBit 0 then 0x2200108020020402009008089000908121000888405101201442100482 else 0x220020402002010200c0040a0800908112000890404901201442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x220008800408040200a004091000890212000890804501801222100482 else 0x2200084004100402009010088800888812000890804501801412100482) else (bif i.testBit 0 then 0x2200088004080402009008089000890412000890804501801412100482 else 0x220020200408010200c0080a0400890412000890804501801412100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3000102004100082008808089000888221000c0a005021201442100482 else 0x280008800408008200880409100089022400090a005021201822100482) else (bif i.testBit 0 then 0x28000880040800820088040a0800890214000a10806021801222100482 else 0x3000101004100082009008089000908121000c0a005021201442100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x240010100410008200c0080a040090812400090a005021201442100482 else 0x240020100408008200a010090400910112000c10806021801222100482) else (bif i.testBit 0 then 0x3000042020080202008808089000c02221000884805102101822100482 else 0x24000480200802020088080a0400902414000884806084101242100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2800042020080102008810090400c02414000884806084101812100482 else 0x2200108020020402009008089000908121000884805102101442100482) else (bif i.testBit 0 then 0x2200084020020202009010088800c08114000884806084101812100482 else 0x220010202002010200a010090400c08114000884806084101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x2800201020080082009010088800902809000a10804502101822100482 else 0x240020102008008200c0080a040090240a000910804502101442100482) else (bif i.testBit 0 then 0x240020102008008200a01009040090280a000910804502101822100482 else 0x300008102008008200a004091000c0220a000910804502101822100482)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2800088004080402008804091000890220800904805102801122100482 else 0x30001020041001020088080a0400888810800a04805104801112100482) else (bif i.testBit 0 then 0x2800202004080102008810090400890410800c04806084801112100482 else 0x240020100408020200c0080a0400910120800904805102801122100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x300010100410010200a004091000908110800c06004884201142100482 else 0x24000480200802020088080a040090240c000908406084201142100482) else (bif i.testBit 0 then 0x2200108020020402009008089000908109000a08405104201142100482 else 0x2200204020020202009010088800908109000c08406084201142100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x220008800408040200a00409100089020a000910804502801122100482 else 0x220008400410020200c0040a080088820c00090a004484201142100482) else (bif i.testBit 0 then 0x280004800408010200880409100091041400088600488420180a100482 else 0x240004400410020200881008880090881400088600488420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x240004800408020200880808900091041400088600488420180a100482 else 0x240004400410040200881009040090881200088480510480120a100482) else (bif i.testBit 0 then 0x24000480040802020088080a040091041400088480608480120a100482 else 0x3000102020020082008808089000c08209000a0840510420180a100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x240020402002008200881009040090880a00090840510420180a100482 else 0x3000084020020082008804091000c0820a00090840510420180a100482) else (bif i.testBit 0 then 0x240020100408008200c0080a040091040a00091080450280140a100482 else 0x240010100410008200a01009040090880c00090a00448420180a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x400800202002014004010401409002042410044050404901201442100482 else 0x400400204002011004010401220804042810044050404901801412100482) else (bif i.testBit 0 then 0x400200202002014004040401409002048110101050404901201442100482 else 0x400200102002014004080401808802048110101050404901201442100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400200088001011004080401420404050120081048405101801412100482 else 0x400400044002010820040401211008042210044050804501801222100482) else (bif i.testBit 0 then 0x400800042002010820020401409008042410044050804501801412100482 else 0x400400201002010808040401420401048810101050804501801412100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x40100010100101080801040181040204282008804a005021201822100482 else 0x40100008100101082001040140900404222008804a005021201442100482) else (bif i.testBit 0 then 0x40080004800041080808040142040204812008804a005021201442100482 else 0x401000042000410820040401409002048110108052004821201442100482))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400800042000410810080401808802050110204052004821201822100482 else 0x400400048000410808040401420408048110108050806021801412100482) else (bif i.testBit 0 then 0x401000102001011004010401810402042820048046005042101822100482 else 0x400400108001011004010401211008042220048046005042101822100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x401000102001014004010401810402042410048044806084101242100482 else 0x400400204002014004010401211004042210044044805104101242100482) else (bif i.testBit 0 then 0x400400108001011004010401211008042410048046004884101812100482 else 0x400200102001011004080401810402050120201046005042101822100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x400200102002014004080401810402048110101044805104101242100482 else 0x400400108000411004080401220801048208108052004442101442100482) else (bif i.testBit 0 then 0x400400204000411004040401211001050208204052004442101822100482 else 0x40100008400041100404040181040104880808804a004484101812100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x400200084002014004080401808804042208084050804502101442100482 else 0x40020010800101100402040121100804240808804a004484101812100482) else (bif i.testBit 0 then 0x400800201002011010010401220802042808084050404902801122100482 else 0x401000101001014008010401810402042408088048406084201142100482)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x401000081001014010010401808804042208088048406084201142100482 else 0x401000044000411020040401211002050108084050404902801122100482) else (bif i.testBit 0 then 0x400800048000411010080401220802050108084050404902801122100482 else 0x401000044000414008040401810402048108088048406084201142100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x401000044000411020020401211004050108084048405104801112100482 else 0x400800048000411010020401220808048108088048406084801112100482) else (bif i.testBit 0 then 0x40080020100201080801040142040204882008104480510280140a100482 else 0x40100008100101082001040140900405022008104480510280140a100482))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x40080008100201082001040140900804822008104480510280140a100482 else 0x40040010100201082001040121100804821010104480510480120a100482) else (bif i.testBit 0 then 0x40040020100101081001040122080405021020104480608480120a100482 else 0x40080020200041100401040142040205040820405040604280140a100482)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x40040010800041100401040122080804820810805040604280140a100482 else 0x40040020400041100401040122080405020820405040604280140a100482) else (bif i.testBit 0 then 0x40080004800041080808040142040205040808405080450280140a100482 else 0x40100004400041080804040181040204880808804a00448420180a100482))))))))))
def kills (i : Nat) : Nat := (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 1 then 0x7c4622044400020004000800100000080000040000022200008880002220000 else (bif i.testBit 0 then 0x7a2512022400010002000400080000040000020000011200004480001120000 else 0x79148a011400008001000200040000020000010000008a000022800008a0000)) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x788c46008c00004000800100020000010000008000004600001180000460000 else 0x47c601140220000000400080100000088800044400020000008000002011000) else (bif i.testBit 0 then 0x27a500920120000000200040080000044800022400010000004000001009000 else 0x1794805100a0000000100020040000022800011400008000002000000805000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0xf8c40308060000000080010020000011800008c00004000001000000403000 else 0x447c21084210020004440888000000008000004000002000000800000210800) else (bif i.testBit 0 then 0x227c10882110010002240448000000004000002000001000000400000108800 else 0x117c08481090008001140228000000002000001000000800000200000084800)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8fc042808500040008c0118000000001000000800000400000100000042800 else 0x7ffc02180430000000040008000000000800000400000200000080000021800) else (bif i.testBit 0 then 0x4403e3140008802000000004111000080000040220020000008044002000000 else 0x2203d2920004801000000002089000040000020120010000004024001000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1103ca5100028008000000010450000200000100a0008000002014000800000 else 0x883c630800180040000000082300001000000806000400000100c000400000) else (bif i.testBit 0 then 0x40423f084008422204000804410000000000000200002000000842000200000 else 0x20213e882004411202000402408000000000000100001000000422000100000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1010be481002408a01000201404000000000000080000800000212000080000 else 0x8087e280801404600800100c0200000000000004000040000010a000040000) else (bif i.testBit 0 then 0x7807fe180400c00200000000401000000000000020000200000086000020000 else 0x44221f80208302000400084210000008000004210000000000040000010000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x22111f80104301000200042208000004000002110000000000020000008000 else 0x11089f80082300800100021204000002000001090000000000010000004000) else (bif i.testBit 0 then 0x8845f80041300400080010a02000001000000850000000000008000002000 else 0x787c3f80020b00000000000201000000800000430000000000004000001000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x7c3ff80010700200040008600000000000000010000000000002000000800 else 0x44020007c628800100020000100880080440040000020110008000002000000) else (bif i.testBit 0 then 0x22010007a524800080010000080480040240020000010090004000001000000 else 0x1100800794a2800040008000040280020140010000008050002000000800000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x88040078c618000200040000201800100c0008000004030001000000400000 else 0x404020047e18420114022800000800000400000000002108000800000200000) else (bif i.testBit 0 then 0x202010027d14410092012400000400000200000000001088000400000100000 else 0x101008017c9240805100a200000200000100000000000848000200000080000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8080400fc51404030806100000100000080000000000428000100000040000 else 0x78040207fc30c00010002000000080000040000000000218000080000020000) else (bif i.testBit 0 then 0x440010443f8280100421080000800008420004000000100000000000010000 else 0x220008223f4280080211040000400004220002000000080000000000008000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x110004113f2280040109020000200002120001000000040000000000004000 else 0x8800208bf12800200850100001000010a0000800000020000000000002000) else (bif i.testBit 0 then 0x784001787f0a80000001000000080000860000400000010000000000001000 else 0x7c00087ff0680010043008000000000020000000000008000000000000800)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x22104420fe42108020004010840000400000200000100000040000000000 else 0x11082210fe41088010002008440000200000100000080000020000000000) else (bif i.testBit 0 then 0x8841108fe40848008001004240000100000080000040000010000000000 else 0x4420884fe40428004000802140000080000040000020000008000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3c217842fe400080000000010c0000040000020000010000004000000000 else 0x3e087c1fe40218002000400040000000000000000008000002000000000) else (bif i.testBit 0 then 0x1f803fffc0008001000200040000020000010000000000000000000000 else 0x1f800003c0000000000200000000000000010000000000001000000400))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x3f03c0000001000000000000020000000000004000000000000400 else 0xffc0008000000000040000000000000000004000001000000000) else (bif i.testBit 0 then 0x40402000400003e314000800000000000010000008002000000800000200220 else 0x20201000200003d292000400000000000008000004001000000400000100120)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x10100800100003ca510002000000000000040000020008000002000000800a0 else 0x8080400080003c630800100000000000002000001000400000100000040060) else (bif i.testBit 0 then 0x221000008023f08000004010000000010000208800000000040000000200 else 0x110800004013e88000002008000000008000104800000000020000000100)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8840000200be48000001004000000004000082800000000010000000080 else 0x44200001007e28000000802000000002000041800000000008000000040) else (bif i.testBit 0 then 0x3e08000043fe18000000400000000000000000800000000002000000020 else 0x442080221f8020000000800000411000008000100000000000000200)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x221040111f8010000000400000209000004000080000000000000100 else 0x110820089f8008000000200000105000002000040000000000000080) else (bif i.testBit 0 then 0x88410045f8004000000100000083000001000020000000000000040 else 0x7c1043c3f8002000000000000001000000000008000000000000020))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0xfe43ff8000000000040000001000000800000000000000000000 else 0x404020004000020007c62800000020000000000000402000000800880200000) else (bif i.testBit 0 then 0x202010002000010007a52400000010000000000000201000000400480100000 else 0x10100800100000800794a200000008000000000000100800000200280080000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x808040008000040078c6100000004000000000000080400000100180040000 else 0x440010002000000047e1080000020008000004000440000000000800010000) else (bif i.testBit 0 then 0x220008001000000027d1040000010004000002000240000000000400008000 else 0x110004000800000017c9020000008002000001000140000000000200004000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8800200040000000fc50100000040010000008000c0000000000100002000 else 0x7c00080010000007fc3008000000000000000000040000000000080000800) else (bif i.testBit 0 then 0x4420800010443f000000822000400000000400100000000800000000 else 0x2210400008223f000000412000200000000200080000000400000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1108200004113f00000020a000100000000100040000000200000000 else 0x88410000208bf000000106000080000000080020000000100000000) else (bif i.testBit 0 then 0x7c1040001787f000000002000000000000000008000000080000000 else 0x3f02800007ff000000002000020000000040000000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x404020004000020004000f8c400001000000800000002002200800000200000 else 0x202010002000010002000f4a400000800000400000001001200400000100000) else (bif i.testBit 0 then 0x101008001000008001000f29400000400000200000000800a00200000080000 else 0x80804000800004000800f18c00000200000100000000400600100000040000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x440010002000000004008fc200001008000884000000002000000000010000 else 0x220008001000000002004fa200000804000482000000001000000000008000) else (bif i.testBit 0 then 0x110004000800000001002f9200000402000281000000000800000000004000 else 0x88002000400000000801f8a00000201000180800000000400000000002000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x7c00080010000000040ff8600000000000080000000000200000000000800 else 0x221000008002000000887e10001100000800200000002000040000000000) else (bif i.testBit 0 then 0x110800004001000000447e08000900000400100000001000020000000000 else 0x88400002000800000227e04000500000200080000000800010000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x44200001000400000117e02000300000100040000000400008000000000 else 0x3e080000400200000f0fe00000100000000000000000200002000000000) else (bif i.testBit 0 then 0x1f800003000000000ffe00000100000080010000000000000000000000 else 0x4402000400000000000000001f18a1080000040000020000008000002000011))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2201000200000000000000001e9490840000020000010000004000001000009 else 0x1100800100000000000000001e5288420000010000008000002000000800005) else (bif i.testBit 0 then 0x880400080000000000000001e3184210000008000004000001000000400003 else 0x22100000800200000000411f861100000000200000000000040000000010)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x11080000400100000000209f450900000000100000000000020000000008 else 0x8840000200080000000105f248500000000080000000000010000000004) else (bif i.testBit 0 then 0x4420000100040000000083f144300000000040000000000008000000002 else 0x3c21000008000000000001ff0c0100000000020000000000004000000001)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x44208000100020000110fe3000400000000000100000000000000010 else 0x22104000080010000088fd2800200000000000080000000000000008) else (bif i.testBit 0 then 0x11082000040008000044fca400100000000000040000000000000004 else 0x8841000020004000022fc6200080000000000020000000000000002)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x784208000000000001e1fc2000040000000000010000000000000001 else 0xfe4000800000001ffc2100000000000000000000000000000000) else (bif i.testBit 0 then 0x442000011083f000000000000400000000000800000010 else 0x221000008843e800000000000200000000000400000008))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x110800004423e400000000000100000000000200000004 else 0x88400002213e200000000000080000000000100000002) else (bif i.testBit 0 then 0x3f000000ffe000000000000000000000000000000000 else 0x884110821f00000800000000002000000000000010)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x442088411f00000400000000001000000000000008 else 0x221044209f00000200000000000800000000000004) else (bif i.testBit 0 then 0x110822105f00000100000000000400000000000002 else 0x7e1f041f00000000000000000000000000000000))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x4402000400000000000000001000000f8c50840000020000008000046000000 else 0x2201000200000000000000000800000f4a48420000010000004000025000000) else (bif i.testBit 0 then 0x1100800100000000000000000400000f2944210000008000002000014800000 else 0x880400080000000000000000200000f18c210800000400000100000c400000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x4400100020000000040008000000008fc30884000000000000000040010000 else 0x2200080010000000020004000000004fa28482000000000000000020008000) else (bif i.testBit 0 then 0x1100040008000000010002000000002f924281000000000000000010004000 else 0x880020004000000008001000000001f8a2180800000000000000008002000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x784001000200000000000000000000ff860080400000000000000004001000 else 0x442080001000200000008000887f1800000000100000000040000000) else (bif i.testBit 0 then 0x221040000800100000004000447e9400000000080000000020000000 else 0x110820000400080000002000227e5200000000040000000010000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x88410000200040000001000117e3100000000020000000008000000 else 0x784208000000000000000800f0fe1000000000010000000004000000) else (bif i.testBit 0 then 0x3f028000000100000000000ffe1080000000000000000000000000 else 0x2210000000000000008841f800008000000000000040000200)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x1108000000000000004421f400004000000000000020000100 else 0x884000000000000002211f200002000000000000010000080) else (bif i.testBit 0 then 0x442000000000000001109f100001000000000000008000040 else 0x1f80000000000000007ff000000000000000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x884000001088410f80000000002000000040000000 else 0x442000000844208f80000000001000000020000000) else (bif i.testBit 0 then 0x221000000422104f80000000000800000010000000 else 0x110800000211082f80000000000400000008000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0xf820000000f820f80000000000000000000000000 else 0x44020004000000000000000010000008000007c628420000118000002000000) else (bif i.testBit 0 then 0x22010002000000000000000008000004000007a524210000094000001000000 else 0x1100800100000000000000000400000200000794a2108000052000000800000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x88040008000000000000000020000010000078c61084000031000000400000 else 0x44001000200000000400080000000008000047e18440000100000000010000) else (bif i.testBit 0 then 0x22000800100000000200040000000004000027d14240000080000000008000 else 0x11000400080000000100020000000002000017c92140000040000000004000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x880020004000000008001000000000100000fc510c0000020000000002000 else 0x7840010002000000000000000000000080007fc30040000010000000001000) else (bif i.testBit 0 then 0x2210000080020000000040100000000000443f8c00000100040000000000 else 0x1108000040010000000020080000000000223f4a00000080020000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x884000020008000000010040000000000113f2900000040010000000000 else 0x44200001000400000000802000000000008bf1880000020008000000000) else (bif i.testBit 0 then 0x3c21000008000000000000010000000000787f0800000010004000000000 else 0x1f80000300000000000200000000000007ff0840000000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2210000000000000000001004420fc00000100000000000200 else 0x1108000000000000000000802210fa00000080000000000100) else (bif i.testBit 0 then 0x884000000000000000000401108f900000040000000000080 else 0x442000000000000000000200884f880000020000000000040)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x3e080000000000000000000003ff800000000000000000000 else 0x44200000000200000000442087c0000100000800000000) else (bif i.testBit 0 then 0x22100000000100000000221047c0000080000400000000 else 0x11080000000080000000110827c0000040000200000000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x8840000000040000000088417c0000020000100000000 else 0x7c1000000000000000007c107c0000000000000000000) else (bif i.testBit 0 then 0x44020004000000000000000010000008000004000003e312118000002000000 else 0x22010002000000000000000008000004000002000003d291094000001000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x11008001000000000000000004000002000001000003ca50852000000800000 else 0x8804000800000000000000002000001000000800003c630431000000400000) else (bif i.testBit 0 then 0x404020004000020004000800000000000000000000023f0a300800000200000 else 0x202010002000010002000400000000000000000000013e89280400000100000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x10100800100000800100020000000000000000000000be48a40200000080000 else 0x80804000800004000800100000000000000000000007e28620100000040000) else (bif i.testBit 0 then 0x78040200040000000000000000000000000000000003fe18210080000020000 else 0x442080001000200000008000004000000000221fe100000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x221040000800100000004000002000000000111fd080000000000000 else 0x110820000400080000002000001000000000089fc840000000000000) else (bif i.testBit 0 then 0x88410000200040000001000000800000000045fc420000000000000 else 0x7842080000000000000008000004000000003c3fc010000000000000)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x7c10400010002000000000000000000000003ffc200000000000000 else 0xc00000000000000000000000000000001fc000000000000000) else (bif i.testBit 0 then 0x884000001000000800000022103f00000000000000 else 0x442000000800000400000011083e80000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x221000000400000200000008843e40000000000000 else 0x110800000200000100000004423e20000000000000) else (bif i.testBit 0 then 0xf08400000000000000000003e0be00000000000000 else 0x442084221021f0000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x221042110811f0000000000000 else 0x110821088409f0000000000000) else (bif i.testBit 0 then 0x88410844205f0000000000000 else 0x7842003c2101f0000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x44020004000000000000000010000008000004000002000000f8c4846000000 else 0x22010002000000000000000008000004000002000001000000f4a4425000000) else (bif i.testBit 0 then 0x11008001000000000000000004000002000001000000800000f294214800000 else 0x8804000800000000000000002000001000000800000400000f18c10c400000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x404020004000020004000800000000000000000000002000008fc28c0200000 else 0x202010002000010002000400000000000000000000001000004fa24a0100000) else (bif i.testBit 0 then 0x101008001000008001000200000000000000000000000800002f92290080000 else 0x80804000800004000800100000000000000000000000400001f8a188040000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x78040200040000000000000000000000000000000000020000ff86084020000 else 0x22100000800200000000401000000000000020000000000887f840000000) else (bif i.testBit 0 then 0x11080000400100000000200800000000000010000000000447f420000000 else 0x8840000200080000000100400000000000008000000000227f210000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x4420000100040000000080200000000000004000000000117f108000000 else 0x3c210000080000000000000100000000000002000000000f0ff004000000) else (bif i.testBit 0 then 0x3e080000400200000000400000000000000000000000000fff080000000 else 0x14000000000000000000000000000000000000007f000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x4420000000020000000000000400000008840fc0000000 else 0x2210000000010000000000000200000004420fa0000000) else (bif i.testBit 0 then 0x1108000000008000000000000100000002210f90000000 else 0x884000000004000000000000080000001108f88000000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x7842000000000000000000000000000000f82f80000000 else 0x8841080000000000000884087c000000) else (bif i.testBit 0 then 0x4420840000000000000442047c000000 else 0x2210420000000000000221027c000000)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x1108210000000000000110817c000000 else 0xf084000000000000000f08407c000000) else (bif i.testBit 0 then 0x440200040000000000000000100000080000040000020000008000003e31211 else 0x220100020000000000000000080000040000020000010000004000003d29109))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x110080010000000000000000040000020000010000008000002000003ca5085 else 0x88040008000000000000000020000010000008000004000001000003c63043) else (bif i.testBit 0 then 0x4040200040000200040008000000000000000000000020000008000023f0a30 else 0x2020100020000100020004000000000000000000000010000004000013e8928)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x101008001000008001000200000000000000000000000800000200000be48a4 else 0x808040008000040008001000000000000000000000004000001000007e2862) else (bif i.testBit 0 then 0x780402000400000000000000000000000000000000000200000080003fe1821 else 0x4400100020000000040008000000000800000400000000000000000221fe10)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x2200080010000000020004000000000400000200000000000000000111fd08 else 0x1100040008000000010002000000000200000100000000000000000089fc84) else (bif i.testBit 0 then 0x880020004000000008001000000000100000080000000000000000045fc42 else 0x78400100020000000000000000000000800000400000000000000003c3fc01)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x7c000800100000000400080000000000000000000000000000000003ffc20 else 0x18000000000000000000000000000000000000000000001fc00) else (bif i.testBit 0 then 0x221000000000000000000100000080000000000000022103f0 else 0x110800000000000000000080000040000000000000011083e8))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then 0x88400000000000000000040000020000000000000008843e4 else 0x44200000000000000000020000010000000000000004423e2) else (bif i.testBit 0 then 0x3c2100000000000000000000000000000000000000003e0be0 else 0x11082100000000000000000000000000221021f)) else (bif i.testBit 1 then (bif i.testBit 0 then 0x8841080000000000000000000000000110811f else 0x4420840000000000000000000000000088409f) else (bif i.testBit 0 then 0x2210420000000000000000000000000044205f else 0x1e1080000000000000000000000000003c2101f))))))))
def data : MarkedChoiceTree.Data := ⟨251,115,568,positives,negatives,kills⟩
def posRule (i : Nat) : Rule := (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 1 then .anchor 3 25 else (bif i.testBit 0 then .anchor 2 20 else .anchor 1 7)) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .anchor 0 1 else .edge 14 18 0xfaf6edde00000000987f664d3319) else (bif i.testBit 0 then .edge 14 17 0xf9f5ecdd00000000977e654c3218 else .edge 14 16 0xf8f4ebdc00000000967d644b3117)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 14 15 0xf7f3eadb00000000957c634a3016 else .edge 13 18 0xfa00f2e9da00c5b6a7000000492f15) else (bif i.testBit 0 then .edge 13 17 0xf900f1e8d900c4b5a6000000482e14 else .edge 13 16 0xf800f0e7d800c3b4a5000000472d13))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 13 15 0xf700efe6d700c2b3a4000000462c12 else .edge 13 14 0xfaf9f8f70000eee5d600000000000000452b11) else (bif i.testBit 0 then .edge 12 18 0xf6f200e4d50000b2a3007b62000010 else .edge 12 17 0xf5f100e3d40000b1a2007a6100000f)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 12 16 0xf4f000e2d30000b0a100796000000e else .edge 12 15 0xf3ef00e1d20000afa000785f00000d) else (bif i.testBit 0 then .edge 12 14 0xf6f5f4f300ee00e0d10000000000775e00000c else .edge 12 13 0xf2f1f0efee0000dfd00000ae9f00000000000b))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 11 18 0xede9e400cf00c1009e94005d002a00 else .edge 11 17 0xece8e300ce00c0009d93005c002900) else (bif i.testBit 0 then .edge 11 16 0xebe7e200cd00bf009c92005b002800 else .edge 11 15 0xeae6e100cc00be009b91005a002700)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 11 14 0xedecebea00e5e000cb00000000900059002600 else .edge 11 13 0xe9e8e7e6e500df00ca00bd009a000000002500) else (bif i.testBit 0 then .edge 11 12 0xe4e3e2e1e0df0000c9c8000099000058000000 else .edge 10 18 0xdedad5cf0000bcad008f7600440000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 10 17 0xddd9d4ce0000bbac008e7500430000 else .edge 10 16 0xdcd8d3cd0000baab008d7400420000) else (bif i.testBit 0 then .edge 10 15 0xdbd7d2cc0000b9aa008c7300410000 else .edge 10 14 0xdedddcdb00d6d1cb00000000008b7200400000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 10 13 0xdad9d8d7d600d0ca0000b8a9000000003f0000 else .edge 10 12 0xd5d4d3d2d1d000c900c700a800007100000000) else (bif i.testBit 0 then .edge 10 11 0xcfcecdcccbcac90000c6b700008a0000000000 else .edge 9 12 0xc8c70000000000000000000a)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 9 11 0xc800c600000000000000002400 else .edge 9 10 0xc7c600000000000000003e0000) else (bif i.testBit 0 then .edge 8 18 0xc500c1bc00000000007057000009 else .edge 8 17 0xc400c0bb00000000006f56000008)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 8 16 0xc300bfba00000000006e55000007 else .edge 8 15 0xc200beb900000000006d54000006) else (bif i.testBit 0 then .edge 8 13 0xc5c4c3c2000000bdb800000000000000000005 else .edge 8 11 0xc1c0bfbe00bd0000b700000000000053000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 8 10 0xbcbbbab900b800b70000000000006c00000000 else .edge 7 18 0xb6b200ad00000000890052002300) else (bif i.testBit 0 then .edge 7 17 0xb5b100ac00000000880051002200 else .edge 7 16 0xb4b000ab00000000870050002100)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 7 15 0xb3af00aa0000000086004f002000 else .edge 7 13 0xb6b5b4b30000ae00a900000000000000001f00) else (bif i.testBit 0 then .edge 7 12 0xb2b1b0af00ae0000a80000000000004e000000 else .edge 7 10 0xadacabaa00a9a8000000000000850000000000)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 6 18 0xa7a39e0000000000846b003d0000 else .edge 6 17 0xa6a29d0000000000836a003c0000) else (bif i.testBit 0 then .edge 6 16 0xa5a19c00000000008269003b0000 else .edge 6 15 0xa4a09b00000000008168003a0000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 6 13 0xa7a6a5a400009f9a0000000000000000390000 else .edge 6 12 0xa3a2a1a0009f00990000000000006700000000) else (bif i.testBit 0 then .edge 6 11 0x9e9d9c9b009a99000000000000800000000000 else .edge 5 18 0x980000948f00008984000000000004))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 5 17 0x970000938e00008883000000000003 else .edge 5 16 0x960000928d00008782000000000002) else (bif i.testBit 0 then .edge 5 15 0x950000918c00008681000000000001 else .edge 5 14 0x98979695000000908b00000000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 5 11 0x94939291900000008a00000080000000000000 else .edge 5 10 0x8f8e8d8c8b00008a0000008500000000000000) else (bif i.testBit 0 then .edge 5 7 0x89888786000000008500000000000000000000 else .edge 5 6 0x84838281000000800000000000000000000000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 4 18 0x7f007b00760070006b000000001e00 else .edge 4 17 0x7e007a0075006f006a000000001d00) else (bif i.testBit 0 then .edge 4 16 0x7d00790074006e0069000000001c00 else .edge 4 15 0x7c00780073006d0068000000001b00)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 4 14 0x7f7e7d7c000077007200000000000000001a00 else .edge 4 12 0x7b7a7978770000007100000067000000000000) else (bif i.testBit 0 then .edge 4 10 0x767574737200710000006c0000000000000000 else .edge 4 8 0x706f6e6d000000006c00000000000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 4 6 0x6b6a6968000067000000000000000000000000 else .edge 3 18 0x6600625d0000575200000000380000) else (bif i.testBit 0 then .edge 3 17 0x6500615c0000565100000000370000 else .edge 3 16 0x6400605b0000555000000000360000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 3 15 0x63005f5a0000544f00000000350000 else .edge 3 14 0x6665646300005e590000000000000000340000) else (bif i.testBit 0 then .edge 3 12 0x6261605f5e0000580000004e00000000000000 else .edge 3 11 0x5d5c5b5a590058000000530000000000000000))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 3 8 0x57565554000000530000000000000000000000 else .edge 3 7 0x5251504f00004e000000000000000000000000) else (bif i.testBit 0 then .edge 2 18 0x4d490000440000003d000038000000 else .edge 2 17 0x4c480000430000003c000037000000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 2 16 0x4b470000420000003b000036000000 else .edge 2 15 0x4a460000410000003a000035000000) else (bif i.testBit 0 then .edge 2 14 0x4d4c4b4a004500004000000000000034000000 else .edge 2 13 0x49484746450000003f00000039000000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 2 10 0x44434241403f0000003e000000000000000000 else .edge 2 9 0x3e00000000000000000000) else (bif i.testBit 0 then .edge 2 6 0x3d3c3b3a003900000000000000000000000000 else .edge 2 3 0x38373635340000000000000000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 1 18 0x332f002a0000002300001e00000000 else .edge 1 17 0x322e00290000002200001d00000000) else (bif i.testBit 0 then .edge 1 16 0x312d00280000002100001c00000000 else .edge 1 15 0x302c00270000002000001b00000000)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 1 14 0x33323130002b00260000000000001a00000000 else .edge 1 13 0x2f2e2d2c2b0000250000001f00000000000000) else (bif i.testBit 0 then .edge 1 11 0x2a292827262500000024000000000000000000 else .edge 1 9 0x240000000000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 1 7 0x23222120001f00000000000000000000000000 else .edge 1 4 0x1e1d1c1b1a0000000000000000000000000000) else (bif i.testBit 0 then .edge 0 18 0x191510000000090000040000000000 else .edge 0 17 0x18140f000000080000030000000000))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .edge 0 16 0x17130e000000070000020000000000 else .edge 0 15 0x16120d000000060000010000000000) else (bif i.testBit 0 then .edge 0 14 0x1918171600110c000000000000000000000000 else .edge 0 13 0x1514131211000b000000050000000000000000)) else (bif i.testBit 1 then (bif i.testBit 0 then .edge 0 12 0x100f0e0d0c0b0000000a000000000000000000 else .edge 0 9 0xa000000000000000000000000) else (bif i.testBit 0 then .edge 0 8 0x9080706000500000000000000000000000000 else .edge 0 5 0x4030201000000000000000000000000000000)))))))
def negRule (i : Nat) : Rule := (bif i.testBit 9 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 47 43 0xe5ced5e2a7a0aaaeb8c15a5e5056727a696d978d808919140a0701302d24221e4b463e3c38 else .pattern 37 20 0xe5cde3d5aaaea7a0c1b872796a6d5a5e5056968e898019140a07014c463e3b38302d24221e) else (bif i.testBit 0 then .pattern 44 49 0xe5ced5e25a5e727a978da5a06b80aaae5089b8c1566d14190a01072f30241c22464b3e383c else .pattern 45 0 0xe5e2d4cfc0b8aeaaa5a0978d89807b726d6a5e5a57504b463e3d37302f24221c19140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 28 20 0xe5cde1d5aaaea7a2c1b87279686f5c5e5054968e898019140a07014c463e3b38302d24221e else .pattern 42 11 0xe5e1cfd47972978d5b5eaeaa8951c0b87054a5a36880464b3e383c14190a01072f30241d21) else (bif i.testBit 0 then .pattern 40 11 0xe5e1cdd57972968e5d5eaeaa8951c0b87054a5a26880464c3e363d14190a01072f30241d21 else .pattern 45 51 0xe5ced3e15b5e727b978fa5a26880aaae5287b8c1546f14190a01072f30241c22464b3e373d))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 43 0xe5ccd3e3a7a0acaeb8c15b5e4f56727b696d978f808719140a0701302d24231d4b463e3c38 else .pattern 38 20 0xe5cce3d5abaea7a0c1b872796a6d5b5e4f56968e898019140a07014c463e3b38302d24221e) else (bif i.testBit 0 then .pattern 43 11 0xe5e3ccd57972978d5b5eaeac894fc1b86d56a5a06b80464b3e383c14190a01072f30241d21 else .pattern 39 3 0xd2e5e4ce968f5e5b7972b8be5670a7a28068aeab884f2d30241d23464c3e383b14190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 41 11 0xe5e3cfd27972978d5b5eaeac894fbeb87056a5a36880464b3e383c14190a01072f30241d21 else .pattern 40 15 0xe5cfe2d2abaea5a2beb8727b686f5c5e4f57968e898019140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 49 24 0xe5cfe2d472785c5e978daaae5089a4a36980beb86f5714190a0107494b3e353c2d30241e22 else .pattern 38 11 0xe5e4ced37872968f5b5eaeaa8852beb87056a4a26980474c3e353d14190a01072f30241d21))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 29 0xd5e5cde3a4a1b8beaaae5e5d5650968e808972786a70302f24221c19140a07014c473e3d35 else .pattern 48 24 0xe5cee1d3727a5b5e978faaae5287a4a36980c1b86d5614190a0107494b3e353c2d30241e22) else (bif i.testBit 0 then .pattern 37 11 0xe5e1ced37b72968f5b5eaeaa8852c1b86d56a4a26980474c3e353d14190a01072f30241d21 else .pattern 28 11 0xe5e1cfd37b72968e5b5eaeaa8951c0b86d57a4a26980474c3e353d14190a01072f30241d21)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 29 19 0xe5cee2d5aaaea7a0c1b8727a696d5a5e5056978d898019140a07014a473e3c38312c24221e else .pattern 36 27 0xe5cde4d472795a5e978faaae5187a5a06b80c0b86d5714190a0107494a3e363c2c31241d23) else (bif i.testBit 0 then .pattern 33 25 0xe5cde1d472795c5e978faaae5287a5a36880c1b86f5414190a0107494a3e363c2c31241e22 else .pattern 34 2 0xd4e5e1cdb8c0a5a3aeaa978f80875e5d545179727068312c24231d4a493e3c3619140a0701))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 32 1 0xe5e1d4cd968f79725e5cc1b86f54aeaa8852a5a38068494a3e363c2c32241e2114190a0107 else .pattern 30 16 0xe5cde1d4aaaea7a1c1b8727b686f5c5e5054968f888019140a07014a473e3c38322c24231c) else (bif i.testBit 0 then .pattern 31 18 0xe5cce3d3acaea7a0c1b8727b696d5b5e4f56978f878019140a07014a473e3c38312c24231d else .pattern 35 2 0xd2e5e3cdb8bea5a3aeac978f80875e5d564f79727068312c24231d4a493e3c3619140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 30 13 0xe5e4ced27a72968f5b5eaeab884fbeb87056a7a16880474a3e383c14190a01072c32241c23 else .pattern 32 39 0xe5ced2e2a5a3abaeb8be5d5e4f56727a6870968f808819140a0701322c24231c4a493e3c36) else (bif i.testBit 0 then .pattern 42 17 0xe5cfe2d2acaea4a2c0b8727b696d5a5e5057978d898019140a07014a473e3d37312f24201d else .pattern 34 36 0xd2e5cee25e5a968f727aa4a38069b8c1566dabae52882d32241e2014190a0107494a3e363c))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 36 8 0xe5e2cfd2aeabc0b8a4a37a726d69968e89805a5e51574a493e3c3619140a0701322d24201e else .pattern 43 17 0xe5cce4d3acaea4a2c0b8727869705b5e5254978f878019140a07014a473e3d37312f24201d) else (bif i.testBit 0 then .pattern 41 17 0xe5cce2d5acaea4a2c0b8727869705d5e5054978d898019140a07014a473e3d37312f24201d else .pattern 35 36 0xd4e5cce25e5c968f7278a4a38069b8c1546fabae52882d32241e2014190a0107494a3e363c)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 31 9 0xe5e3ccd57872968e5b5eaeab8951c1b86f54a4a16b80474a3e383c14190a01072f32241c20 else .pattern 46 1 0xe5e4d4cc968f78725e5bc0b87054aeab8852a4a1806a474a3e373d2f32241c2014190a0107) else (bif i.testBit 0 then .pattern 44 0 0xe5e1d3cec1b8aeaaa4a2978f87807b726f695e5b54524a473e3d37312f24221b19140a0701 else .pattern 48 5 0xe5e1cdd4aeaac0b8a4a37972706a968f88805d5e50544a493e3b3719140a0701322d24231b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 29 10 0xe5e1cfd37a72968e5b5eaeaa8951c0b87054a4a36980474a3e383c14190a01072f32241b21 else .pattern 47 1 0xe5e1d3ce968f7b725e5bc1b86f54aeaa8852a4a28069474a3e373d2f32241b2114190a0107) else (bif i.testBit 0 then .pattern 49 5 0xe5e4ced2aeabbeb8a4a279726f6b968f88805b5e4f574a493e3b3719140a0701322d24231b else .pattern 33 5 0xe5e2ced2aeabbeb8a4a37a727069968f88805d5e4f564a493e3c3619140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 10 11 0xf8e4cdd47972908f5a5eafa98852bdb970569d9f6882464c3e363d14190a01072f30241d21 else .pattern 13 3 0xf8d5e2ce8d905e5a7a72b9bd56709f9e8368afa989502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 1 15 0xf8cee4d3a9af9c9fbdb9727a68705a5e5256908f878319140a07014c463e3d36302f24221c else .pattern 19 11 0xf8e3ccd57972908d5b5eafa98951bdbb70549e9f6883464c3e383b14190a01072f30241d21))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 11 0xf8e3ccd57972908d5d5eafa98951bdbb70549c9f6883464c3e363d14190a01072f30241d21 else .pattern 12 3 0xf8d5e2cc8d905e5c7a72bbbd54709f9e8368afa989502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 10 3 0xf8d4e2cc8d905e5c7b72bcbd546f9f9e8368afa989502f30241c22464c3e383b14190a0107 else .pattern 0 15 0xf8cce4d3a9af9c9fbdbb727a68705c5e5254908f878319140a07014c463e3d36302f24221c)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 15 11 0xf8e2ced57872908d5d5eb1a9894fbdb970569b9f6983464c3e363d14190a01072f30241d21 else .pattern 17 3 0xf8d3e3cf8e905e5b7872b9bd56709f9b846ab2a9874f2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 4 15 0xf8cde3d5a9b09b9fbdb972786a705d5e4f56908e898219140a07014c463e3d36302f24221c else .pattern 19 3 0xf8d2e4ce8d905e5b7972bcbd566d9f9b836bb1a9894f2f30241d21464c3e383b14190a0107)))))) else (bif i.testBit 8 then (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 17 11 0xf8e2cfd27b72908d5c5eb1a9894fbdbb6d579b9f6983464c3e363d14190a01072f30241d21 else .pattern 16 11 0xf8e2ced27b72908d5d5eb1a9894fbdbc6d569b9f6983464c3e363d14190a01072f30241d21) else (bif i.testBit 0 then .pattern 26 3 0xf8d2e4ce8d905e5b7a72bcbd566d9f9b836bb0a9894f2f30241c22464c3e383b14190a0107 else .pattern 9 15 0xf8cde3d2a9b09b9fbdbc727b6a6d5d5e4f56908e898219140a07014c463e3d36302f24221c)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 19 47 0xf8cfd4e15b5e72798d909d9f6884a9b24f88b9bd567014190a01072f30241d21464c3e383b else .pattern 24 11 0xf8e1ced57972908d5b5eb1a9894fbdb970569e9f6883464c3e383b14190a01072f30241d21) else (bif i.testBit 0 then .pattern 14 11 0xf8e1ced57972908d5d5eb1a9894fbdb970569c9f6883464c3e363d14190a01072f30241d21 else .pattern 13 11 0xf8e1cdd57972908e5d5eb1a9894fbdb970569d9f6882464c3e363d14190a01072f30241d21))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 12 11 0xf8e1cdd47972908f5d5eb2a9884fbdb970569d9f6882464c3e363d14190a01072f30241d21 else .pattern 14 3 0xf8d5e1ce8d905e5b7a72b9bd56709f9e8368b0a9894f2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 16 3 0xf8d3e1cf8e905e5b7a72b9bd56709f9d8468b2a9874f2f30241c22464c3e383b14190a0107 else .pattern 15 3 0xf8d3e1ce8f905e5b7a72b9bd56709f9e8368b2a9874f2f30241c22464c3e383b14190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 15 0xf8cfe1d4a9b09c9fbdb9727b686f5c5e4f57908d898319140a07014c463e3d36302f24221c else .pattern 3 15 0xf8cee1d5a9b09c9fbdb9727a68705d5e4f56908d898319140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 2 15 0xf8cee1d3a9b29c9fbdb9727a68705d5e4f56908f878319140a07014c463e3d36302f24221c else .pattern 5 15 0xf8cde1d5a9b09d9fbdb9727a68705d5e4f56908e898219140a07014c463e3d36302f24221c)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 0 1 0xf8e3d5cd908e79725e5abdb96f57afa989519f9e8268494a3e363c2c32241e2114190a0107 else .pattern 2 35 0xf8d4cfe25e5a8d90727b9f9d8468b9bd576fa9af50882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 12 39 0xf8cfd3e39c9fa9afb9bd5a5e5157727b686f8e90848719140a0701322c24231c4a493e3c36 else .pattern 21 1 0xf8e4d4cc908d79725e5bbdbc6f54afa988529f9d8468494a3e373b2c32241e2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 1 0xf8e4d4cc908d79725e5cbdbc6f54afa988529f9c8468494a3e363c2c32241e2114190a0107 else .pattern 0 35 0xf8d5cce25e5d8d90727a9f9d8468bbbd5470a9af50882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 1 35 0xf8d4cce25e5d8d90727b9f9d8468bcbd546fa9af50882c32241c2314190a0107494a3e373b else .pattern 10 39 0xf8ccd3e39c9fa9afbcbd5d5e5154727b686f8e90848719140a0701322c24231c4a493e3c36))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 5 1 0xf8e2d4cf908d78725e5cbdb96f57b2a9884f9f9b8469494a3e363c2c32241e2114190a0107 else .pattern 9 35 0xf8d3cee45e5b8f9072789f9b836bb9bd576fa9b14f872c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 16 39 0xf8cdd4e49b9fa9b0b9bd5c5e4f5772786b6f8f90828819140a0701322c24231c4a493e3c36 else .pattern 21 35 0xf8d2cfe35e5b8d9072799f9b846abbbd576da9b24f882c32241e2114190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 4 1 0xf8e2d2cf908d7a725e5cbdbb6d57b2a9884f9f9b8469494a3e363c2c32241e2114190a0107 else .pattern 9 1 0xf8e2d2ce908d7a725e5dbdbc6d56b2a9884f9f9b8469494a3e363c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 7 35 0xf8d2cfe35e5b8d90727b9f9b846abbbd576da9b04f882c32241c2314190a0107494a3e373b else .pattern 17 39 0xf8cdd2e49b9fa9b0bbbd5c5e4f57727a6b6d8f90828819140a0701322c24231c4a493e3c36))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 22 1 0xf8e1d4cf908d79725e5bbdb96f57b2a9884f9f9d8468494a3e373b2c32241e2114190a0107 else .pattern 21 23 0xf8cee1d572795b5e908da9b14f899e9f6883bdb96f5714190a0107494a3e373b2c32241e21) else (bif i.testBit 0 then .pattern 3 1 0xf8e1d4cf908d79725e5cbdb96f57b2a9884f9f9c8468494a3e363c2c32241e2114190a0107 else .pattern 1 1 0xf8e1d5cd908e79725e5cbdb96f57b1a9894f9f9e8268494a3e363c2c32241e2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 2 1 0xf8e1d4cd908f79725e5cbdb96f57b2a9884f9f9e8268494a3e363c2c32241e2114190a0107 else .pattern 3 35 0xf8d4cfe15e5b8d90727b9f9d8468b9bd576fa9b04f882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 5 35 0xf8d3cfe15e5b8e90727b9f9d8468b9bd576fa9b14f872c32241c2314190a0107494a3e373b else .pattern 4 35 0xf8d3cee15e5b8f90727b9f9e8368b9bd576fa9b14f872c32241c2314190a0107494a3e373b))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 14 39 0xf8cfd4e19c9fa9b0b9bd5c5e4f57727b686f8d90848819140a0701322c24231c4a493e3c36 else .pattern 26 39 0xf8ced5e19c9fa9b0b9bd5d5e4f56727a68708d90848819140a0701322c24231c4a493e3c36) else (bif i.testBit 0 then .pattern 13 39 0xf8cfd3e19c9fa9b1b9bd5c5e4f57727b686f8e90848719140a0701322c24231c4a493e3c36 else .pattern 15 39 0xf8cdd4e19e9fa9b0b9bd5c5e4f57727b686f8f90828819140a0701322c24231c4a493e3c36)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 46 0xf7cfd4e25a5e72788d909d9f6984a9b25088b9bd567014190a01072f31241d20474c3e383a else .pattern 14 46 0xf7ced5e25a5e72788d909e9f6983a9b15089b9bd567014190a01072f31241d20474c3e383a) else (bif i.testBit 0 then .pattern 3 22 0xf7cfe2d472785a5e908da9b250889d9f6984bdb96f5714190a0107494b3e373a2d32241e20 else .pattern 7 22 0xf7cee2d572785a5e908da9b150899e9f6983bdb96f5714190a0107494b3e373a2d32241e20)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 12 46 0xf7ced2e45a5e72798d909c9f6b83a9b15089bcbd566d14190a01072f31241d20474c3e383a else .pattern 10 46 0xf7cdd2e45a5e72798e909d9f6b82a9b15089bcbd566d14190a01072f31241d20474c3e383a) else (bif i.testBit 0 then .pattern 13 46 0xf7ced2e25a5e727b8d909e9f6983a9b15089bcbd566d14190a01072f31241d20474c3e383a else .pattern 1 22 0xf7cfe3d272795a5e908da9b250889c9f6a84bdbb6d5714190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 0 22 0xf7cde3d272795a5e908fa9b250889e9f6a82bdbb6d5714190a0107494b3e373a2d32241e20 else .pattern 2 22 0xf7cfe2d2727a5a5e908da9b250889d9f6984bdbb6d5714190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 16 46 0xf7ccd5e35b5e72788d909e9f6983a9b05189bbbd547014190a01072f31241d20474c3e383a else .pattern 17 46 0xf7ccd3e35b5e72788f909e9f6983a9b25187bbbd547014190a01072f31241d20474c3e383a))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 15 46 0xf7ccd5e25c5e72788d909e9f6983a9b15089bbbd547014190a01072f31241d20474c3e383a else .pattern 4 22 0xf7cce4d472785b5e908da9b052889d9f6984bdbc6f5414190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 9 22 0xf7cce4d372785b5e908ea9b152879d9f6984bdbc6f5414190a0107494b3e373a2d32241e20 else .pattern 5 22 0xf7cce2d472785d5e908da9b250889d9f6984bdbc6f5414190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 29 0xf7d3cee49f9bb9bda9b15e5b56528f90838772786970312f24201d19140a07014c473e3d35 else .pattern 3 29 0xf7d5cee29f9bb9bda9b15e5d56508d90838972786970312f24201d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 26 2 0xf7d3e3cfb9bd9f9bb2a98e9084875e5b575178726f69322d24201e4b493e3c3519140a0701 else .pattern 14 2 0xf7d4e2cfb9bd9f9bb2a98d9084885e5c575078726f69322d24201e4b493e3c3519140a0701)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 9 29 0xf7d2cfe39f9bbbbda9b05e5b57518d908389727b696d312f24201d19140a07014c473e3d35 else .pattern 4 29 0xf7d2cfe29f9bbbbda9b15e5c57508d908389727b696d312f24201d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 5 29 0xf7d2cee29f9bbcbda9b15e5d56508d908389727b696d312f24201d19140a07014c473e3d35 else .pattern 17 2 0xf7d2e4cebcbd9f9bb0a98d9084885e5b56527a726d69322d24201e4b493e3c3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 15 2 0xf7d2e2cfbbbd9f9bb2a98d9084885e5c57507a726d69322d24201e4b493e3c3519140a0701 else .pattern 16 2 0xf7d2e2cebcbd9f9bb2a98d9084885e5d56507a726d69322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 2 29 0xf7d5cee19f9cb9bda9b15e5d56508d90838972796870312f24201d19140a07014c473e3d35 else .pattern 1 29 0xf7d5cde19f9db9bda9b15e5d56508e90828972796870312f24201d19140a07014c473e3d35))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 0 29 0xf7d4cde19f9db9bda9b25e5d56508f90828872796870312f24201d19140a07014c473e3d35 else .pattern 13 2 0xf7d4e1cfb9bd9f9cb2a98d9084885e5c575079726f68322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 10 2 0xf7d5e1cdb9bd9f9eb1a98e9082895e5c575079726f68322d24201e4b493e3c3519140a0701 else .pattern 12 2 0xf7d4e1cdb9bd9f9eb2a98f9082885e5c575079726f68322d24201e4b493e3c3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 0 0xf7e3d5cdbdb9afa99f9e908e89827972706a5e5a56504c473e3a38312f24221b19140a0701 else .pattern 3 0 0xf7e2d5cebdb9afa99f9e908d89837a7270695e5a56504c473e3a38312f24221b19140a0701) else (bif i.testBit 0 then .pattern 26 5 0xf7e4cdd4afa9bdb99d9f79726f6b908f88825a5e50574b493e3a3719140a0701322d24231b else .pattern 14 5 0xf7e2cfd4afa9bdb99d9f7b726f69908d88845a5e50574b493e3a3719140a0701322d24231b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 0 0 0xf7e4d4ccbdbcafa99f9c908d898379726f6b5e5c54504c473e3a38312f24221b19140a0701 else .pattern 2 0 0xf7e2d5ccbdbbafa99f9e908d89837a7270695e5c54504c473e3a38312f24221b19140a0701) else (bif i.testBit 0 then .pattern 1 0 0xf7e2d4ccbdbcafa99f9e908d89837b726f695e5c54504c473e3a38312f24221b19140a0701 else .pattern 10 5 0xf7e3ccd5afa9bdbb9c9f7972706a908d88845d5e50544b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 12 5 0xf7e2ccd5afa9bdbb9d9f7a727069908d88845d5e50544b493e3a3719140a0701322d24231b else .pattern 13 5 0xf7e2ccd4afa9bdbc9d9f7b726f69908d88845d5e50544b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 5 0 0xf7e1d5cebdb9b0a99f9e908d89837a7270695e5b564f4c473e3a38312f24221b19140a0701 else .pattern 9 0 0xf7e1d3cfbdb9b2a99f9d908e87847a7270695e5b564f4c473e3a38312f24221b19140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 4 0 0xf7e1d3cebdb9b2a99f9e908f87837a7270695e5b564f4c473e3a38312f24221b19140a0701 else .pattern 15 5 0xf7e1cfd4b0a9bdb99d9f7b726f69908d88845b5e4f574b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 16 5 0xf7e1cfd3b1a9bdb99d9f7b726f69908e87845b5e4f574b493e3a3719140a0701322d24231b else .pattern 17 5 0xf7e1ced3b1a9bdb99e9f7b726f69908f87835b5e4f574b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 21 29 0xf7d3cee49f9bb9bda9af5e5b56528f908387727a6970312f24221b19140a07014c473e3d35 else .pattern 21 0 0xf7e3d5cdbdb9afa99f9b908e89827972706a5e5d56504c473e3d35312f24221b19140a0701) else (bif i.testBit 0 then .pattern 21 14 0xf7cfe2d4a9af9b9fbdb9727b696f5c5e5057908d898319140a07014c473e3d35312f24221b else .pattern 22 0 0xf7e2d5cebdb9afa99f9b908d89837a7270695e5d56504c473e3d35312f24221b19140a0701))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 19 2 0xf7d3e3cfb9bd9f9bafa98e9084875e5b57517b726f69322d24231b4b493e3c3519140a0701 else .pattern 19 5 0xf7e4cdd4afa9bdb99b9f79726f6b908f88825c5e50574b493e3c3519140a0701322d24231b) else (bif i.testBit 0 then .pattern 24 5 0xf7e2cfd4afa9bdb99b9f7b726f69908d88845c5e50574b493e3c3519140a0701322d24231b else .pattern 19 38 0xf7ced5e29b9fa9afb9bd5d5e5056727a69708d90848819140a0701322d24231b4b493e3c35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 6 11 0xf8e2cfd47b72908d5a5eaeaa8951c0b86d579aa06983464c3e363d14190a01072f30241d21 else .pattern 8 3 0xf8d5e2ce8d905e5a7a72b8c1566da09a836baeaa89502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 20 11 0xf8e1cfd47972908d5b5eaeaa8951c0b870549aa36883464c3e383b14190a01072f30241d21 else .pattern 8 11 0xf8e1cdd57972908e5d5eaeaa8951c0b870549aa26882464c3e363d14190a01072f30241d21))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 6 15 0xf8cde1d4aaae9aa1c1b8727b686f5c5e5254908f878319140a07014c463e3d36302f24221c else .pattern 20 3 0xf8d5e3cc8d905e5b7972b8c1566da09a836baeac894f2f30241d21464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 6 3 0xf8d3e3cc8e905e5b7b72b8c1566da09a846aaead874f2f30241c22464c3e383b14190a0107 else .pattern 20 47 0xf8ced2e45b5e72798d909aa26884adae4f88b8be567014190a01072f30241d21464c3e383b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 23 11 0xf8e3cfd27972908d5b5eaeac894fbeb870569aa36883464c3e383b14190a01072f30241d21 else .pattern 8 15 0xf8cfe2d2abae9aa2beb8727b686f5c5e4f57908e898219140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 11 1 0xf8e2d5ce908d7a725e5ac1b86d56aeaa8852a09a8469494a3e363c2c32241e2114190a0107 else .pattern 27 35 0xf8d4cfe25e5a8d90727ba09a846ab8c0576daaae50882c32241c2314190a0107494a3e373b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 18 1 0xf8e1d5ce908d79725e5bc1b86f54aeaa8852a29a8468494a3e373b2c32241e2114190a0107 else .pattern 27 1 0xf8e1d4cd908f79725e5cc1b86f54aeaa8852a39a8268494a3e363c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 11 39 0xf8cdd5e19aa1aaaeb8c05d5e5154727a68708e90848719140a0701322c24231c4a493e3c36 else .pattern 18 35 0xf8d4cce45e5b8d907279a09a846ab8c0576dadae4f882c32241e2114190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 11 35 0xf8d3cce45e5b8f90727aa09a836bb8c0576dacae4f872c32241c2314190a0107494a3e373b else .pattern 25 1 0xf8e4d2ce908d79725e5bbeb86f57aead884fa29a8468494a3e373b2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 18 23 0xf8cfe3d272795b5e908dacae4f899aa36883beb86f5714190a0107494a3e373b2c32241e21 else .pattern 27 39 0xf8ced2e29aa3abaeb8be5d5e4f56727a68708f90828819140a0701322c24231c4a493e3c36))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 8 46 0xf7ced2e25a5e727b8d909aa26984adae5088b8c1566d14190a01072f31241d20474c3e383a else .pattern 27 22 0xf7cfe2d2727a5a5e908dacae50899aa36983c0b86d5714190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 6 46 0xf7ccd3e45b5e72788e909aa26984adae5187b8c0547014190a01072f31241d20474c3e383a else .pattern 11 22 0xf7cce3d372785b5e908facae52879aa36983c1b86f5414190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 8 29 0xf7d3cce3a09ab8c1acae5e5b56528f908387727b696d312f24201d19140a07014c473e3d35 else .pattern 27 2 0xf7d3e4ccb8c0a09aaead8e9084875e5b57517a726d69322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 6 29 0xf7d2cee4a29ab8beabae5e5b56528f90828872796870312f24201d19140a07014c473e3d35 else .pattern 11 2 0xf7d2e3cfb8bea39aaeab8e9082895e5b575179726f68322d24201e4b493e3c3519140a0701))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 6 0 0xf7e1d5cdc1b8aeaaa29a908e898279726f6b5e5c54504c473e3a38312f24221b19140a0701 else .pattern 11 5 0xf7e1cdd4aeaac0b89aa37972706a908f88825d5e50544b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 8 0 0xf7e3d2cfbeb8aeaba39a908e89827972706a5e5b564f4c473e3a38312f24221b19140a0701 else .pattern 27 5 0xf7e4ced2aeabbeb89aa279726f6b908f88825b5e4f574b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 20 29 0xf7d3cee4a09ab8beaaae5e5b56528f908387727a6970312f24221b19140a07014c473e3d35 else .pattern 20 0 0xf7e3d5cdbeb8aeaaa09a908e89827972706a5e5d56504c473e3d35312f24221b19140a0701) else (bif i.testBit 0 then .pattern 20 14 0xf7cfe2d4aaae9aa0beb8727b696f5c5e5057908d898319140a07014c473e3d35312f24221b else .pattern 23 0 0xf7e2d5cebeb8aeaaa09a908d89837a7270695e5d56504c473e3d35312f24221b19140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 18 2 0xf7d3e3cfb8bea09aaeaa8e9084875e5b57517b726f69322d24231b4b493e3c3519140a0701 else .pattern 18 5 0xf7e4cdd4aeaabeb89aa079726f6b908f88825c5e50574b493e3c3519140a0701322d24231b) else (bif i.testBit 0 then .pattern 25 5 0xf7e2cfd4aeaabeb89aa07b726f69908d88845c5e50574b493e3c3519140a0701322d24231b else .pattern 18 38 0xf7ced5e29aa0aaaeb8be5d5e5056727a69708d90848819140a0701322d24231b4b493e3c35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 31 51 0xd6cdd5e15d5e7e798e909aa26882aaae5089c5c0546c14190a01072d30241e22464b3e373d else .pattern 44 3 0xd6d3e1cf8e905e5b7d7bc5c0546ca29a8468aeaa87512d30241d23464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 43 50 0xd6cdd4e15d5e7d7b8f909aa16883aaae5187c5c0546c14190a01072d30241d23464c3e363d else .pattern 29 49 0xd6cfd2e35b5e7e798e909aa36882abae4f89c5be566c14190a01072d30241e22464b3e383c)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 41 50 0xd6cdd2e35d5e7d7b8f909aa16883acae4f87c5be566c14190a01072d30241d23464c3e363d else .pattern 42 50 0xd6ced2e25d5e7d7b8f909aa26882abae4f88c5be566c14190a01072d30241d23464c3e363d) else (bif i.testBit 0 then .pattern 30 31 0xd6d4cfe2a39ac2c0aaae5e5a57508d9083897e78696c302d24221e19140a07014b493e3a37 else .pattern 31 30 0xd6d5cde3a19ac2c1aaae5e5a56528e9084877d786a6c302d24221e19140a07014c493e3a36)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 2 0xd6d4e4cdc2c0a19aaeaa8f9083875e5a57517d786c6b302d24231d4c493e3a3619140a0701 else .pattern 30 45 0xd6ccd3e45b5e7e788e909aa26984adae4f87c2c0576c14190a01072d30241e22494b3e373a) else (bif i.testBit 0 then .pattern 39 11 0xe3d6ccd57d78908d5b5eaeac894fc2c16c569aa16b83474c3e383a14190a01072f30241d21 else .pattern 29 28 0xd6d3cee1a39ac2c1aaae5e5b56528f9083877d7a686c302d24221e19140a07014c493e3b35))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 47 2 0xd6d3e1cfc2c0a29aaeaa8e9084875e5b57517d7b6c68302d24231d4c493e3b3519140a0701 else .pattern 38 29 0xd6d4cfe1a19ac2c0aaae5e5b57518d9083897d7b686c302f24211d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 28 29 0xd6d3cee1a29ac2c1aaae5e5b56528f9082887d7b686c302f24211d19140a07014c473e3d35 else .pattern 37 29 0xd6d3cfe1a29ac2c0aaae5e5b57518e9082897d7b686c302f24211d19140a07014c473e3d35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 25 0xd6cde1d57e795d5e908eaaae50899aa26882c5c06c5414190a0107474a3e373d2c31241e22 else .pattern 48 44 0xd6cfd3e19aa3aaaec5c05b5e51547d7a686c8e90828919140a0701322c24211e4a473e3c38) else (bif i.testBit 0 then .pattern 47 25 0xd6cfe3d27e795b5e908eabae4f899aa36882c5be6c5614190a0107474a3e383c2c31241e22 else .pattern 49 44 0xd6ced2e49aa1adaec5be5b5e4f567d7a686c8d90848819140a0701322c24211e4a473e3c38))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 45 18 0xd6cfe1d3aaae9aa2c5c07c7b696c5b5e5154908e878419140a07014c473e3a38312c24231d else .pattern 44 19 0xd6cfe3d2abae9aa3c5be7c796a6c5b5e4f56908e898219140a07014c473e3a38312c24221e) else (bif i.testBit 0 then .pattern 45 3 0xd6d2e4ce8f905e5b7c79c5be566ca29a826baeab884f2c31241d23474c3e383a14190a0107 else .pattern 42 29 0xd6d3cee4a09ac5beaaae5e5b56528f9083877c7a696c312c24221e19140a07014c473e3d35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 43 29 0xd6d5cde3a09ac5beaaae5e5d56508e9082897c796a6c312c24221e19140a07014c473e3d35 else .pattern 41 29 0xd6d5cee2a09ac5beaaae5e5d56508d9083897c7a696c312c24221e19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 33 35 0xd6d2cfe25e5a8d907d7aa39a8368c2c0576cacae50892d32241e2014190a0107494a3e373b else .pattern 35 8 0xe4d6cdd2aeadc2c09aa17d7a6c68908e87845a5e51574a493e3c3619140a0701322d24201e))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 36 36 0xd6d2cee25e5a8f907d7aa39a8268c2c1566cabae52882d32241e2014190a0107494a3e363c else .pattern 34 8 0xe2d6cfd2aeabc2c09aa37d7a6c68908e89825a5e51574a493e3c3619140a0701322d24201e) else (bif i.testBit 0 then .pattern 36 42 0xd6ccd4e49aa0abaec5c05b5e52547c796a6c8f90828819140a0701322d24201e4b463e3d37 else .pattern 33 43 0xd6ccd3e49aa0adaec5c05b5e51547c7a696c8e90848719140a0701322d24201e4b463e3c38)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 34 1 0xe4d6d3cc908f7c7a5e5bc5c06c54aeac8752a09a8369464b3e373d2d32241e2014190a0107 else .pattern 35 1 0xe2d6d5cc908d7c7a5e5dc5c06c54aeac8950a09a8369464b3e373d2d32241e2014190a0107) else (bif i.testBit 0 then .pattern 40 46 0xd6ced2e25a5e7c7b8d909aa26984adae5088c2c1566c14190a01072f31241d20474c3e383a else .pattern 32 22 0xd6cfe2d27c7a5a5e908dacae50899aa36983c2c06c5714190a0107494b3e373a2d32241e20)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 40 29 0xd6d3cce3a09ac2c1acae5e5b56528f9083877c7b696c312f24201d19140a07014c473e3d35 else .pattern 32 2 0xd6d3e4ccc2c0a09aaead8e9084875e5b57517c7a6c69322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 38 48 0xd6cdd5e35a5e7e798e909aa06b82aaae5089c2c1566c14190a01072f31241b22474a3e383c else .pattern 39 0 0xe2d6d4cfc2c0aeaaa09a908d89837e7b6c695e5a57504a473e3d37312f24221b19140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 49 35 0xd6d4cfe25e5a8d907d7ba09a846ac2c0576caaae50882d32241b2314190a0107494a3e373b else .pattern 37 48 0xd6ccd5e35b5e7e798e909aa06b82abae4f89c2c1566c14190a01072f31241b22474a3e383c) else (bif i.testBit 0 then .pattern 28 48 0xd6ccd3e35b5e7e7b8e909aa06984adae4f87c2c1566c14190a01072f31241b22474a3e383c else .pattern 48 35 0xd6d3cce45e5b8f907d7aa09a836bc2c0576cacae4f872d32241b2314190a0107494a3e373b))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 33 3 0xeed5e3cd8b9460597d73bbbd5470a79b8367afa987512d30241d23464c3e383b14190a0107 else .pattern 48 3 0xeed3e4ce8b9261597d73bcbd546fa79b8367afa989502d30241e22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 32 11 0xeee3cfd37d73928b5962afa98951bdbb7054a59b6783464c3e363d14190a01072f30241d21 else .pattern 34 51 0xcdeed5e359607e738b94a59b6783a9af5287bbbd547014190a01072f30241c22464b3e373d)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 35 51 0xcfeed3e359627e738b92a59b6783a9af5089bbbd547014190a01072f30241c22464b3e373d else .pattern 49 3 0xeed2e3cd8b9460597d75bcbd566da79b8367b2a9874f2d30241e22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 36 0 0xeee3d2cdbdbbb2a9a59b948b87837e766d676059574f4b463e3d37302f24221c19140a0701 else .pattern 28 2 0xeed4e4ccbcbda49cafa98b938487605956527e746d67302d24221e4b493e3c3519140a0701)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 38 2 0xeed5e2ccbbbda49eafa98b938289615957507e746d67302d24221e4b493e3c3519140a0701 else .pattern 37 2 0xeed4e2ccbcbda49eafa98b938289625956507e746d67302d24221e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 47 28 0xeed3cce3a49ebcbda9af625956508b9283897d75676d302d24221e19140a07014c493e3b35 else .pattern 29 2 0xeed3e4ccbbbda49dafa98b928488615957507d766d67302d24231d4c493e3b3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 28 1 0xeee4d4cd938b7d736059bdbc6f54afa98951a79b8267474a3e383c2c32241e2114190a0107 else .pattern 40 1 0xeee4d3ce928b7d736159bdbc6f54afa98852a59b8467494a3e363c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 39 25 0xcfeee2d27e745961938ba9b24f87a59b6784bdbb6d5714190a0107494a3e363c2c31241e22 else .pattern 37 1 0xeee4d2cd938b7d756059bdbc6d56b1a9894fa79b8267474a3e383c2c32241e2114190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 38 1 0xeee3d2cd948b7d756059bdbc6d56b2a9884fa79b8267474a3e383c2c32241e2114190a0107 else .pattern 34 18 0xcceee3d5a9afa79cbdbb7c74677059605154948b878319140a07014c473e3a38312c24231d) else (bif i.testBit 0 then .pattern 36 3 0xeed5e2cc8b9461597c74bbbd5470a79d8267afa988502c31241d23474c3e383a14190a0107 else .pattern 42 1 0xeee4d4cc928b7c746059bdbc6f54afa98852a59d8467494b3e373a2c32241e2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 35 18 0xceeee1d5a9b1a79cbdb97c74677059604f56948b878319140a07014c473e3a38312c24231d else .pattern 46 30 0xeed5cee1a59eb9bda9b06159574f8b9283897c74676f312c24221e19140a07014c493e3a36) else (bif i.testBit 0 then .pattern 31 2 0xeed4e1cfb9bda59db0a98b9284886259564f7c747067312c24231d4c493e3a3619140a0701 else .pattern 41 1 0xeee1d4cf928b7c746059bdb96f57b2a9884fa59d8467494b3e373a2c32241e2114190a0107)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 43 1 0xeee1d5ce928b7c746059bdb96f57b1a9894fa59e8367494b3e373a2c32241e2114190a0107 else .pattern 42 2 0xeed4e4cdb9bda59bafa98b938487605957517c766f67322c24231c4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 41 2 0xeed3e4ceb9bda59bafa98b928488615957507c766f67322c24231c4b493e3c3519140a0701 else .pattern 43 2 0xeed3e3cfb9bda59bafa98b928488625956507c757067322c24231c4b493e3c3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 45 36 0xeed3cce45f598b937d75a49c8467bcbd566da9b152872d32241e2014190a0107494a3e363c else .pattern 44 35 0xeed3cee162598b927d73a49e8367bcbd546fa9b150892d32241e2014190a0107494a3e373b) else (bif i.testBit 0 then .pattern 45 8 0xeee1cdd4b0a9bdbca49e7d736f67938b8982596251544a493e3c3619140a0701322d24201e else .pattern 30 1 0xeee2d5ce948b7c745f59bdb97056b1a98752a59b8367464c3e363d2f31241d2014190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 9 0xeee3cfd37c75928b595fb2a98850bdb97056a59b6784464b3e383c14190a01072f32241c20 else .pattern 31 1 0xeee4d3ce928b7c765f59bdb96f57b1a98950a59b8367464b3e373d2f32241c2014190a0107) else (bif i.testBit 0 then .pattern 30 2 0xeed2e3cfbbbda59bb0a98b928389625954517c747067312f24201d4c463e3d3619140a0701 else .pattern 39 43 0xceeed2e2a79ba9b2bcbd596150547c74676f8b94828819140a0701322d24201e4b463e3c38)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 32 29 0xeed5cee1a49cb9bda9b1605956528b9483877c746770312f24201d19140a07014c473e3d35 else .pattern 40 2 0xeed4e1cfb9bda49cb2a98b938487605957517c746f67322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 33 0 0xeee3d5ccbdbbafa9a49c948b87837e747067605954524a473e3d37312f24221b19140a0701 else .pattern 49 0 0xeee2d5ccbdbbafa9a49e938b89827e747067615954504a473e3c38312f24221b19140a0701))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 48 0 0xeee1d4cfbdb9b2a9a49c938b87847e7470676059564f4a473e3c38312f24221b19140a0701 else .pattern 44 5 0xeee1cfd3b1a9bdb9a49c7d757067938b878459624f564a493e3c3619140a0701322d24231b) else (bif i.testBit 0 then .pattern 47 10 0xeee1cdd57d75938b5960b1a9894fbdb97056a49e6782474a3e383c14190a01072f32241b21 else .pattern 29 1 0xeee1d4cd948b7d766059bdb96f57b2a9884fa49d8267474a3e373d2f32241b2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 27 11 0xf8e3cfd37773928b5962afa98951bdbb70549b9f6983464c3e363d14190a01072f30241d21 else .pattern 11 3 0xf8d3e4ce8b9261597773bcbd546f9f9b836bafa989502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 18 11 0xf8e3ccd57774928b5960afa98951bdbb70549e9f6883464c3e383b14190a01072f30241d21 else .pattern 11 11 0xf8e2ccd57774948b5961afa98852bdbb70549d9f6882464c3e363d14190a01072f30241d21))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 18 3 0xf8d2e4ce8b9260597774bcbd566d9f9b836bb1a9894f2f30241d21464c3e383b14190a0107 else .pattern 27 3 0xf8d2e3cd8b9460597775bcbd566d9f9b836bb2a9874f2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 11 15 0xf8cde4d2a9b09b9fbdbb76776a6d59614f57938b898219140a07014c463e3d36302f24221c else .pattern 18 47 0xf8cfd4e1596074778b929d9f6884a9b24f88b9bd567014190a01072f30241d21464c3e383b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 25 11 0xf8e1ced57774928b5960b1a9894fbdb970569e9f6883464c3e383b14190a01072f30241d21 else .pattern 27 15 0xf8cee1d3a9b29c9fbdb97677686f59614f57948b878319140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 8 1 0xf8e4d3ce928b77736159bdbc6f54afa988529f9b8469494a3e363c2c32241e2114190a0107 else .pattern 6 35 0xf8d3cfe362598b9273779f9b846abbbd5470a9af50882c32241c2314190a0107494a3e373b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 20 1 0xf8e4d4cc928b77746059bdbc6f54afa988529f9d8468494a3e373b2c32241e2114190a0107 else .pattern 6 1 0xf8e2d4cc938b77746259bdbc6f54afa989519f9e8268494a3e363c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 20 35 0xf8d2cfe360598b9274779f9b846abbbd576da9b24f882c32241e2114190a0107494a3e373b else .pattern 8 35 0xf8d2cde460598b9376779f9b846abbbd576da9b14f872c32241c2314190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 6 39 0xf8cdd2e39b9fa9b0bcbd59624f5675776b6d8b94828819140a0701322c24231c4a493e3c36 else .pattern 23 1 0xf8e1d4cf928b77746059bdb96f57b2a9884f9f9d8468494a3e373b2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 20 23 0xf8cee1d574775960928ba9b14f899e9f6883bdb96f5714190a0107494a3e373b2c32241e21 else .pattern 8 39 0xf8cfd3e19c9fa9b1b9bd59624f56757768708b93848719140a0701322c24231c4a493e3c36))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 11 46 0xf7ccd4e2595f74778b949d9f6b82a9b25088bcbd566d14190a01072f31241d20474c3e383a else .pattern 6 22 0xf7cce2d57477595f938ba9b150899e9f6a82bdbb6d5714190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 27 46 0xf7cfd3e1596173778b929d9f6984a9b25088bbbd547014190a01072f31241d20474c3e383a else .pattern 8 22 0xf7cee1d373775962928ba9b150899e9f6983bdbc6f5414190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 11 29 0xf7d2cde39f9bbbbda9b2605957518b9483877677696d312f24201d19140a07014c473e3d35 else .pattern 6 2 0xf7d2e4cdbcbd9f9bb1a98b9384876059565277756d69322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 27 29 0xf7d5cee19f9cb9bda9b1605956528b94838774776870312f24201d19140a07014c473e3d35 else .pattern 8 2 0xf7d4e1cfb9bd9f9cb2a98b9384876059575177746f68322d24201e4b493e3c3519140a0701)))))))) else (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 27 0 0xf7e2d5ccbdbbafa99f9e938b89827774706a615954504c473e3a38312f24221b19140a0701 else .pattern 8 5 0xf7e2ccd4afa9bdbc9d9f77746f6b948b8882596250544b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 11 0 0xf7e1d4cfbdb9b2a99f9c938b87847774706a6059564f4c473e3a38312f24221b19140a0701 else .pattern 6 5 0xf7e1ced5b1a9bdb99c9f77746f6b948b878359604f574b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 18 29 0xf7d5cde39f9bb9bda9af605956528b94838775776970312f24221b19140a07014c473e3d35 else .pattern 18 0 0xf7e2d4cfbdb9afa99f9b938b89827774706a625956504c473e3d35312f24221b19140a0701) else (bif i.testBit 0 then .pattern 18 14 0xf7cee4d3a9af9b9fbdb97677696f59615057928b898319140a07014c473e3d35312f24221b else .pattern 25 0 0xf7e3d3cfbdb9afa99f9b928b898377757069625956504c473e3d35312f24221b19140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 20 2 0xf7d4e4cdb9bd9f9bafa98b9384876059575177766f69322d24231b4b493e3c3519140a0701 else .pattern 20 5 0xf7e2ced5afa9bdb99b9f77746f6b948b8882596150574b493e3c3519140a0701322d24231b) else (bif i.testBit 0 then .pattern 23 5 0xf7e4ced3afa9bdb99b9f77766f69928b8884596150574b493e3c3519140a0701322d24231b else .pattern 20 38 0xf7cfd3e39b9fa9afb9bd59625056757769708b92848819140a0701322d24231b4b493e3c35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 9 11 0xf8e2ced57774948b595faeaa8852beb870569aa26882464c3e363d14190a01072f30241d21 else .pattern 5 3 0xf8d3e3cf8b925f597775b8be5670a39a8368aeaa89502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 16 15 0xf8cde3d5aaae9aa1beb875776870595f5256948b878319140a07014c463e3d36302f24221c else .pattern 21 11 0xf8e1cfd47774928b5960aeaa8951c0b870549aa36883464c3e383b14190a01072f30241d21)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 11 0xf8e1cfd47774928b5962aeaa8951c0b870549aa16883464c3e363d14190a01072f30241d21 else .pattern 4 3 0xf8d3e1cf8b9261597775b8c05470a39a8368aeaa89502f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 9 3 0xf8d3e1ce8b9261597776b8c1546fa39a8368aeaa89502f30241c22464c3e383b14190a0107 else .pattern 17 15 0xf8cde1d5aaae9aa1c0b87577687059615254948b878319140a07014c463e3d36302f24221c)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 2 11 0xf8e3cfd37773928b5962aeac894fbeb870569aa06983464c3e363d14190a01072f30241d21 else .pattern 0 3 0xf8d4e4cd8b9360597773b8be5670a09a846aaead874f2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 12 15 0xf8cfe2d4abae9aa0beb873776a7059624f56938b898219140a07014c463e3d36302f24221c else .pattern 21 3 0xf8d5e3cc8b9260597774b8c1566da09a836baeac894f2f30241d21464c3e383b14190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 0 11 0xf8e4ccd37776928b5961aeac894fc0b86d579aa06983464c3e363d14190a01072f30241d21 else .pattern 1 11 0xf8e3ccd37776928b5962aeac894fc1b86d569aa06983464c3e363d14190a01072f30241d21) else (bif i.testBit 0 then .pattern 7 3 0xf8d5e3cc8b9260597775b8c1566da09a836baeab894f2f30241c22464c3e383b14190a0107 else .pattern 10 15 0xf8cce2d4abae9aa0c1b876776a6d59624f56938b898219140a07014c463e3d36302f24221c)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 21 47 0xf8ced2e4596074778b929aa26884adae4f88b8be567014190a01072f30241d21464c3e383b else .pattern 22 11 0xf8e3cfd27774928b5960aeac894fbeb870569aa36883464c3e383b14190a01072f30241d21) else (bif i.testBit 0 then .pattern 3 11 0xf8e3cfd27774928b5962aeac894fbeb870569aa16883464c3e363d14190a01072f30241d21 else .pattern 5 11 0xf8e2cfd27774938b5962aeac894fbeb870569aa26882464c3e363d14190a01072f30241d21))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 4 11 0xf8e2ced27774948b5962aead884fbeb870569aa26882464c3e363d14190a01072f30241d21 else .pattern 3 3 0xf8d2e3cf8b9260597775b8be5670a39a8368aeab894f2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 1 3 0xf8d2e4cd8b9360597775b8be5670a29a8468aead874f2f30241c22464c3e383b14190a0107 else .pattern 2 3 0xf8d2e3cd8b9460597775b8be5670a39a8368aead874f2f30241c22464c3e383b14190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 15 0xf8cee4d2abae9aa1beb87677686f59614f57928b898319140a07014c463e3d36302f24221c else .pattern 14 15 0xf8cfe3d2abae9aa1beb87577687059624f56928b898319140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 15 15 0xf8cde3d2adae9aa1beb87577687059624f56948b878319140a07014c463e3d36302f24221c else .pattern 13 15 0xf8cfe2d2abae9aa2beb87577687059624f56938b898219140a07014c463e3d36302f24221c))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 17 1 0xf8e2d4cf938b77745f59beb86f57aeaa8951a39a8268494a3e363c2c32241e2114190a0107 else .pattern 15 35 0xf8d3cee45f598b927677a29a8468b8be576faaae50882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 4 39 0xf8cdd4e49aa1aaaeb8be595f51577677686f8b93848719140a0701322c24231c4a493e3c36 else .pattern 19 1 0xf8e1d5ce928b77746059c1b86f54aeaa8852a29a8468494a3e373b2c32241e2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 1 0xf8e1d5ce928b77746159c1b86f54aeaa8852a19a8468494a3e363c2c32241e2114190a0107 else .pattern 17 35 0xf8d3cfe162598b927577a29a8468b8c05470aaae50882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 16 35 0xf8d3cee162598b927677a29a8468b8c1546faaae50882c32241c2314190a0107494a3e373b else .pattern 9 39 0xf8cdd4e19aa1aaaeb8c1596251547677686f8b93848719140a0701322c24231c4a493e3c36)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 13 1 0xf8e4d3ce928b77736159beb86f57aead884fa09a8469494a3e363c2c32241e2114190a0107 else .pattern 10 35 0xf8d5cde360598b947377a09a836bb8be576facae4f872c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 1 39 0xf8ced5e29aa0abaeb8be59614f5773776b6f8b94828819140a0701322c24231c4a493e3c36 else .pattern 19 35 0xf8d4cce460598b927477a09a846ab8c0576dadae4f882c32241e2114190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 12 1 0xf8e4d3cc928b77756159c0b86d57aead884fa09a8469494a3e363c2c32241e2114190a0107 else .pattern 10 1 0xf8e3d3cc928b77756259c1b86d56aead884fa09a8469494a3e363c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 26 35 0xf8d4cce460598b927677a09a846ab8c0576dabae4f882c32241c2314190a0107494a3e373b else .pattern 0 39 0xf8ccd5e29aa0abaeb8c059614f5775776b6d8b94828819140a0701322c24231c4a493e3c36))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 24 1 0xf8e4d2ce928b77746059beb86f57aead884fa29a8468494a3e373b2c32241e2114190a0107 else .pattern 19 23 0xf8cfe3d274775960928bacae4f899aa36883beb86f5714190a0107494a3e373b2c32241e21) else (bif i.testBit 0 then .pattern 14 1 0xf8e4d2ce928b77746159beb86f57aead884fa19a8468494a3e363c2c32241e2114190a0107 else .pattern 16 1 0xf8e2d2cf938b77746159beb86f57aeac894fa39a8268494a3e363c2c32241e2114190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 15 1 0xf8e2d2ce948b77746159beb86f57aead884fa39a8268494a3e363c2c32241e2114190a0107 else .pattern 14 35 0xf8d2cee460598b927677a29a8468b8be576fabae4f882c32241c2314190a0107494a3e373b) else (bif i.testBit 0 then .pattern 13 35 0xf8d2cde460598b937677a29a8468b8be576facae4f872c32241c2314190a0107494a3e373b else .pattern 12 35 0xf8d2cde360598b947677a39a8368b8be576facae4f872c32241c2314190a0107494a3e373b)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 3 39 0xf8ced2e49aa1abaeb8be59614f577677686f8b92848819140a0701322c24231c4a493e3c36 else .pattern 7 39 0xf8cfd2e39aa1abaeb8be59624f56757768708b92848819140a0701322c24231c4a493e3c36) else (bif i.testBit 0 then .pattern 5 39 0xf8cdd2e49aa1acaeb8be59614f577677686f8b93848719140a0701322c24231c4a493e3c36 else .pattern 2 39 0xf8ced2e29aa3abaeb8be59614f577677686f8b94828819140a0701322c24231c4a493e3c36)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 7 46 0xf7ced3e4595f73778b929aa26984adae5088b8be567014190a01072f31241d20474c3e383a else .pattern 3 46 0xf7cfd3e3595f73778b929aa36983acae5089b8be567014190a01072f31241d20474c3e383a) else (bif i.testBit 0 then .pattern 14 22 0xf7cee4d37377595f928badae50889aa26984beb86f5714190a0107494b3e373a2d32241e20 else .pattern 26 22 0xf7cfe3d37377595f928bacae50899aa36983beb86f5714190a0107494b3e373a2d32241e20))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 4 46 0xf7ccd5e3595f74778b929aa16b83acae5089b8c1566d14190a01072f31241d20474c3e383a else .pattern 9 46 0xf7ccd5e2595f74778b939aa26b82acae5089b8c1566d14190a01072f31241d20474c3e383a) else (bif i.testBit 0 then .pattern 5 46 0xf7ccd3e3595f76778b929aa36983acae5089b8c1566d14190a01072f31241d20474c3e383a else .pattern 16 22 0xf7cce4d47477595f928badae50889aa16a84c0b86d5714190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 17 22 0xf7cce2d47477595f948badae50889aa36a82c0b86d5714190a0107494b3e373a2d32241e20 else .pattern 15 22 0xf7cce4d37577595f928badae50889aa26984c0b86d5714190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 1 46 0xf7cfd4e1596073778b929aa36983abae5189b8c0547014190a01072f31241d20474c3e383a else .pattern 0 46 0xf7cdd4e1596073778b949aa36983adae5187b8c0547014190a01072f31241d20474c3e383a)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 2 46 0xf7cfd3e1596173778b929aa36983acae5089b8c0547014190a01072f31241d20474c3e383a else .pattern 12 22 0xf7cee1d573775960928babae52889aa26984c1b86f5414190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 10 22 0xf7cde1d573775960938bacae52879aa26984c1b86f5414190a0107494b3e373a2d32241e20 else .pattern 13 22 0xf7cee1d373775962928badae50889aa26984c1b86f5414190a0107494b3e373a2d32241e20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 29 0xf7d5cde3a09ab8beacae605956528b94838773776970312f24201d19140a07014c473e3d35 else .pattern 14 29 0xf7d3cfe3a09ab8beacae625956508b92838973776970312f24201d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 7 2 0xf7d4e4cdb8bea09aaead8b9384876059575177736f69322d24201e4b493e3c3519140a0701 else .pattern 3 2 0xf7d3e4ceb8bea09aaead8b9284886159575077736f69322d24201e4b493e3c3519140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 10 29 0xf7d4cce4a09ab8c0abae605957518b9283897677696d312f24201d19140a07014c473e3d35 else .pattern 12 29 0xf7d3cce4a09ab8c0acae615957508b9283897677696d312f24201d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 13 29 0xf7d3cce3a09ab8c1acae625956508b9283897677696d312f24201d19140a07014c473e3d35 else .pattern 0 2 0xf7d5e3ccb8c1a09aaeab8b9284886059565277756d69322d24201e4b493e3c3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 2 2 0xf7d3e4ccb8c0a09aaead8b9284886159575077756d69322d24201e4b493e3c3519140a0701 else .pattern 1 2 0xf7d3e3ccb8c1a09aaead8b9284886259565077756d69322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 15 29 0xf7d2cfe3a19ab8beacae625956508b92838974776870312f24201d19140a07014c473e3d35 else .pattern 16 29 0xf7d2cfe2a29ab8beacae625956508b93828974776870312f24201d19140a07014c473e3d35))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 17 29 0xf7d2cee2a29ab8beadae625956508b94828874776870312f24201d19140a07014c473e3d35 else .pattern 5 2 0xf7d2e4ceb8bea19aaead8b9284886159575077746f68322d24201e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 9 2 0xf7d2e2cfb8bea39aaeac8b9382896159575077746f68322d24201e4b493e3c3519140a0701 else .pattern 4 2 0xf7d2e2ceb8bea39aaead8b9482886159575077746f68322d24201e4b493e3c3519140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 26 0 0xf7e2d4cfbeb8aeaaa39a938b89827774706a5f5956504c473e3a38312f24221b19140a0701 else .pattern 14 0 0xf7e3d3cfbeb8aeaaa39a928b8983777570695f5956504c473e3a38312f24221b19140a0701) else (bif i.testBit 0 then .pattern 7 5 0xf7e2ced5aeaabeb89aa277746f6b948b8882595f50574b493e3a3719140a0701322d24231b else .pattern 3 5 0xf7e4ced3aeaabeb89aa277766f69928b8884595f50574b493e3a3719140a0701322d24231b))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 17 0 0xf7e1d5cec1b8aeaaa19a928b898377746f6b615954504c473e3a38312f24221b19140a0701 else .pattern 15 0 0xf7e1d3cfc0b8aeaaa39a928b898377757069615954504c473e3a38312f24221b19140a0701) else (bif i.testBit 0 then .pattern 16 0 0xf7e1d3cec1b8aeaaa39a928b898377766f69615954504c473e3a38312f24221b19140a0701 else .pattern 9 5 0xf7e1cfd4aeaac0b89aa17774706a928b8884596250544b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 4 5 0xf7e1cfd3aeaac0b89aa277757069928b8884596250544b493e3a3719140a0701322d24231b else .pattern 5 5 0xf7e1ced3aeaac1b89aa277766f69928b8884596250544b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 13 0 0xf7e3d2cfbeb8aeaba39a928b8983777570696059564f4c473e3a38312f24221b19140a0701 else .pattern 10 0 0xf7e4d2cdbeb8aeada29a938b8784777570696059564f4c473e3a38312f24221b19140a0701)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 12 0 0xf7e3d2cdbeb8aeada39a948b8783777570696059564f4c473e3a38312f24221b19140a0701 else .pattern 2 5 0xf7e4ced2aeabbeb89aa277766f69928b888459604f574b493e3a3719140a0701322d24231b) else (bif i.testBit 0 then .pattern 1 5 0xf7e4cdd2aeacbeb89aa277766f69938b878459604f574b493e3a3719140a0701322d24231b else .pattern 0 5 0xf7e3cdd2aeacbeb89aa377766f69948b878359604f574b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 19 29 0xf7d5cde3a09ab8beaaae605956528b94838775776970312f24221b19140a07014c473e3d35 else .pattern 19 0 0xf7e2d4cfbeb8aeaaa09a938b89827774706a625956504c473e3d35312f24221b19140a0701) else (bif i.testBit 0 then .pattern 19 14 0xf7cee4d3aaae9aa0beb87677696f59615057928b898319140a07014c473e3d35312f24221b else .pattern 24 0 0xf7e3d3cfbeb8aeaaa09a928b898377757069625956504c473e3d35312f24221b19140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 21 2 0xf7d4e4cdb8bea09aaeaa8b9384876059575177766f69322d24231b4b493e3c3519140a0701 else .pattern 21 5 0xf7e2ced5aeaabeb89aa077746f6b948b8882596150574b493e3c3519140a0701322d24231b) else (bif i.testBit 0 then .pattern 22 5 0xf7e4ced3aeaabeb89aa077766f69928b8884596150574b493e3c3519140a0701322d24231b else .pattern 21 38 0xf7cfd3e39aa0aaaeb8be59625056757769708b92848819140a0701322d24231b4b493e3c35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 29 43 0xd6ced3e49b9fb6afbcbd596150547377696f9792848519140a0701302d24221e4b463e3c38 else .pattern 36 51 0xd6cdd5e35960737797949b9f6a82b4af5285bbbd547014190a01072f30241c22464b3e373d) else (bif i.testBit 0 then .pattern 31 42 0xd6ccd4e29d9fb6afbcbd596250547477686f9794828519140a0701302d24221e4b463e3d37 else .pattern 30 40 0xd6cdd2e39b9fb6b0bcbd59624f567577696d9694838519140a0701302d24221e4c463e3d36))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 33 49 0xd6cdd2e35960757797949b9f6b82b4b24f85bcbd566d14190a01072f30241c22464b3e383c else .pattern 34 0 0xe3d6d2cdbdbbb4b29f9b9794858277766d6a6059574f4b463e3d37302f24221c19140a0701) else (bif i.testBit 0 then .pattern 32 3 0xd6d2e3cd969460597775bcbd566d9f9b836bb4b2854f2f30241c22464c3e383b14190a0107 else .pattern 30 37 0xd6d5cee16159969474779f9c8368b9bd576fb6b04f852d30241e2214190a0107464c3e363d)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 35 0 0xe1d6d4cdbdb9b4b29f9d9794858277766f686059574f4b463e3d37302f24221c19140a0701 else .pattern 32 15 0xd6cee1d3b4b29c9fbdb97677686f59614f579694858319140a07014c463e3d36302f24221c) else (bif i.testBit 0 then .pattern 43 41 0xd6ccd5e29d9fb3b1bbbd595f505774776b6d9794828519140a0701302d24231d4b493e3a37 else .pattern 41 41 0xd6ccd3e49d9fb3b1bbbd595f50577677696d9792848519140a0701302d24231d4b493e3a37))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 31 33 0xd6d4cce45f59969374779f9c846abcbd566db3b052852d30241e2214190a0107494c3e363a else .pattern 46 3 0xd6d5e3cc96945f597774bbbd576d9f9c836bb3b085512d30241d23494c3e363a14190a0107) else (bif i.testBit 0 then .pattern 35 12 0xe3d6ccd377759694595fb3b28550bdbc6d569c9f6b83474c3e383a14190a01072f30241c22 else .pattern 42 41 0xd6cfd3e19d9fb3b1bbbd59625054737769709792848519140a0701302d24231d4b493e3a37)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 34 12 0xe1d6ced3777396945961b3b28550bdbc6f549c9f6b83474c3e383a14190a01072f30241c22 else .pattern 36 32 0xd6d3cfe19f9cbbbdb3b2615954509693848573776a70302f24221c19140a07014c473e3a38) else (bif i.testBit 0 then .pattern 44 2 0xd6d2e2cebcbd9f9bb3b1979482856259565077746d6b302d24231d4b493e3c3519140a0701 else .pattern 29 34 0xd6d2cfe26159969374779f9b846abbbd576db3b250852d30241e2214190a0107494c3e353b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 47 3 0xd6d2e2ce969462597774bcbd566d9f9b836bb3b185502d30241d23494c3e353b14190a0107 else .pattern 48 29 0xd6d2cde39f9bbbbdb3b260595751969483857677696d302f24211d19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 49 29 0xd6d5cee19f9cb9bdb3b1605956529694838574776870302f24211d19140a07014c473e3d35 else .pattern 33 29 0xd6d3cee19f9cb9bdb3b261595750969483857677686f302f24221c19140a07014c473e3d35)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 47 19 0xd6cee4d3b6af9b9fbdbc7377696f596150549792858419140a07014a473e3c38312c24221e else .pattern 44 25 0xd6cee4d3737759619792b4af52859b9f6984bdbc6f5414190a0107494a3e363c2c31241e22) else (bif i.testBit 0 then .pattern 45 2 0xd6d3e3cfbbbd9f9bb4af979284856259545177737069312c24231d4a493e3c3619140a0701 else .pattern 37 44 0xd6cdd4e49b9fb6afbcbd596051547377696f9693848519140a0701322c24211e4a473e3c38))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 19 0xd6cce2d4b6af9d9fbdbc7477686f596250549794858219140a07014a473e3d37312c24221e else .pattern 43 35 0xd6d4cce46059979274779f9d8468bcbd546fb4af52852c31241e2214190a0107494a3e373b) else (bif i.testBit 0 then .pattern 38 44 0xd6ccd4e49c9fb6afbcbd596051547477686f9693848519140a0701322c24211e4a473e3c38 else .pattern 42 35 0xd6d2cfe36059979274779f9b846abbbd576db4b24f852c31241e2214190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 45 27 0xd6cee2d2747759629794b4b14f859b9f6b82bdbc6d5614190a0107494a3e363c2c31241d23 else .pattern 28 44 0xd6cdd2e49b9fb6b1bcbd59604f567577696d9693848519140a0701322c24211e4a473e3c38) else (bif i.testBit 0 then .pattern 40 35 0xd6d2cde46059969376779f9b846abbbd576db4b14f852c32241c2314190a0107494a3e373b else .pattern 41 35 0xd6d4cfe16059979274779f9d8468b9bd576fb4b24f852c31241e2214190a0107494a3e373b))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 1 0xe1d6d5ce969477746059bdb96f57b6b1854f9f9c8368474a3e373d2c32241e2114190a0107 else .pattern 40 39 0xd6cfd3e19c9fb4b1b9bd59624f56757768709693848519140a0701322c24231c4a493e3c36) else (bif i.testBit 0 then .pattern 49 48 0xd6cfd3e3595f757797929b9f6984b3b25085b9bd567014190a01072f31241b22474a3e383c else .pattern 38 35 0xd6d5cee25f59969474779f9b836bb9bd576fb3b150852d32241b2314190a0107494a3e373b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 5 0xe4d6cdd4b3b0bdb99b9f77766f6996938584595f51574a493e3c3619140a0701322d24231b else .pattern 48 48 0xd6ced2e25961747797949b9f6b82b3b25085bcbd546f14190a01072f31241b22474a3e383c) else (bif i.testBit 0 then .pattern 37 35 0xd6d2cee26259969474779f9b836bbcbd546fb3b150852d32241b2314190a0107494a3e373b else .pattern 28 35 0xd6d2cfe26259969374779f9b846abbbd5470b3b150852d32241b2314190a0107494a3e373b))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 49 0xe5cdd2e4656076778b939b9f6984a9b14f87c5bb536d14190a01072d30241d23464b3e383c else .pattern 48 20 0xe5cfe2d2a9b29b9fc5bb74776a6d64614f53938b878419140a07014c463e3b38302d24221e) else (bif i.testBit 0 then .pattern 47 49 0xe5cfd4e1656074778b939c9f6884a9b24f87c5b9536f14190a01072d30241e22464b3e383c else .pattern 49 20 0xe5cee1d5a9b09e9fc5b97477686f64614f53928b898319140a07014c463e3b38302d24221e)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 33 11 0xe5e1cfd37773928b6461b2a9884fc2bb70539d9f6984474c3e383a14190a01072f30241d21 else .pattern 36 12 0xe5e1ced37773948b6461b2a9874fc2bc6f539c9f6b83474c3e383a14190a01072f30241c22) else (bif i.testBit 0 then .pattern 34 32 0xd3e5cfe19f9cc2bba9b26461534f8b93848773776a70302f24221c19140a07014c473e3a38 else .pattern 35 32 0xd5e5cde19f9ec2bba9b06461534f8b93828973776a70302f24221c19140a07014c473e3a38)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 38 24 0xe5cde4d473776560938ba9af52879b9f6984c2bc6f5314190a0107494b3e353c2d30241e22 else .pattern 39 2 0xd3e5e3cfc2bb9f9bafa98b9284886562535077737069302d24231d4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 49 11 0xe5e3cfd37773928b6462afa98951c2bb70539b9f6983474c3e353d14190a01072f30241d21 else .pattern 37 24 0xe5cce4d474776560938ba9af52879c9f6884c2bc6f5314190a0107494b3e353c2d30241e22)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 28 24 0xe5cce2d474776562938ba9af50899e9f6882c2bc6f5314190a0107494b3e353c2d30241e22 else .pattern 48 11 0xe5e2ccd57774948b6461afa98852c2bb70539d9f6882474c3e353d14190a01072f30241d21) else (bif i.testBit 0 then .pattern 31 27 0xe5cde4d276776560938ba9b14f879b9f6984c5bb6d5314190a0107474a3e383c2c31241d23 else .pattern 44 1 0xe5e2d2cf938b77746462c5bb6d53b1a9894f9f9b826a474a3e373d2c32241e2114190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 43 26 0xe5cde3d276776462948ba9b04f889b9f6a82c5bb6d5314190a0107474a3e373d2c32241c23 else .pattern 29 25 0xe5cfe1d474776560938ba9b24f879c9f6884c5b96f5314190a0107474a3e383c2c31241e22) else (bif i.testBit 0 then .pattern 42 26 0xe5cee1d376776462948ba9b14f879c9f6883c5b96f5314190a0107474a3e373d2c32241c23 else .pattern 41 26 0xe5cde1d476776462948ba9b04f889d9f6882c5b96f5314190a0107474a3e373d2c32241c23)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 36 18 0xe5cce3d5a9af9c9fc5bb74776b6d63605153948b878319140a07014c473e3a38312c24231d else .pattern 33 19 0xe5cce2d5a9af9e9fc5bb74776a6d63615053938b898219140a07014c473e3a38312c24221e) else (bif i.testBit 0 then .pattern 34 3 0xd5e5e2cc8b9463617774c5bb536d9f9d826bafa988502c31241d23474c3e383a14190a0107 else .pattern 35 3 0xd3e5e4cc8b9263617776c5bb536d9f9d8469afa988502c31241d23474c3e383a14190a0107)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 30 7 0xe5e3cfd3b2a9c2bb9b9f77737069928b8884655f50534a473e3c3819140a0701312f24201d else .pattern 31 6 0xe5e4cdd4b0a9c2bc9b9f77736f6b938b8982645f51534a473e3c3819140a0701322f24201c) else (bif i.testBit 0 then .pattern 46 0 0xe5e3d5cdc2bbb0a99f9b948b88827773706a645f53524a473e3d37322f24201c19140a0701 else .pattern 30 21 0xe5cce2d57477655f938ba9b150899e9f6882c2bb705314190a0107474a3e383c2f31241d20)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 35 0xd4e5cce4645f8b9274779f9d8468c2bc536fa9b052882d32241e2014190a0107494a3e373b else .pattern 45 42 0xe5cfd2e29b9fa9b1c5bb6362505374776a6d8b93828919140a0701322d24201e4b463e3d37) else (bif i.testBit 0 then .pattern 44 43 0xe5cfd4e19c9fa9b2c5b9636051537477686f8b93848719140a0701322d24201e4b463e3c38 else .pattern 45 1 0xe5e1d5ce948b77746360c5b96f53b1a987529f9c8368464b3e373d2d32241e2014190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 32 46 0xe5cfd3e1636173778b929d9f6984a9b25088c2bb537014190a01072f31241d20474c3e383a else .pattern 40 22 0xe5cee1d373776362928ba9b150899e9f6983c2bc6f5314190a0107494b3e373a2d32241e20) else (bif i.testBit 0 then .pattern 38 5 0xe5e3cfd2b0a9c2bb9b9f7774706a928b888464624f534a493e3b3719140a0701322d24231b else .pattern 28 5 0xe5e2ced2b1a9c2bc9b9f77746f6b948b878364624f534a493e3b3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 37 5 0xe5e2cfd2b1a9c2bb9b9f7774706a938b878464624f534a493e3b3719140a0701322d24231b else .pattern 29 4 0xe5e2ced2b2a9c2bc9b9f77746f6b948b888264614f534a473e3c3819140a0701322f24211b) else (bif i.testBit 0 then .pattern 47 0 0xe5e2d2cfc2bbb1a99f9b938b89827774706a6462534f4a473e3d37322f24211b19140a0701 else .pattern 43 5 0xe5e4cdd4afa9c5b99b9f77766f69938b8784636051534b463e3c3819140a0701322d24231b)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 42 5 0xe5e2ced5afa9c5b99b9f77746f6b948b8882636150534b463e3c3819140a0701322d24231b else .pattern 41 5 0xe5e4ced3afa9c5b99b9f77766f69928b8884636150534b463e3c3819140a0701322d24231b) else (bif i.testBit 0 then .pattern 32 0 0xe5e2d5ccc2bbafa99f9e938b89827774706a636153504c473e3a38312f24221b19140a0701 else .pattern 40 5 0xe5e2ccd4afa9c2bc9d9f77746f6b948b8882636250534b493e3a3719140a0701322d24231b)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 28 3 0xeed5e3cd8e90645a7972b8c1566da09a846ab6aa874e2d30241e22464c3e383b14190a0107 else .pattern 40 3 0xeed5e2ce8d90645a7a72b8c1566da09a836bb4aa894e2f30241c22464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 37 3 0xeed5e1cd8e90645c7972b8c1546fa29a8468b6aa874e2d30241e22464c3e383b14190a0107 else .pattern 38 3 0xeed4e1cd8f90645c7972b8c1546fa39a8368b6aa874e2d30241e22464c3e383b14190a0107))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 49 0xcfeed3e1655b727a8e909aa36882b4aa4e89b8c0547014190a01072f30241c22464b3e383c else .pattern 44 11 0xeee2ced27b72908d645ab3ad884ec1b86d569aa26984474c3e383a14190a01072f30241d21) else (bif i.testBit 0 then .pattern 45 32 0xeed2cde3a19ab8c1b3ad645a564e8e908487727b6a6d302f24221c19140a07014c473e3a38 else .pattern 45 12 0xeee2ccd57872908e645cb3ab894ec1b86f549aa26b82474c3e383a14190a01072f30241c22)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 33 2 0xeed4e4ccb8c0a09ab3ab8f908288655b574e79726d6b302d24231d4b493e3c3519140a0701 else .pattern 49 2 0xeed3e4ccb8c0a09ab3ad8e908487655b574e7a726d69302d24221e4b493e3c3519140a0701) else (bif i.testBit 0 then .pattern 48 2 0xeed2e3cfb8bea39ab3ab8e908289655b574e79726f68302d24221e4b493e3c3519140a0701 else .pattern 47 34 0xeed2cde4645c8e907279a29a8468b8be576fb3ad4e872d30241e2214190a0107494c3e353b))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 29 3 0xeed2e3cd8f90645d7972b8be5670a39a8368b3ac874e2d30241d23494c3e353b14190a0107 else .pattern 44 29 0xeed2cfe2a29ab8beb3ab645c574e8e908289727b686f302f24221c19140a07014c473e3d35) else (bif i.testBit 0 then .pattern 34 27 0xcdeee4d47279655a908fb4aa4e889aa06b82c0b86d5714190a0107494a3e363c2c31241d23 else .pattern 35 27 0xcfeee2d4727b655a908db4aa4e889aa06984c0b86d5714190a0107494a3e363c2c31241d23)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 33 1 0xeee4d4cd908f7972645ac0b86d57b6aa884ea09a826a474a3e373d2c32241e2114190a0107 else .pattern 48 1 0xeee2d5ce908d7a72645ac1b86d56b6aa884ea09a8469474a3e383c2c32241e2114190a0107) else (bif i.testBit 0 then .pattern 32 35 0xeed4cfe2645a8d90727ba09a846ab8c0576db4aa4e882c32241c2314190a0107494a3e373b else .pattern 36 2 0xeed4e1cdb8c0a39ab4aa8f908288655d544e79727068312c24231d4a493e3c3619140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 49 1 0xeee1d4cd908f7972645cc1b86f54b6aa884ea39a8268474a3e383c2c32241e2114190a0107 else .pattern 46 33 0xeed4cfe2635c8d907278a39a8369b8be576fb4aa4e892c31241e2214190a0107494c3e363a) else (bif i.testBit 0 then .pattern 31 3 0xeed5e2ce8d90635d7872b8be5670a29a8469b4aa884e2c31241d23494c3e363a14190a0107 else .pattern 30 3 0xeed3e4ce8f90635b7872b8be576fa29a826bb4aa884e2c32241c23494b3e373a14190a0107)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 39 19 0xceeee1d3b6aa9aa3c1b8727a696d635b4e56908f878319140a07014c473e3a38312c24221e else .pattern 30 0 0xeee1d4cfc0b8b4aaa19a908d88847b726d6a635b574e4b493e3a37322c24231c19140a0701) else (bif i.testBit 0 then .pattern 42 3 0xeed5e3cc8d90635b7972b8c1566da09a836bb4ac894e2f31241d20464c3e383b14190a0107 else .pattern 34 42 0xcceed4e49aa0b6abb8c0635b4e5772796a6d8f90828819140a0701322d24201e4b463e3d37)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 36 1 0xeee4d3cc908f7a72635bc0b86d57b6ac874ea09a8369464b3e373d2d32241e2014190a0107 else .pattern 43 3 0xeed2e4ce8d90635b7972b8be5670a29a8468b4ad884e2f31241d20464c3e383b14190a0107) else (bif i.testBit 0 then .pattern 41 3 0xeed2e3cf8d90635b7972b8be5670a39a8368b4ac894e2f31241d20464c3e383b14190a0107 else .pattern 35 42 0xceeed2e49aa2b6abb8be635b4e577279686f8f90828819140a0701322d24201e4b463e3d37)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 46 6 0xeee4ced2b4adbeb89aa17a727068908d8884635b4e564b463e3c3819140a0701322f24201c else .pattern 31 0 0xeee3d2cfbeb8b4aca19a908d89837b726f68635b574e4b463e3d37322f24201c19140a0701) else (bif i.testBit 0 then .pattern 28 0 0xeee3d5ccc1b8b3aba09a908e898279726f6b655b544e4a473e3c38312f24221b19140a0701 else .pattern 38 0 0xeee4d3ccc0b8b3ada09a908e87847a727069655b544e4a473e3c38312f24221b19140a0701))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then .pattern 37 0 0xeee3d3ccc1b8b3ada09a908e87847b726f69655b544e4a473e3c38312f24221b19140a0701 else .pattern 47 4 0xeee2ccd4b3adc1b89aa07b726f69908d8884645c4e544a473e3c3819140a0701322f24211b) else (bif i.testBit 0 then .pattern 29 0 0xeee2d5ccc0b8b3aca09a908d89837a727069645d544e4a473e3d37322f24211b19140a0701 else .pattern 42 0 0xeee3d5cdbeb8b4aaa09a908e89827972706a635d564e4c463e3d36312f24221b19140a0701)) else (bif i.testBit 1 then (bif i.testBit 0 then .pattern 43 0 0xeee2d4cfbeb8b4aaa09a908d89837b726f69635c574e4c463e3d36312f24221b19140a0701 else .pattern 41 0 0xeee2d5cebeb8b4aaa09a908d89837a727069635d564e4c463e3d36312f24221b19140a0701) else (bif i.testBit 0 then .pattern 40 0 0xeee3d2cfbeb8b3aba39a908e89827972706a635b564e4c473e3a38312f24221b19140a0701 else .pattern 32 5 0xeee4ced2b3abbeb89aa279726f6b908f8882635b4e574b493e3a3719140a0701322d24231b))))))))))
def posOK (i : Nat) := decide (data.pos i < 2^data.varCount) && validRule table charts registered ⟨data.pos i,0⟩ (posRule i)
def negOK (i : Nat) := validRule table charts registered ⟨0,data.neg i⟩ (negRule i)
def killOK (i : Nat) := (Sector212BitSupport.support (data.kill i)).all (checkConflict table i)
structure Boundary where
  active : Nat
  chosen : Nat
  closed : ∀ {a}, Model data a → ¬ Live data a active chosen
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tposOK0 : (List.range' 0 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK8 : (List.range' 8 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK16 : (List.range' 16 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK24 : (List.range' 24 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK32 : (List.range' 32 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK40 : (List.range' 40 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK48 : (List.range' 48 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK56 : (List.range' 56 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK64 : (List.range' 64 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK72 : (List.range' 72 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK80 : (List.range' 80 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK88 : (List.range' 88 8).all posOK = true := by decide +kernel
theorem gposOK0 (i : Nat) (lo : 0 ≤ i) (hi : i < 96) : posOK i = true := by
  by_cases h48 : i < 48
  ·
    by_cases h24 : i < 24
    ·
      by_cases h8 : i < 8
      ·
        exact List.all_eq_true.mp tposOK0 i (List.mem_range'.mpr ⟨i-0,by omega,by omega⟩)
      ·
        by_cases h16 : i < 16
        ·
          exact List.all_eq_true.mp tposOK8 i (List.mem_range'.mpr ⟨i-8,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tposOK16 i (List.mem_range'.mpr ⟨i-16,by omega,by omega⟩)
    ·
      by_cases h32 : i < 32
      ·
        exact List.all_eq_true.mp tposOK24 i (List.mem_range'.mpr ⟨i-24,by omega,by omega⟩)
      ·
        by_cases h40 : i < 40
        ·
          exact List.all_eq_true.mp tposOK32 i (List.mem_range'.mpr ⟨i-32,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tposOK40 i (List.mem_range'.mpr ⟨i-40,by omega,by omega⟩)
  ·
    by_cases h72 : i < 72
    ·
      by_cases h56 : i < 56
      ·
        exact List.all_eq_true.mp tposOK48 i (List.mem_range'.mpr ⟨i-48,by omega,by omega⟩)
      ·
        by_cases h64 : i < 64
        ·
          exact List.all_eq_true.mp tposOK56 i (List.mem_range'.mpr ⟨i-56,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tposOK64 i (List.mem_range'.mpr ⟨i-64,by omega,by omega⟩)
    ·
      by_cases h80 : i < 80
      ·
        exact List.all_eq_true.mp tposOK72 i (List.mem_range'.mpr ⟨i-72,by omega,by omega⟩)
      ·
        by_cases h88 : i < 88
        ·
          exact List.all_eq_true.mp tposOK80 i (List.mem_range'.mpr ⟨i-80,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tposOK88 i (List.mem_range'.mpr ⟨i-88,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tposOK96 : (List.range' 96 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK104 : (List.range' 104 8).all posOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tposOK112 : (List.range' 112 3).all posOK = true := by decide +kernel
theorem gposOK96 (i : Nat) (lo : 96 ≤ i) (hi : i < 115) : posOK i = true := by
  by_cases h104 : i < 104
  ·
    exact List.all_eq_true.mp tposOK96 i (List.mem_range'.mpr ⟨i-96,by omega,by omega⟩)
  ·
    by_cases h112 : i < 112
    ·
      exact List.all_eq_true.mp tposOK104 i (List.mem_range'.mpr ⟨i-104,by omega,by omega⟩)
    ·
      exact List.all_eq_true.mp tposOK112 i (List.mem_range'.mpr ⟨i-112,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
theorem hposOK (i : Nat) (lt : i < 115) : posOK i = true := by
  by_cases h96 : i < 96
  ·
    exact gposOK0 i (by omega) (by omega)
  ·
    exact gposOK96 i (by omega) (by omega)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK0 : (List.range' 0 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK8 : (List.range' 8 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK16 : (List.range' 16 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK24 : (List.range' 24 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK32 : (List.range' 32 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK40 : (List.range' 40 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK48 : (List.range' 48 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK56 : (List.range' 56 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK64 : (List.range' 64 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK72 : (List.range' 72 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK80 : (List.range' 80 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK88 : (List.range' 88 8).all negOK = true := by decide +kernel
theorem gnegOK0 (i : Nat) (lo : 0 ≤ i) (hi : i < 96) : negOK i = true := by
  by_cases h48 : i < 48
  ·
    by_cases h24 : i < 24
    ·
      by_cases h8 : i < 8
      ·
        exact List.all_eq_true.mp tnegOK0 i (List.mem_range'.mpr ⟨i-0,by omega,by omega⟩)
      ·
        by_cases h16 : i < 16
        ·
          exact List.all_eq_true.mp tnegOK8 i (List.mem_range'.mpr ⟨i-8,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK16 i (List.mem_range'.mpr ⟨i-16,by omega,by omega⟩)
    ·
      by_cases h32 : i < 32
      ·
        exact List.all_eq_true.mp tnegOK24 i (List.mem_range'.mpr ⟨i-24,by omega,by omega⟩)
      ·
        by_cases h40 : i < 40
        ·
          exact List.all_eq_true.mp tnegOK32 i (List.mem_range'.mpr ⟨i-32,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK40 i (List.mem_range'.mpr ⟨i-40,by omega,by omega⟩)
  ·
    by_cases h72 : i < 72
    ·
      by_cases h56 : i < 56
      ·
        exact List.all_eq_true.mp tnegOK48 i (List.mem_range'.mpr ⟨i-48,by omega,by omega⟩)
      ·
        by_cases h64 : i < 64
        ·
          exact List.all_eq_true.mp tnegOK56 i (List.mem_range'.mpr ⟨i-56,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK64 i (List.mem_range'.mpr ⟨i-64,by omega,by omega⟩)
    ·
      by_cases h80 : i < 80
      ·
        exact List.all_eq_true.mp tnegOK72 i (List.mem_range'.mpr ⟨i-72,by omega,by omega⟩)
      ·
        by_cases h88 : i < 88
        ·
          exact List.all_eq_true.mp tnegOK80 i (List.mem_range'.mpr ⟨i-80,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK88 i (List.mem_range'.mpr ⟨i-88,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK96 : (List.range' 96 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK104 : (List.range' 104 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK112 : (List.range' 112 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK120 : (List.range' 120 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK128 : (List.range' 128 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK136 : (List.range' 136 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK144 : (List.range' 144 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK152 : (List.range' 152 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK160 : (List.range' 160 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK168 : (List.range' 168 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK176 : (List.range' 176 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK184 : (List.range' 184 8).all negOK = true := by decide +kernel
theorem gnegOK96 (i : Nat) (lo : 96 ≤ i) (hi : i < 192) : negOK i = true := by
  by_cases h144 : i < 144
  ·
    by_cases h120 : i < 120
    ·
      by_cases h104 : i < 104
      ·
        exact List.all_eq_true.mp tnegOK96 i (List.mem_range'.mpr ⟨i-96,by omega,by omega⟩)
      ·
        by_cases h112 : i < 112
        ·
          exact List.all_eq_true.mp tnegOK104 i (List.mem_range'.mpr ⟨i-104,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK112 i (List.mem_range'.mpr ⟨i-112,by omega,by omega⟩)
    ·
      by_cases h128 : i < 128
      ·
        exact List.all_eq_true.mp tnegOK120 i (List.mem_range'.mpr ⟨i-120,by omega,by omega⟩)
      ·
        by_cases h136 : i < 136
        ·
          exact List.all_eq_true.mp tnegOK128 i (List.mem_range'.mpr ⟨i-128,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK136 i (List.mem_range'.mpr ⟨i-136,by omega,by omega⟩)
  ·
    by_cases h168 : i < 168
    ·
      by_cases h152 : i < 152
      ·
        exact List.all_eq_true.mp tnegOK144 i (List.mem_range'.mpr ⟨i-144,by omega,by omega⟩)
      ·
        by_cases h160 : i < 160
        ·
          exact List.all_eq_true.mp tnegOK152 i (List.mem_range'.mpr ⟨i-152,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK160 i (List.mem_range'.mpr ⟨i-160,by omega,by omega⟩)
    ·
      by_cases h176 : i < 176
      ·
        exact List.all_eq_true.mp tnegOK168 i (List.mem_range'.mpr ⟨i-168,by omega,by omega⟩)
      ·
        by_cases h184 : i < 184
        ·
          exact List.all_eq_true.mp tnegOK176 i (List.mem_range'.mpr ⟨i-176,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK184 i (List.mem_range'.mpr ⟨i-184,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK192 : (List.range' 192 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK200 : (List.range' 200 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK208 : (List.range' 208 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK216 : (List.range' 216 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK224 : (List.range' 224 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK232 : (List.range' 232 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK240 : (List.range' 240 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK248 : (List.range' 248 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK256 : (List.range' 256 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK264 : (List.range' 264 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK272 : (List.range' 272 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK280 : (List.range' 280 8).all negOK = true := by decide +kernel
theorem gnegOK192 (i : Nat) (lo : 192 ≤ i) (hi : i < 288) : negOK i = true := by
  by_cases h240 : i < 240
  ·
    by_cases h216 : i < 216
    ·
      by_cases h200 : i < 200
      ·
        exact List.all_eq_true.mp tnegOK192 i (List.mem_range'.mpr ⟨i-192,by omega,by omega⟩)
      ·
        by_cases h208 : i < 208
        ·
          exact List.all_eq_true.mp tnegOK200 i (List.mem_range'.mpr ⟨i-200,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK208 i (List.mem_range'.mpr ⟨i-208,by omega,by omega⟩)
    ·
      by_cases h224 : i < 224
      ·
        exact List.all_eq_true.mp tnegOK216 i (List.mem_range'.mpr ⟨i-216,by omega,by omega⟩)
      ·
        by_cases h232 : i < 232
        ·
          exact List.all_eq_true.mp tnegOK224 i (List.mem_range'.mpr ⟨i-224,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK232 i (List.mem_range'.mpr ⟨i-232,by omega,by omega⟩)
  ·
    by_cases h264 : i < 264
    ·
      by_cases h248 : i < 248
      ·
        exact List.all_eq_true.mp tnegOK240 i (List.mem_range'.mpr ⟨i-240,by omega,by omega⟩)
      ·
        by_cases h256 : i < 256
        ·
          exact List.all_eq_true.mp tnegOK248 i (List.mem_range'.mpr ⟨i-248,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK256 i (List.mem_range'.mpr ⟨i-256,by omega,by omega⟩)
    ·
      by_cases h272 : i < 272
      ·
        exact List.all_eq_true.mp tnegOK264 i (List.mem_range'.mpr ⟨i-264,by omega,by omega⟩)
      ·
        by_cases h280 : i < 280
        ·
          exact List.all_eq_true.mp tnegOK272 i (List.mem_range'.mpr ⟨i-272,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK280 i (List.mem_range'.mpr ⟨i-280,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK288 : (List.range' 288 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK296 : (List.range' 296 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK304 : (List.range' 304 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK312 : (List.range' 312 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK320 : (List.range' 320 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK328 : (List.range' 328 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK336 : (List.range' 336 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK344 : (List.range' 344 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK352 : (List.range' 352 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK360 : (List.range' 360 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK368 : (List.range' 368 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK376 : (List.range' 376 8).all negOK = true := by decide +kernel
theorem gnegOK288 (i : Nat) (lo : 288 ≤ i) (hi : i < 384) : negOK i = true := by
  by_cases h336 : i < 336
  ·
    by_cases h312 : i < 312
    ·
      by_cases h296 : i < 296
      ·
        exact List.all_eq_true.mp tnegOK288 i (List.mem_range'.mpr ⟨i-288,by omega,by omega⟩)
      ·
        by_cases h304 : i < 304
        ·
          exact List.all_eq_true.mp tnegOK296 i (List.mem_range'.mpr ⟨i-296,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK304 i (List.mem_range'.mpr ⟨i-304,by omega,by omega⟩)
    ·
      by_cases h320 : i < 320
      ·
        exact List.all_eq_true.mp tnegOK312 i (List.mem_range'.mpr ⟨i-312,by omega,by omega⟩)
      ·
        by_cases h328 : i < 328
        ·
          exact List.all_eq_true.mp tnegOK320 i (List.mem_range'.mpr ⟨i-320,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK328 i (List.mem_range'.mpr ⟨i-328,by omega,by omega⟩)
  ·
    by_cases h360 : i < 360
    ·
      by_cases h344 : i < 344
      ·
        exact List.all_eq_true.mp tnegOK336 i (List.mem_range'.mpr ⟨i-336,by omega,by omega⟩)
      ·
        by_cases h352 : i < 352
        ·
          exact List.all_eq_true.mp tnegOK344 i (List.mem_range'.mpr ⟨i-344,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK352 i (List.mem_range'.mpr ⟨i-352,by omega,by omega⟩)
    ·
      by_cases h368 : i < 368
      ·
        exact List.all_eq_true.mp tnegOK360 i (List.mem_range'.mpr ⟨i-360,by omega,by omega⟩)
      ·
        by_cases h376 : i < 376
        ·
          exact List.all_eq_true.mp tnegOK368 i (List.mem_range'.mpr ⟨i-368,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK376 i (List.mem_range'.mpr ⟨i-376,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK384 : (List.range' 384 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK392 : (List.range' 392 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK400 : (List.range' 400 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK408 : (List.range' 408 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK416 : (List.range' 416 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK424 : (List.range' 424 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK432 : (List.range' 432 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK440 : (List.range' 440 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK448 : (List.range' 448 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK456 : (List.range' 456 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK464 : (List.range' 464 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK472 : (List.range' 472 8).all negOK = true := by decide +kernel
theorem gnegOK384 (i : Nat) (lo : 384 ≤ i) (hi : i < 480) : negOK i = true := by
  by_cases h432 : i < 432
  ·
    by_cases h408 : i < 408
    ·
      by_cases h392 : i < 392
      ·
        exact List.all_eq_true.mp tnegOK384 i (List.mem_range'.mpr ⟨i-384,by omega,by omega⟩)
      ·
        by_cases h400 : i < 400
        ·
          exact List.all_eq_true.mp tnegOK392 i (List.mem_range'.mpr ⟨i-392,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK400 i (List.mem_range'.mpr ⟨i-400,by omega,by omega⟩)
    ·
      by_cases h416 : i < 416
      ·
        exact List.all_eq_true.mp tnegOK408 i (List.mem_range'.mpr ⟨i-408,by omega,by omega⟩)
      ·
        by_cases h424 : i < 424
        ·
          exact List.all_eq_true.mp tnegOK416 i (List.mem_range'.mpr ⟨i-416,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK424 i (List.mem_range'.mpr ⟨i-424,by omega,by omega⟩)
  ·
    by_cases h456 : i < 456
    ·
      by_cases h440 : i < 440
      ·
        exact List.all_eq_true.mp tnegOK432 i (List.mem_range'.mpr ⟨i-432,by omega,by omega⟩)
      ·
        by_cases h448 : i < 448
        ·
          exact List.all_eq_true.mp tnegOK440 i (List.mem_range'.mpr ⟨i-440,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK448 i (List.mem_range'.mpr ⟨i-448,by omega,by omega⟩)
    ·
      by_cases h464 : i < 464
      ·
        exact List.all_eq_true.mp tnegOK456 i (List.mem_range'.mpr ⟨i-456,by omega,by omega⟩)
      ·
        by_cases h472 : i < 472
        ·
          exact List.all_eq_true.mp tnegOK464 i (List.mem_range'.mpr ⟨i-464,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK472 i (List.mem_range'.mpr ⟨i-472,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tnegOK480 : (List.range' 480 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK488 : (List.range' 488 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK496 : (List.range' 496 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK504 : (List.range' 504 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK512 : (List.range' 512 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK520 : (List.range' 520 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK528 : (List.range' 528 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK536 : (List.range' 536 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK544 : (List.range' 544 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK552 : (List.range' 552 8).all negOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tnegOK560 : (List.range' 560 8).all negOK = true := by decide +kernel
theorem gnegOK480 (i : Nat) (lo : 480 ≤ i) (hi : i < 568) : negOK i = true := by
  by_cases h520 : i < 520
  ·
    by_cases h496 : i < 496
    ·
      by_cases h488 : i < 488
      ·
        exact List.all_eq_true.mp tnegOK480 i (List.mem_range'.mpr ⟨i-480,by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp tnegOK488 i (List.mem_range'.mpr ⟨i-488,by omega,by omega⟩)
    ·
      by_cases h504 : i < 504
      ·
        exact List.all_eq_true.mp tnegOK496 i (List.mem_range'.mpr ⟨i-496,by omega,by omega⟩)
      ·
        by_cases h512 : i < 512
        ·
          exact List.all_eq_true.mp tnegOK504 i (List.mem_range'.mpr ⟨i-504,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK512 i (List.mem_range'.mpr ⟨i-512,by omega,by omega⟩)
  ·
    by_cases h544 : i < 544
    ·
      by_cases h528 : i < 528
      ·
        exact List.all_eq_true.mp tnegOK520 i (List.mem_range'.mpr ⟨i-520,by omega,by omega⟩)
      ·
        by_cases h536 : i < 536
        ·
          exact List.all_eq_true.mp tnegOK528 i (List.mem_range'.mpr ⟨i-528,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK536 i (List.mem_range'.mpr ⟨i-536,by omega,by omega⟩)
    ·
      by_cases h552 : i < 552
      ·
        exact List.all_eq_true.mp tnegOK544 i (List.mem_range'.mpr ⟨i-544,by omega,by omega⟩)
      ·
        by_cases h560 : i < 560
        ·
          exact List.all_eq_true.mp tnegOK552 i (List.mem_range'.mpr ⟨i-552,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tnegOK560 i (List.mem_range'.mpr ⟨i-560,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
theorem hnegOK (i : Nat) (lt : i < 568) : negOK i = true := by
  by_cases h288 : i < 288
  ·
    by_cases h96 : i < 96
    ·
      exact gnegOK0 i (by omega) (by omega)
    ·
      by_cases h192 : i < 192
      ·
        exact gnegOK96 i (by omega) (by omega)
      ·
        exact gnegOK192 i (by omega) (by omega)
  ·
    by_cases h384 : i < 384
    ·
      exact gnegOK288 i (by omega) (by omega)
    ·
      by_cases h480 : i < 480
      ·
        exact gnegOK384 i (by omega) (by omega)
      ·
        exact gnegOK480 i (by omega) (by omega)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tkillOK0 : (List.range' 0 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK8 : (List.range' 8 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK16 : (List.range' 16 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK24 : (List.range' 24 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK32 : (List.range' 32 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK40 : (List.range' 40 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK48 : (List.range' 48 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK56 : (List.range' 56 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK64 : (List.range' 64 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK72 : (List.range' 72 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK80 : (List.range' 80 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK88 : (List.range' 88 8).all killOK = true := by decide +kernel
theorem gkillOK0 (i : Nat) (lo : 0 ≤ i) (hi : i < 96) : killOK i = true := by
  by_cases h48 : i < 48
  ·
    by_cases h24 : i < 24
    ·
      by_cases h8 : i < 8
      ·
        exact List.all_eq_true.mp tkillOK0 i (List.mem_range'.mpr ⟨i-0,by omega,by omega⟩)
      ·
        by_cases h16 : i < 16
        ·
          exact List.all_eq_true.mp tkillOK8 i (List.mem_range'.mpr ⟨i-8,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK16 i (List.mem_range'.mpr ⟨i-16,by omega,by omega⟩)
    ·
      by_cases h32 : i < 32
      ·
        exact List.all_eq_true.mp tkillOK24 i (List.mem_range'.mpr ⟨i-24,by omega,by omega⟩)
      ·
        by_cases h40 : i < 40
        ·
          exact List.all_eq_true.mp tkillOK32 i (List.mem_range'.mpr ⟨i-32,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK40 i (List.mem_range'.mpr ⟨i-40,by omega,by omega⟩)
  ·
    by_cases h72 : i < 72
    ·
      by_cases h56 : i < 56
      ·
        exact List.all_eq_true.mp tkillOK48 i (List.mem_range'.mpr ⟨i-48,by omega,by omega⟩)
      ·
        by_cases h64 : i < 64
        ·
          exact List.all_eq_true.mp tkillOK56 i (List.mem_range'.mpr ⟨i-56,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK64 i (List.mem_range'.mpr ⟨i-64,by omega,by omega⟩)
    ·
      by_cases h80 : i < 80
      ·
        exact List.all_eq_true.mp tkillOK72 i (List.mem_range'.mpr ⟨i-72,by omega,by omega⟩)
      ·
        by_cases h88 : i < 88
        ·
          exact List.all_eq_true.mp tkillOK80 i (List.mem_range'.mpr ⟨i-80,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK88 i (List.mem_range'.mpr ⟨i-88,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tkillOK96 : (List.range' 96 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK104 : (List.range' 104 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK112 : (List.range' 112 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK120 : (List.range' 120 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK128 : (List.range' 128 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK136 : (List.range' 136 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK144 : (List.range' 144 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK152 : (List.range' 152 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK160 : (List.range' 160 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK168 : (List.range' 168 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK176 : (List.range' 176 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK184 : (List.range' 184 8).all killOK = true := by decide +kernel
theorem gkillOK96 (i : Nat) (lo : 96 ≤ i) (hi : i < 192) : killOK i = true := by
  by_cases h144 : i < 144
  ·
    by_cases h120 : i < 120
    ·
      by_cases h104 : i < 104
      ·
        exact List.all_eq_true.mp tkillOK96 i (List.mem_range'.mpr ⟨i-96,by omega,by omega⟩)
      ·
        by_cases h112 : i < 112
        ·
          exact List.all_eq_true.mp tkillOK104 i (List.mem_range'.mpr ⟨i-104,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK112 i (List.mem_range'.mpr ⟨i-112,by omega,by omega⟩)
    ·
      by_cases h128 : i < 128
      ·
        exact List.all_eq_true.mp tkillOK120 i (List.mem_range'.mpr ⟨i-120,by omega,by omega⟩)
      ·
        by_cases h136 : i < 136
        ·
          exact List.all_eq_true.mp tkillOK128 i (List.mem_range'.mpr ⟨i-128,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK136 i (List.mem_range'.mpr ⟨i-136,by omega,by omega⟩)
  ·
    by_cases h168 : i < 168
    ·
      by_cases h152 : i < 152
      ·
        exact List.all_eq_true.mp tkillOK144 i (List.mem_range'.mpr ⟨i-144,by omega,by omega⟩)
      ·
        by_cases h160 : i < 160
        ·
          exact List.all_eq_true.mp tkillOK152 i (List.mem_range'.mpr ⟨i-152,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK160 i (List.mem_range'.mpr ⟨i-160,by omega,by omega⟩)
    ·
      by_cases h176 : i < 176
      ·
        exact List.all_eq_true.mp tkillOK168 i (List.mem_range'.mpr ⟨i-168,by omega,by omega⟩)
      ·
        by_cases h184 : i < 184
        ·
          exact List.all_eq_true.mp tkillOK176 i (List.mem_range'.mpr ⟨i-176,by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp tkillOK184 i (List.mem_range'.mpr ⟨i-184,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
private theorem tkillOK192 : (List.range' 192 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK200 : (List.range' 200 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK208 : (List.range' 208 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK216 : (List.range' 216 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK224 : (List.range' 224 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK232 : (List.range' 232 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK240 : (List.range' 240 8).all killOK = true := by decide +kernel
set_option maxRecDepth 32000 in
private theorem tkillOK248 : (List.range' 248 3).all killOK = true := by decide +kernel
theorem gkillOK192 (i : Nat) (lo : 192 ≤ i) (hi : i < 251) : killOK i = true := by
  by_cases h224 : i < 224
  ·
    by_cases h208 : i < 208
    ·
      by_cases h200 : i < 200
      ·
        exact List.all_eq_true.mp tkillOK192 i (List.mem_range'.mpr ⟨i-192,by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp tkillOK200 i (List.mem_range'.mpr ⟨i-200,by omega,by omega⟩)
    ·
      by_cases h216 : i < 216
      ·
        exact List.all_eq_true.mp tkillOK208 i (List.mem_range'.mpr ⟨i-208,by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp tkillOK216 i (List.mem_range'.mpr ⟨i-216,by omega,by omega⟩)
  ·
    by_cases h240 : i < 240
    ·
      by_cases h232 : i < 232
      ·
        exact List.all_eq_true.mp tkillOK224 i (List.mem_range'.mpr ⟨i-224,by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp tkillOK232 i (List.mem_range'.mpr ⟨i-232,by omega,by omega⟩)
    ·
      by_cases h248 : i < 248
      ·
        exact List.all_eq_true.mp tkillOK240 i (List.mem_range'.mpr ⟨i-240,by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp tkillOK248 i (List.mem_range'.mpr ⟨i-248,by omega,by omega⟩)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
theorem hkillOK (i : Nat) (lt : i < 251) : killOK i = true := by
  by_cases h96 : i < 96
  ·
    exact gkillOK0 i (by omega) (by omega)
  ·
    by_cases h192 : i < 192
    ·
      exact gkillOK96 i (by omega) (by omega)
    ·
      exact gkillOK192 i (by omega) (by omega)
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
theorem witnessed {F} (d : Design F) (hn : Normal F) (no : ¬ Catalogued F) : Model data (assignment table F) := by
  refine choice_model data table charts registered posRule negRule ?_ ?_ ?_ d hn no
  · intro i hi; simpa [posOK] using hposOK i hi
  · exact hnegOK
  · exact hkillOK
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page0 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x7925da878a0fbb else 0x5a798664e93331cd29a2b639a53468d24a7ccc1a494eda4a74ebd827) else (bif i.testBit 5 then 0x4e9d6cd519942f5eada3c5ab55a85ad13ab56a18bb56ad4275af144c else 0x70ad44c56ecf9f4198f9f40ad22570912e63cd0f344488a98386cd99))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x33e60197263 else 0xc587000bf7805d0002e5bb400059b15eb55a94e951a13c04e9b325ca) else (bif i.testBit 5 then 0x93223808c022c4870a0c07ef9ebc76e9cb86ed9ab466c98af5cb55aa else 0x52a132546890a03e78e9c3668c972c54992203c68c14203860010181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary0 : Boundary := ⟨0x2d56bfad7ffe237b93dfaffe9dedbd1bdf3ba77bcb52a03a00000000000000,0x4022101822100482,fun m =>
  check_sound m page0 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page1 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x34859291208e5520934a457210a4ae29188ecba401889c8231 else (bif i.testBit 5 then 0x1c89c66281d0cc60301c930763e1c0cc763b148a49a291009c92271c0a04a29208e05427 else 0x1f1608458178ec7638188a09442188983e1f248c484280f0a03c4913124b66111088cc2b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x55a94e900a2028009f3804d992c04a93223c6 else (bif i.testBit 5 then 0x8b121c28301fbe7af1dba72e1bb66ad003364c582e5ab15aa52a13a6 else 0x4a911a24280f9e3a6c01a3260b962a50992203c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary1 : Boundary := ⟨0x944bf813df6037b93df2ef61c019d1bdb3a8ef7dac0000000000000000000,0x80000000000000012004442101822100482,fun m =>
  check_sound m page1 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page2 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x885952573230612a3a27395831 else (bif i.testBit 5 then 0x2827305d30483f393b293249312929274c293e38272f494d3b375c383b2c6120 else 0x205f3e2b1f1f432c1f2028285c2b4c254c4a2849311e202142491f432b1e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x992e54990023c68a00044 else (bif i.testBit 5 then 0x870a08080fdf3d78ec03a72e1bb600d5a3362c17ae5ab15aa52a13a6 else 0x4a911a1407cf003a70d9a32600162a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary2 : Boundary := ⟨0x9409e897ff6037b93df2ef600e1bc1bdf3a8ef5dac0000000000000000000,0x1000000000000000012004442101822100482,fun m =>
  check_sound m page2 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page3 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0xb6b4b35959593952523033333830305f2729292f292749523e41 else 0x31315d422121303a1e3839552830432d364227433b3142282020491e4c1f2266)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0x39e37db5d33cb1c2fb80b6caeaa679a5923 else 0x8a10207de75c6996175955134913c038d30b289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary3 : Boundary := ⟨0x4063e843df6237b83df8ef61c019d00593a0b9f5bc0000000000000000000,0x80000800000000010804502101822100482,fun m =>
  check_sound m page3 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page4 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1a6d4ea0b2592c948a452 else 0x2412090392391c8e56198ec6633148dc7a301409c90271d8b472412c0a07a2718108aa56) else (bif i.testBit 5 then 0x2b09c603815120aa36198a0763b1e8e090301b9587c421d8ec84481395c623124924843b else 0x140ec6221108a09249250f8821e188a03e2021884aa1f0f88c46430f0c43e242116cc222))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3467cd97263 else 0xc587000bf7ae80b96ed59b15eb55a94e951a13e74d01325ca9322380) else (bif i.testBit 5 then 0x8d1624385060007ef9ebc76e9cb86ed9ab466c988060bd72d58ad529 else 0x509d32548890a03e78e9b3460b960054a13244070d16284060a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary4 : Boundary := ⟨0x4423f843df6237b83df8ef61c019d0a531a83df5bc0000000000000000000,0x80010000000000010804502101822100482,fun m =>
  check_sound m page4 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page5 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xe9740a4591d1444e40 else 0x178c4ba52180c04e2b190e8c62f2b0e4a238148c080301d97c4e63138c8863b249705a28) else (bif i.testBit 5 then 0x23970b4492611caa4c2a97884281c0ec7c2c188ecb83b24880c4411c0f862492508c8631 else 0x1b914862831108841e1087c3e312a18486240f10c5642140904020249083c4c1587ccc22))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x33e6cb931e2 else 0xc380000bf7aedcb768059b002bd6ab529d2a2028009f3a6cc972a447) else (bif i.testBit 5 then 0x8d14044870a0c07ef9ebb74e5c376cd5a3364c40305eb96ac56a94a8 else 0x4e992a3448501f3c74e1b34640172a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary5 : Boundary := ⟨0xc421e8c7ff6237b83df8ef600e1bc1bdf3a8bdd5bc0000000000000000000,0x1000000000000000010804502101822100482,fun m =>
  check_sound m page5 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page6 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xce13c92c5e4362ee14354ee11e64c211eccc539f6ce981f else 0x68e2c2d4cc1db64cc183860a1a6362a333868c5c27cd99b344ead4aa) else (bif i.testBit 5 then 0x5ad18b0569d4aa58c1a2b56bf3347cd15ab56b5f314ead5af76c5427 else 0x56ee1a850d21ad50d0f213d98f213d991a65a8d32b3eacfa24454c1b))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1e8000f3e3b80edd7a73e5c786f01bb6ecd7ab4e8 else 0xcf98065c98f161c17ef5db96ed59b15c056ab529d2014684f9d3664b) else (bif i.testBit 5 then 0x12a4c88f1a2c4010e1407e01f3d78edd386e01b3566c98005eb96ab else 0x54a5426488d1213e78e9c3668c982e58a13244078e182c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary6 : Boundary := ⟨0x2552bfa57ffe237b93dfaffe9dedbd0bdf3b85ef99c2802a00000000000000,0x4004082101822100482,fun m =>
  check_sound m page6 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page7 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2429523c59168591485914820120200784707855148551585710431 else (bif i.testBit 5 then 0x7c5307c560d84c1041e108421083a0883a11c4908c2308c480e83c154660f03a0ec55158481543b else 0x88560ec4d0c422198440f03f0cc660c8340c41e0d0340e038088580fc310d01f0c030098270a82d))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x156a53a54684f9d3664b95264478c022c4 else (bif i.testBit 5 then 0x870a08080fdf3d78edd3970ddb3568cd93160bd7005ab15aa52a13a6 else 0x4a911a24280f9e3a70d9a3260b96284c911203c00d182c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary7 : Boundary := ⟨0x2150bf813df6033993df2bde9de5b50a000aa6f7cac0000000000000000000,0x42000000006005042101822100482,fun m =>
  check_sound m page7 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page8 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x28fa4c8b16459164511443a1044109c401002d0e82a0c0561583d09c320c8320c03b144310c431 else (bif i.testBit 5 then 0xfc571084216030120300c02a0c4490ec3b0ec3b0b0580ec3a0e83a0e85515c6109c2a09c2a12048 else 0xc42c0b04a1244910861184490d03410c340d034198660d01f08022078210882207c220781e07c26))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0xbd76e5bb566c57ad56a53a546800013e74d992e549911e345 else (bif i.testBit 5 then 0x890e14180fdf3d78edd3900e00376cd5a3364c582f5cb562b54a5427 else 0x4c911004280f9e3a70d9a3260b962a50992224078e1a305090e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary8 : Boundary := ⟨0x2150bf813df6016b93df2bde9de5b5030003a6f75ac0000000000000000000,0x50000000006005042101822100482,fun m =>
  check_sound m page8 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page9 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xdcd652595151415533415b3142595f else 0x39423956293230523b524127303c433145333064363b5c305e31313160632929) else (bif i.testBit 5 then 0x385c424334495c274747303c30383b285e28283c2138303c2d28273b2565654a else 0x2c4c2d5e29292d1f201f1f28272c4c231e4c28493126202142491f43341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x6edbb35ead3a3380cd94000 else 0xc98f161c17ef00ba02e5bb566c57ad56a00a74a8d09f3a6cc012e549) else (bif i.testBit 5 then 0x911e345890e1407ef9ebc7601d3970ddb3568cd93160bd6ac56a94a8 else 0x4e9922344840203e78e9c34640172a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary9 : Boundary := ⟨0x110bea17dfe037b93df2bde9dedb500593b26b7dac0000000000000000000,0x800000000006005042101822100482,fun m =>
  check_sound m page9 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page10 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2901645215448 else 0x1104915c400c839104420c0321084909c30108390ec570a83a0c43b0f0560841f0c0310c44108c66) else (bif i.testBit 5 then 0x843c0cc380a83c19842104430ec300b43b124321083c09c2a0786110c34088310b424178420c466 else 0x10c20080310dc240e8440d042078420d0230c03d0c434184220f02419834124270a8221302c07c28))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc98f161 else 0x60bf7aedcb76acd8af58055a8029d2a3427ce9b325ca9322380) else (bif i.testBit 5 then 0x8d1624385040407e01f3c76e9cb86ed9ab466c98b05eb962b54a5427 else 0x992a44601121407ce9c3668c982c54a12223c70d182c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary10 : Boundary := ⟨0x24523f843df6237b83df8bde9de5b50b012ba3df5bc0000000000000000000,0x40000000004805102101822100482,fun m =>
  check_sound m page10 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page11 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xbc5a51393a5240476645293a49313b2f30315e3430 else (bif i.testBit 5 then 0x323d4247375e3d56213a3143305f382d1e30424244305e313c433b2929212843 else 0x5c3c271e2d29292d1e21312c272c432345432842281f202049421e4c341f6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0xa94e951a13c0009d3404c960254990023c6 else (bif i.testBit 5 then 0x8b121c2010603f7cf5e0076e80386ed9ab466c582f5cb562b54a5427 else 0x4c951a24280f803c74e1b32600162a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary11 : Boundary := ⟨0x4123ea47dfe237b83df8bde9dedb500593b239f5bc0000000000000000000,0x800000000004805102101822100482,fun m =>
  check_sound m page11 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page12 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x92605952475b483939323f2827 else 0x274d3042363730346432305d452742363e455d454434282d2d4c2b1f20252422)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xb2baa90289e69648e2 else 0x8607de01d71b69961759551349140f38d30b2891c6143001)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary12 : Boundary := ⟨0x10c87f90fffe077b881e1dee5dedb92bdf39903ac800000000000000000000,0x52004821201822100482,fun m =>
  check_sound m page12 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page13 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd7b88c0592c9488229200aca2532b0e472482d0ec7c332618c8448 else 0x138fc762a2b0a050301d8f85233249346265138c0ae34169347e362c15c5036190ac4e33) else (bif i.testBit 5 then 0x1a0a49a3b240c466571d8dc56281f0d8ac451a114b02f1d8f8ae66138d06c34188f85631 else 0x140f86842240c06866180bc7c271c11450311689c98301a13056281887c4021108943e22))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3bf6ebd39f2e3c37eedbb006b01a8069d0033e6 else 0xcb931e2018705fbd76e5bb566c00af5aad4014e95101427ce9b2e549) else (bif i.testBit 5 then 0x911c0468b121c28301fbd7801d807401c8070ddb3566c803160017ae else 0x58ad52950992a4448501e3a70d993058a93244478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary13 : Boundary := ⟨0x10c87f90fffe077b8ad71dee5ded392bdf398673c800000000000000000000,0x112004821201822100482,fun m =>
  check_sound m page13 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page14 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xed164a241 else 0x2015072611f14874562e90c6058200fc5220210d0ae43188a8422b1d15cac5c1b0e0c864) else (bif i.testBit 5 then 0x150c0ac36199746837108a8424c1e0c46e311a08052241b89c5431148a8585f2c1107c2c else 0x1a0ac5632198d070201089c68381c194442d140c46e2b15924602f249304e4c110a04c1f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x18f161 else 0xc17ef00ba02e000002d80b566c57ad56a53a5468009f3a6cc012e549) else (bif i.testBit 5 then 0x911e3008b121c28301f807cf1db970ddb3568cd93160bc02e5ab15a9 else 0x50992a446890a03e74d9a0064b802c50992203c68c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary14 : Boundary := ⟨0x10c87f90fffe077b89cf1dee5decb92bdf39956b8800000000000000000000,0x212004821201822100482,fun m =>
  check_sound m page14 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page15 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x96525148494948392a3a5755275d61534245 else 0x39325f5f3a21323b3f42204d3c2536423b321f55455d63455861342242662420) else (bif i.testBit 5 then 0x2033575e1f664548561e3842492233344d31223145371e32383f336634314c31 else 0x311e3466343444563d22583f2021241e3d301f3022222224261e26272a1f2d28))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x71e1bc06edbb35ea0003480d19f300 else 0xcb93180c58705fbd76e00b76acd8af5aa53a4028d0013e74d98025ca) else (bif i.testBit 5 then 0x93223c68b121c282fdf3d78edd3970ddb3568cd93160bd72d58ad529 else 0x4e99223448501f0078e80386c01a325cb14244480e18284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary15 : Boundary := ⟨0x20d07f80bdf6077b8bdf1bde9de5b50b012ba77bcb40000000000000000000,0x4000000000a005021201822100482,fun m =>
  check_sound m page15 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page16 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc1e45a59593933303238 else 0x522758285f31523d3847304240303052363a4344652d305c374c2929575f3c5e) else (bif i.testBit 5 then 0x343737273b3630433134455e49303629293036472d426363274463492c454529 else 0x292d2829292d283131272c49272c1e211e284c28242620211f1f1f24341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd3a33e6cb931e2 else 0xc382fde01740000172ddab362bd6ab529d2a33e74d000264b94024c8) else (bif i.testBit 5 then 0x8e0234486021417ef9ebc76e9cb86ed9ab400cd9315eb96ac5601529 else 0x50013a64a011a2427cf1d3668c982e54a12203c70d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary16 : Boundary := ⟨0x907ea0fdfe077b8bdf1bde9dedb500593b273bcb40000000000000000000,0x80000000000a005021201822100482,fun m =>
  check_sound m page16 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page17 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xe9595248475654523a47 else (bif i.testBit 6 then (bif i.testBit 5 then 0x57583d41613b3a32483e30294149563227383d413827454255302c2a2829273d else 0x3144413d4d312f282c272b42333e31433b382d30273d564931314c3431313144) else (bif i.testBit 5 then 0x31493b553b3e3e38663434343b42422b41423b3b34292a2b27423b3b66435461 else 0x2b272b2c2b54612b34342b662b272c2b66312c342c283428281f1f1e211e2326)))) 8 (i%32),fun i => digit ((bif i.testBit 7 then 0x898887860085848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x810000807f7e00007d7c7b7a0079787776007574737271706f6e6d6c6b6a else 0x696867000066656463626100605f5e5d5c5b5a595756550054535251504f4e4d) else (bif i.testBit 5 then 0x4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d else 0x2c2b2928272625242322201f1e1c1b191816001413110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary17 : Boundary := ⟨0x10c05e90fff6077b8bdf0ef65cedbd2bdf3a8680d2c0000000000000000000,0x20012004441201822100482,fun m =>
  check_sound m page17 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page18 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3bc59291587232198d06e5324120ac491d0ec8264138c07232180a87633138d08241 else (bif i.testBit 5 then 0x1c0c0623e210c4623e330f8703d1d90c683d210c4ca3b18928cc3b1f0f88429148d04e2a else 0x158ec9a3d1d89ccc2c158b090381d8d0562b139345027330a0504c1587c401f1008c4a1e))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x5db96c05ab362bd6ab50053a402880a13e74d992e549911e345 else (bif i.testBit 5 then 0x890e1008301f8000f9ebc76e9cb86ed9ab466c98b05e0172d58ad529 else 0x509c0264a8d121407cf1d386cc982c00a93244070d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary18 : Boundary := ⟨0x887e90fdfe077b8bdf0ef65dedbd2b5f3a8034da80000000000000000000,0x400012004441201822100482,fun m =>
  check_sound m page18 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page19 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xecebe759595952 else 0x5251333356303047292949274261553a3a47423e3e494145413b613a3043263e) else (bif i.testBit 5 then 0x3b3036301f413e493b31362843413b61343149314342346634453431342a292a else 0x2c4c6634662d2c2b2b2c3e2b2c2b2b272b3b282828341e211e6623262b1f2214))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcd97263 else 0xc58705fbd76e5bb566c56aa02a53a5440509f3a6cc9728049911c046) else (bif i.testBit 5 then 0x8b121c28301f807cf5e3b74e5c376cd5a3364c582f5cb562b54a5427 else 0x992a446880203e00f1c0068c972c549911e3868c16284070c10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary19 : Boundary := ⟨0x20d07fa0fffe077b8bdf0ef69dedbd0bdf3aa7ffdbc0000080000000000000,0xa004401201822100482,fun m =>
  check_sound m page19 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page20 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x374592912082471095c9033 else 0x1212072301517c4e331d96056551c8a86e3c2a89474322095c4e39110ec6028208a07660) else (bif i.testBit 5 then 0x190ec3e1f2a95c60572f8c0921e209047055268a0503b0f87c4e4d2489c921e14198b027 else 0x2b16cc2491d8ac762d2b1584449178f07c2b12090cc281d8d044221689c7066158c06831))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x69d19c066ca00064 else 0xc78b0e0be02f5db802d80b566c57ad56a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243840208080fdf3c76e9cb86ed9ab466c98b05eb562a5201427 else 0x4c95223448501f3c74e1b3400c982e58a93244480e1a2c5090e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary20 : Boundary := ⟨0x144a3f903efa237a83808dee5ded992bdf3993df5bc0000000000000000000,0x2000000000000000000000010404901201822100482,fun m =>
  check_sound m page20 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page21 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xa7de5168591443a11c2712847 else 0xbc5210030144570a4320c8481485207c550d8510c0400a42411c34120320e82d084320a44010027) else (bif i.testBit 5 then 0x1742d0d02b07c1f0bc40100630782207830078240c4250d8311905f08c4508c630d8620e82c1841f else 0x90380c44d188340c02219434124220b4270d02d0e4380ac2b0f02b0c02f0c0280a03c124271983b))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd3a33e6cb93180 else 0xc58705f0002f5db96ed00b202c57ad56a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f7c01ebc74e5bb66ad19b200c582f5cb562b54a4027 else 0x4a91180448501f3c74e1a0064c002e58a93244070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary21 : Boundary := ⟨0x100a3f147efe237b801c8d6e5dedb92bdf3993df5b80000000000000000000,0x40000000000000000000000010404901201822100482,fun m =>
  check_sound m page21 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page22 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2a21645215448 else 0x1104915c400c839104420c0321084909c30108390ec570a83a0c43b0f0560841f0c0310c44108c66) else (bif i.testBit 5 then 0x843c0cc380a83c19842104430ec300b43b124321083c09c2a0786110c34088310b424178420c466 else 0x10c20080310dc240e8440d042078420d0230c03d0c434184220f02419834124270a8221302c07c28))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc98f161 else 0x60bf7aedcb76acd8af58055a8029d2a3427ce9b325ca9322380) else (bif i.testBit 5 then 0x8d1624385040407e01f3c76e9cb86ed9ab466c98b05eb962b54a5427 else 0x992a44601121407ce9c3668c982c54a12223c70d182c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary22 : Boundary := ⟨0x24523f843df6237b83df8bde9de5b50b012ba3df5bc0000000000000000000,0x40000000008405101201822100482,fun m =>
  check_sound m page22 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page23 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xca5a51393a5240476645293a49313b2f30315e3430 else (bif i.testBit 5 then 0x323d4247375e3d56213a3143305f382d1e30424244305e313c433b2929212843 else 0x5c3c271e2d29292d1e21312c272c432345432842281f202049421e4c341f6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0xa94e951a13c0009d3404c960254990023c6 else (bif i.testBit 5 then 0x8b121c2010603f7cf5e0076e80386ed9ab466c582f5cb562b54a5427 else 0x4c951a24280f803c74e1b32600162a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary23 : Boundary := ⟨0x4123ea47dfe237b83df8bde9dedb500593b239f5bc0000000000000000000,0x800000000008405101201822100482,fun m =>
  check_sound m page23 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page24 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3342b4c98e677098b0792a14379258e6 else (bif i.testBit 5 then 0x8aeddc9b10aabb619a0b0c2e1c30611e13b84c1c3468d1c389b530d8 else 0x70a552b4ed1a3856e1a2b5ead8af50d18a75ea17c3507cf9e42791a6))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x1468009e0274d00026009602500 else (bif i.testBit 5 then 0x93223c68b121c2820203f7cf5e3b74e5c376cd5a3364c582f5cb562b else 0x54a54274c952234280f9d386cc803058a93244070d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary24 : Boundary := ⟨0x14421e947ff6237b83df07be5cedad2bdf338680d2c0000000000000000000,0x20010406041201822100482,fun m =>
  check_sound m page24 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page25 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xf278bc2592c964a451 else (bif i.testBit 5 then 0x289588040240e8742a188c45030249548048138a07a271d8bc7c6621198923b1d8ac563b else 0x180a8cc27210c456301d95068271a12068661e1286228158a0704c1c07c401f1008c4a1e))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x478d16243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c366ad19b262c17ae5ab00005601529509d325 else 0x488d121407cf1d386cd19305cb152800992203868c16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary25 : Boundary := ⟨0x40a3e947dfe237b83df07be5dedad2b5f338034da80000000000000000000,0x400010406041201822100482,fun m =>
  check_sound m page25 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page26 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x19b1790d53b847b3314e7da38b0b533060e1828cce1a31709d5a9 else 0x54b5a3160d15ab5f99a3e629d5ab5eee1a850d0f213d991a6567d114)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x3d000f3beb9038df6d74033cb1c2fbad02caeaa689e6 else 0x9409238a17de01d71b6985d50144d13ce34c2ca207184081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary26 : Boundary := ⟨0x24523fa47ffe237b83df07be9dedad0bdf33a7ffdbc0000080000000000000,0x8406001201822100482,fun m =>
  check_sound m page26 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page27 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x848180595959525151554040483a3a403131 else 0x3a3031553048282827636636663b3b423b5b4563454c66495d66344231424934) else (bif i.testBit 5 then 0x3b313b363634362b2861365d20204a30224c282b34304d361e4966362449272b else 0x3449341f343c1e22211f292b28223b1f1f22282b2a2b271e27272b24282d181c))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1c786fddb766bd5a7467cd97263 else 0xc582fdebb72ddab000057015aad4a74805100000509e0274d992e549) else (bif i.testBit 5 then 0x911e345890e14180fdf3d78ec03a7201c376cd403464c40305eb962b else 0x54a54264a011a24280f9e3a6cd182e58a13244480e18284870a0c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary27 : Boundary := ⟨0xa9d4ffa9fffe077b977b1dee9defb91bdf39abdf5b54600000000000000000,0x4902801122100482,fun m =>
  check_sound m page27 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page28 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x4aa537a974b6512491de244592c964b2592c948a45128948a45228944a2512391c9040 else 0x2391c80402092090492490890411d0e872492090080472090862311f8e48c411c9208a39) else (bif i.testBit 5 then 0x180c0743a1c8e872391d8ec62412f8e474411e8f89042201106033188c460331811c8e30 else 0x1b8c06c38251346c562b0c45029188d8aa2c0f0845056120b46c5c1389c3c28118b03e66))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x7efbf3dfaf3e3bf6ebd39f2e3c37eedbb35ea else 0xd3a33e6cb931e2c382fdebb72ddab362bd6ab529d2a3427ce9b325ca) else (bif i.testBit 5 then 0x911e345890e14180fdf3d00f1dba72e1bb66ad19b262c17ae5ab15aa else 0x5099223448501f3c70d9a305cb1426488901c3460b12203860a10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary28 : Boundary := ⟨0x80805e80bdf6077b877b0ef61c039d00593a03805340000000000000000000,0x80000800000020010804502801122100482,fun m =>
  check_sound m page28 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page29 : Page := ⟨fun i => digit (0xaa525139303141456436361e211e2420471f5c27282c49423b5b) 8 (i%32),fun i => digit (0x19c5ed5a00139460f6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary29 : Boundary := ⟨0x807e80bdf6077b877b0ef61c039d00593a03194b40000000000000000000,0x80000800008000010804502801122100482,fun m =>
  check_sound m page29 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page30 : Page := ⟨fun i => digit (0x121cb3aec6b3e515e455aa78f1f468cfc9930a13b776f0a2) 7 (i%32),fun i => digit (0x359062f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary30 : Boundary := ⟨0xc07f80bdf6077b877b0ef61c039d0a531a83df5b40000000000000000000,0x80010000000000010804502801122100482,fun m =>
  check_sound m page30 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page31 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1c491a4590a417ea408e859148521645914451198511445114448 else 0x12047164401044111c4712449144310e4391243a100400a4300c4311003e0e4410a83a0c0411043a) else (bif i.testBit 5 then 0xe4580f8650d85d0e8401043a1043609c2a1083d0c4570c431108270b43b0c4370c0310a44812036 else 0x1585d0c028128300d8391543609c2a0d84909c2d09c3b0b0550ec420a048150660a02b1301f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x74e7cb8f0dfbb6ecd7ab4e8 else 0xcf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc9526447) else (bif i.testBit 5 then 0x8d14000890e14180fdf3d78edd397001bb66ad193160b962b54a5427 else 0x4c95222427cf1d386cd19305cb1426488901e3860b14244060a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary31 : Boundary := ⟨0x80805e88fdf6077b86730ef600e33c1b5f3a80145800000000000000000000,0x1000000000000400110804502801122100482,fun m =>
  check_sound m page31 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page32 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x1f88f23b16459164521485212039120400ec470e8481003b11c3a else 0x108400fc47110460c4310c8370d83018c3e154420f4661503b0a42b0ac4c0a82d124270ac2807c24)) 10 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b6995d500051349140f38d300289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary32 : Boundary := ⟨0x80805e88fdf6077b856b0ef600e2bc1b5f3a800c1800000000000000000000,0x1000000000000400210804502801122100482,fun m =>
  check_sound m page32 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page33 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x16aec26d759274ec2e2c else 0x589d628b8ee4c9bcf9dc26f1613b8a790d4c31122b84a1020927a61f)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2aa40a279a5024 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary33 : Boundary := ⟨0xc05e80fff6077b877b0ef600e3bc0bdf3a83194b40000000000000000000,0x1000000000008000010804502801122100482,fun m =>
  check_sound m page33 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page34 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x47aa7d949b15ef9e8d5ab32ab563248599932 else 0x63223bb62eddb063058bbccea11e62fe1428b264427682fa162c183b) else (bif i.testBit 5 then 0x832a4ba7554fc274ea131796f0a27479dbb772614c3c8b33c856f0a2 else 0x69864a268d2222cd99a343ec1eb4408519e4691122449d51e46b0fa8))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d39f200000710000070dfbb6ecd603569 else 0xd19f365c98f161c17ef5d0172ddab362bd6ab529d2a34004f9d3664b) else (bif i.testBit 5 then 0x95264478d16243850603f7cf5e3b74e5c376cd5a0066c582f5cb562b else 0x54a54274a911a1407cf1d3868c972c54014244070d182c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary34 : Boundary := ⟨0x20d07f80bdf6077b877b1bde9de7b50b012ba3df5b40000000000000000000,0x40000000004805102801122100482,fun m =>
  check_sound m page34 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page35 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xb2 else 0xaf5a5959393330325237523a31583f414146525e5b3132425c5d5d643942373b) else (bif i.testBit 5 then 0x47303231313a365b27323034343034282d4c30303c552c5e49363629293b2121 else 0x636327491f29292d28452131272c49441f45284c421e20211f421f24341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x0 else 0x182fdebb72dda0166c57ad56a53a546800013e74d9800000972a4c8) else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9c376a01a3364c582f5cb562b54a5427 else 0x4c951a2407cf003a00e1b3260b962a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary35 : Boundary := ⟨0x907ea0fdfe077b877b1bde9defb500593b239f5b40000000000000000000,0x800000000004805102801122100482,fun m =>
  check_sound m page35 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page36 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcde60b25929144ae552391c9249249048440 else 0x199548441198c4ac392c0cc843118904aa312b8c48230209085265328c066301d0ec7430) else (bif i.testBit 5 then 0x25080403b1b878763c180ec661e139203e31140ec78312a8a47028180b450282107cb01f else 0x1689c542d181287026138e04e3c14878761e108ec50281e0944e4911924b66111088cc2b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x37eedbb35ead3a3380cd94064 else 0xc603161c17c05e017405cb76acd8af5aad4a74a88001427ce9b325ca) else (bif i.testBit 5 then 0x93223c68b121c28301fbd78edd3970ddb3568cd93160bd72d58ad529 else 0x50992a446890a03e78e1b3460b962a50992223c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary36 : Boundary := ⟨0x944bf813df6037b977b27be1c038d1bdb338ef7de40000000000000000000,0x80000000000000010406042801122100482,fun m =>
  check_sound m page36 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page37 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1468dd else 0x811e440771d4c9b0c6ed5650993baac1db96ce604262ed4a952a5db8) else (bif i.testBit 5 then 0x60d93a74ec97b284f23de71962c94081bb0beeefb8747d0277109c65 else 0x777cfa8408102094c26a85e78f494ee261f3ebcf495126a6156af322))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x0 else 0xc403080c17ef5d0170000b76acd8af5aad4a74a8d09e0274d992e549) else (bif i.testBit 5 then 0x911e344850603f7cf5e3b74e5c376cd5a3300c803160b96ac56a94a8 else 0x4e992a446890a0007cf1d3868c172c54a12203c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary37 : Boundary := ⟨0x9409e897ff6037b977b27be00e3ac1bdf338ef5de40000000000000000000,0x1000000000000000010406042801122100482,fun m =>
  check_sound m page37 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page38 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcb47ae91d8c45227122c964b2592c964b25929144a25128948a451241048e41 else 0x1d1008e552390092401d90890481d91c80472091c82491e8e48239201208a3a140f0742f) else (bif i.testBit 5 then 0x1e11c72391d89c943d141289a3d1f104ac311817c5029180cc8c5718110662c1b0c06029 else 0x148dcac581c0c44e57188c48266188c05042179046c2d30994842715984cc38158784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8 else 0xcf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a480) else (bif i.testBit 5 then 0x911e345890e14180fdf3d78edd3970ddb3568cd93160bd72c54a5427 else 0x4c952234484f9e3a6cd19305cb15284c911203c70c14244070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary38 : Boundary := ⟨0x88c05e80bdf60673877b17be1c038d1bdb3385000540000000000000000000,0x80000000000024010806022801122100482,fun m =>
  check_sound m page38 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page39 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x11abb464b259 else (bif i.testBit 5 then 0x33148a2592a9547448239689239288e876561d9248e41201849861221188241208cc6657 else 0x229146237248c462301b8c06066260d86c29158a44e271789c562b168ac5e28140784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x2243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c376cd5a3364c582f5c0168058ad529509d325 else 0x488d080407cf1c3668c982e58a9426488901e3868c16284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary39 : Boundary := ⟨0x88c05e80bdf6056b877b17be1c038d1bda3383000340000000000000000000,0x80000000000028010806022801122100482,fun m =>
  check_sound m page39 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page40 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2318d62c8ae2a8c0661645916459164591485214852 else 0x1443a15c57120391545c11c4711c3b10452124491004810858190411043a11c3912042108420f840) else (bif i.testBit 5 then 0xec4011c3a0e84511848114581283c0f4310c84d0c431188310c4370c4360c03b0d836158360c034 else 0xf8300c0300d0360d8270a82709c6318c2c0bc2f0a44d0a0280ac280b4660a0270d04c0ac1f08025))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1c37eedbb35ead3a33e6 else 0xcb931e2c382fdebb72ddab362bd6ab529d2014684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f7c01ebc76e9cb86ed9ab466c582f5cb562b54a5427 else 0x4c951a24280f9e3a70d9a325cb152800991203868c16244070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary40 : Boundary := ⟨0x80847e88fdfe077b867317be1def2d1b5f338030c800000000000000000000,0x400110806022801122100482,fun m =>
  check_sound m page40 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page41 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x70a367d1f68c859148521646614851144521645511c48 else 0x1543a10049124401703a104390e8520ec420e83b12042180391044211c59150490e84411c400e449) else (bif i.testBit 5 then 0xc4310c44d1103c0d031108300f4310c8550dc300c04409c2a0c03815c340c4340ec2c09c5f0c036 else 0xe03e17c2f0c04918c4d0f4280d04c0a42a0a06609c270a02d0e02f0bc270d02b0ac2b0a01f07c1e))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x71e1bf76dd9af569d19f365 else 0xc98f161c17ef5db96ed59b15eb55a94c052a3427809d3664b9526447) else (bif i.testBit 5 then 0x8d1624385040407ef9ebc76e803970ddb3568cd93160bd72c56a9427 else 0x4c95223448501f3c70d9a3260b962a50911203c70c16284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary41 : Boundary := ⟨0x80847a88fdde077b877b17ae19efad1b5f338000c600000000000000000000,0x480010806022801122100482,fun m =>
  check_sound m page41 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page42 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xa268ca20591645914851148551545512048 else (bif i.testBit 6 then (bif i.testBit 5 then 0x12049124401244011c470e8410e8401843a1843111431108410a4410e8380ec360e84509c4509c30 else 0xf8300f03a0ec3a0b4270c4270c43c0c83c124300b0360b0360c4300c4470f83b0c03b0c0360c438) else (bif i.testBit 5 then 0xc44110827108340c0450c0450c4490bc491983410834108420a0280a0290a82d0d02a0d06107c1f else 0x802b0ac2f1982d0bc660d02408c270ac2b0ac2b0bc1e0a0280a0340781e0846608c240ac1f08814)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8d8c8b8a89888786858483 else (bif i.testBit 6 then (bif i.testBit 5 then 0x82000081807f7e7d7c7b7a790078007776757473727100706f6e6d6c6b6a6968 else 0x67666564636261605f5e5d5c5b5a00595857565554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a39383736353433323130002f2e2d2c2b2a else 0x292726002524002322211f1d1c1a1917001513110f0e0d0c0b0a090706040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary42 : Boundary := ⟨0x20d07fa0fffe077b877b17be9defad0bdf33a7ffdf40000080000000000000,0x4806002801122100482,fun m =>
  check_sound m page42 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page43 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x4cf70a259 else (bif i.testBit 6 then (bif i.testBit 5 then 0x241483e5511920b22820170aa2a241083e521a164a428150788a2a1097c921f14160422b else 0x12170841e0f11cba222b08c6221231083e1e1108caa2223078625b24900cc2d0f078865d) else (bif i.testBit 5 then 0x198c86442198ac841f210c4ac361a0a064223313450361a0a8562c2c0903e49160d04828 else 0x33124503a268ac922216888cc2a1f9245866330905646140ac4e3a1a0c0603d1c09c623e)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d7c007b7a00797800777600750074737271706f6e006d6c6b006968 else 0x67666564636261605f005e005d5c5b5a595857565553520051504f004e4c4b4a) else (bif i.testBit 5 then 0x494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a else 0x2928272625242321201f1e1d1c1b1a1918161413110f0e0d0c0b0a0807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary43 : Boundary := ⟨0x10c81f10fffa075b8ef70e005def3c2bdf3a93df5ac0000000000000000000,0x400000000000000000010804501801222100482,fun m =>
  check_sound m page43 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page44 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc659514940394157331f64 else 0x48361e5c4955345d2547564247205c57584247312a221f3939204941285a4731) else (bif i.testBit 5 then 0x311e282a4965554930462c28426443425b391f1f1f434254563f1e1e66621f36 else 0x361f4256492249344d342442234c4d282966221e492b2c24341f2c2266282b27))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3569d19c0660197200 else 0xc78b0e0be02f00ba02e5bb566c57015aad4a74a8d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f1a2c486021417ef9ebc76e9cb86ed9ab466c98b05eb96ab00a94a8 else 0x4e992a4468909f3c74e1b3400c982e58a93244478e1a2c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary44 : Boundary := ⟨0x10087f10fefe077b8eb700705def3d2bdf3a13df5ac0000000000000000000,0x8000000000000000000010804501801222100482,fun m =>
  check_sound m page44 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page45 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x20c58e0981e0656d56554330cc591645916459164320c8521445114851144290a4551004015440 else (bif i.testBit 5 then 0x1002a0a8480e83a1203a0e821084400c431100310c4200e8300e8301703115431154580c0480c048 else 0x15c280a0280a02709c270fc360d8280d03407c2d0ac4c0ac2d0c020084310884c10c1f0786610849))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed5a3262bd72d58ad529509d325 else 0x488d121407ce9b3464c172c54a13244480f1c3460b1200406080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary45 : Boundary := ⟨0x111481f117ffa035b86f70d005def382bdf3993df5ac0000000000000000000,0x400000000000000000010404901801222100482,fun m =>
  check_sound m page45 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page46 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2739ba6d6298761a7b630591485216452148330cc511445114451144320c855104411544110429 else (bif i.testBit 5 then 0xa4470e43911c390e42a0a8410c431104310c421084390c0390c0200c45c0c45c1783011c3011c58 else 0xa0280a0281542709c300d8360fc340d0270b42b0a02b0b44c080210c42210c1e0784307c6612442))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9a3362bd72d58ad529509d325 else 0x488d1214078e1b3464c172c54a13244480f1c3460a0024386080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary46 : Boundary := ⟨0x11008bf117efe037b86b700685def392bdf3913df5ac0000000000000000000,0x8000000000000000000010404901801222100482,fun m =>
  check_sound m page46 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page47 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2a0a7aa51485216451 else 0x144511204815c3a0e8480a0281004909c3a0ec5e0c0300c8400c4320c0300d83110c2d0c42709c31) else (bif i.testBit 5 then 0xec420d82d0a430124310b43b10c3c0c4300ec42108341143b108490d02a0b442184490d0660b42c else 0xd0340d0660ac2b1982d130660a0430a02b1242b0ac4207c200881e084220881f0881e0781f09019))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcd97263 else 0xc58705fbd76e5bb566c00ad56a53a5440509f3a6cc9728049911e345) else (bif i.testBit 5 then 0x88021c28301fbe7af1dba72e1bb66ad19b262c17ae00b562b54a5427 else 0x4c952234280f9e0074e003460b962a50992224078e1a2c5080c10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary47 : Boundary := ⟨0x13158bfb17ffe037b86f72bdeddef352bdf3bb3df5ac8000000000000000000,0x405101801222100482,fun m =>
  check_sound m page47 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page48 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x1268c8c721d607725dbb90ee13c950a2cac4c18b6 else 0x52a5936689e2b06109c274f172af7ce14455f85465693159f4095222)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x36035d00cf2c70beeb6caeaa689e6940 else 0x9238a181e75c6da6585d65544d240f38d30b2891c6143001)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary48 : Boundary := ⟨0x10c87f90fffe077b883617be5def2d2bdf33903ac800000000000000000000,0x50806021801222100482,fun m =>
  check_sound m page48 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page49 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xe1a5dd975cc01645a1485216852 else (bif i.testBit 6 then (bif i.testBit 5 then 0x1643a0e8590e4210c8320cc3b090300c8421485314852118580cc58104301003b0c4421703817442 else 0x1043d1083b16832080470f8430cc3a16c5e1582213033170370c032160470d0660ec4c0d85811831) else (bif i.testBit 5 then 0xf05811831124310cc3e0dc560c43410c310d8340c0320c43e0c420084290a4371985f160460dc3d else 0xd02209c34080220c434080211242b084300884c0a0290a82b09c490ac2f0ac4c09c2f088280981f)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8a8988878685 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84838281807f7e7d7c7b7a787776757473007271706f6e6d6c6b6a6900680067 else 0x6600656463626160005f5e5d5c5b5a59585756555453525100504f004e4d004c) else (bif i.testBit 5 then 0x4b4a004948474645444341403f3d3c3b3a393837363534333231302f2e002d2c else 0x2b29272625242221201f1e1c1a18161514131211100f0d0c0b0a080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary49 : Boundary := ⟨0x10c87f90fffe077b8ce717be5dee2d2bdf33956b8800000000000000000000,0x210806021801222100482,fun m =>
  check_sound m page49 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page50 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x7629ba60e02f45916459164591444812052148560a82a120291002811c2b else 0xe841150320ec400e83310856124550f45a158661502016c530a0550a439124330ac2d09c410ac3e) else (bif i.testBit 5 then 0x802b084560ac42198570882c0902b158270842a0cc2f158200843b080290e03815c220a05f1604d else 0x1942715c490c8330ac570ec420c0340bc3b0f8450f8280f8340c04509c380d04c0c038088310941f))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1dfb75e9cf971e1bf76dd9af569d19b2e4 else 0xc78b0e0bf7aedcb602d00b360000af5aad4a74a8d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ab54a5427 else 0x4c95223448501f3c74e1a3260b962a4c911203c68c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary50 : Boundary := ⟨0x10c87f90fffe077b8ad717be5ded2d2bdf33935b4800000000000000000000,0x410806021801222100482,fun m =>
  check_sound m page50 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page51 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xc757ab35ab3552a752c5d88b259 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2c944b2592c964b25228944a24829148a4512911c8e411d124ae4023954aa3a249007640 else 0x241089048238c07447208e492472092492331e0e4803a1d1208a3a20920823c23990823b) else (bif i.testBit 5 then 0x1c8e476421d900944d0f084823d1f1047441140a05223218c066461f10c582c2f8c06c30 else 0x181703e1f140e0b0381c1603c2f188c4623113078421e1095846251887c60281b0b44e66)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8b8a else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d004c4b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a3938363534333231302f2d2c2b2928 else 0x27262524232221201f1e1c1b1a18171614131211100f0d0b0a08070605040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary51 : Boundary := ⟨0x101009e813df6037b86f727be1c030d0059330680d6c0000000000000000000,0x80000800000020010406041801222100482,fun m =>
  check_sound m page51 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page52 : Page := ⟨fun i => digit (0x37059208783e47288e47227148a44e2f1417c98262b0c460361d9248461) 9 (i%32),fun i => digit (0x19c5ed5052728c1ee6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary52 : Boundary := ⟨0x1409e813df6037b86f727be1c030d094b318680d6c0000000000000000000,0x80020000000020010406041801222100482,fun m =>
  check_sound m page52 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page53 : Page := ⟨fun i => digit (0x5ebd7183074eae5daca142d4e9d6bb77264c285530ab) 7 (i%32),fun i => digit (0x62f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary53 : Boundary := ⟨0x1409e817ff6037b86f727be18c7290bdf338680d6c0000000000000000000,0x40000000000000020010406041801222100482,fun m =>
  check_sound m page53 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page54 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x20e9ca711986619859164590cc330cc320c8321605815c5715455 else 0x12041104490c442104420c01f0c03c0783c0ec310ec4810c480e0301304d0ec1f0803c0942309c2f)) 10 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b69961759551349140f38d30b289207143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary54 : Boundary := ⟨0x10108be813df6033986f727be5de72d0a00028034ce80000000000000000000,0x42000400010406041801222100482,fun m =>
  check_sound m page54 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page55 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2a49ea0b9da6c9ae6a9f859164591985916459 else (bif i.testBit 6 then (bif i.testBit 5 then 0x1983a1445116452148521643011c41148571203914832124400cc4711c3b15856100470c84910048 else 0xc8481043915c410e8470d03b0ec3a0f847194420f8400c0391043d130491543a114460f82710032) else (bif i.testBit 5 then 0xc8411203d0c4321802d10c490c0310ec310dc480c04216c66108420d8560c4310e8340e8490c042 else 0xe030160380c05b1982a0d03c0c43c0d02c198270a8270a8431202c0b04a1301f07c1f0801e08c26)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8e8d8c8b8a8988 else (bif i.testBit 6 then (bif i.testBit 5 then 0x87868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f005e5d5c5b005a595857565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434200413f3e3d3c3a393837363534333231302f2e2c2b2a2827 else 0x26252400232221201f1e1c1b1918171615141312110f0d0c0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary55 : Boundary := ⟨0x10108be813df6016b86f727be5de72d03000380345e80000000000000000000,0x50000400010406041801222100482,fun m =>
  check_sound m page55 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page56 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x60a92606241958403cc5a54 else 0x62d8fb0858cf3486a58b150b1c3898b3165cb291a692c14aa76a1e27)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2cac0a80a689e6964 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary56 : Boundary := ⟨0x100be817dfe037b86f727be1def2d094b318034de80000000000000000000,0x20000000400010406041801222100482,fun m =>
  check_sound m page56 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page57 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x36630de3084ede1e52c5d9f4ed98a860f18364ee183460b58b4 else 0xccd1db454a552d85996af56ad7c956ad3ab68a14663e7d59e4891114)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0xf0003beb9038df6d74cf2c70bc0badb2baa9a279a5 else 0x9238a181f78075c6c065801755449140e30b289206144081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary57 : Boundary := ⟨0x2150bfa17ffe037b86f727be9def2d0bdf33a7ffdec0000080000000000000,0x8406001801222100482,fun m =>
  check_sound m page57 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page58 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x39fcee6964b259 else (bif i.testBit 6 then (bif i.testBit 5 then 0x28944a256190c86430180d0542a2989c9258208d054531e09c923b1810460311a0c44831 else 0x3310c603c21878cc4a1a0d076571d8ec6234248d84e49330f05229330f08427139305066) else (bif i.testBit 5 then 0x168a0684a13930cc342510c5a2d140b4682b138ac56281a0ac563c158ac4e2d140f0502b else 0x140ec502b268ec3e1f100ac3e1f100ac4825330904a660f0d03c34110882a180e06c3619)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x858483 else (bif i.testBit 6 then (bif i.testBit 5 then 0x8281807f7e7d7c7b7a7978777674737271706f6e006d6c6b6a69686700660065 else 0x64630062610000605f5e5d5c5b5a595857560000555453005251504f004e00) else (bif i.testBit 5 then 0x4d4c4b4a48000047464544434241403f3e3d3c3a3938373635343231302f2d2b else 0x29282624232221201f1e1d1c1b1a191716151312100f0d0c0a08070600040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary58 : Boundary := ⟨0x2d56bfad7ffe237bd5efaffe9deebd57beb7a77bcd52a03a00000000000000,0x4022101442100482,fun m =>
  check_sound m page58 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page59 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x34a59291208e5520930a458210a4b029188ecba401889c8231 else (bif i.testBit 5 then 0x1c89c66281d0cc60301c934763f1b8cc763b148a498291009c92271b8a04c29208dc5427 else 0x1f95c8457170ec7637188a09442188943e1f248c484280f0a03c4912924b66111088cc2b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x55a94e900a2028009f3804d992c04a93223c6 else (bif i.testBit 5 then 0x8b121c28301fbe7af1dba72e1bb66ad003364c582e5ab15aa52a13a6 else 0x4a911a24280f9e3a6c01a3260b962a50992203c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary59 : Boundary := ⟨0x944bf813df6037b95ef2ef61c029d17bab68ef7dcc0000000000000000000,0x80000000000000012004442101442100482,fun m =>
  check_sound m page59 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page60 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x895951573230612a3a27395731 else (bif i.testBit 5 then 0x2827305d30483e393b29324931292927293f4d37272e4c3b49385c372c613b20 else 0x205e2b3f1f1f432c1f2028285c2b4d254d4a2849311e202142491f432b1e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x992e54990023c68a00044 else (bif i.testBit 5 then 0x870a08080fdf3d78ec03a72e1bb66ad003362c17ae5ab15aa52a13a6 else 0x4a91121407cf003a70d9a32600162a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary60 : Boundary := ⟨0x9409e897ff6037b95ef2ef600e2bc17beb68ef5dcc0000000000000000000,0x1000000000000000012004442101442100482,fun m =>
  check_sound m page60 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page61 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xb559525541394233 else 0x4139383a3b4a484c2a49294928562d5d5e4c2e292a552157573030305e3d563d) else (bif i.testBit 5 then 0x482328373637563b2742555528282830314a333b42412d2e2d36422837493b42 else 0x27272c1f20284931202143231f4a1e1f1f3124282531241e1f1e5b612222662b))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x19f365c8031e2 else 0x18705fbc02e80b96ed59b002b80015aad4a74a88001427ce9b32580) else (bif i.testBit 5 then 0x95263c68b121c280fdf3d78edd397001bb66ad19b262c17ae5ab15aa else 0x50992a446890a03e78e9b3464c162a50992224078d16244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary61 : Boundary := ⟨0xc463f843df6237bc5ef8ef61c029d17bab68bdf59c0000000000000000000,0x80000000000000010804502101442100482,fun m =>
  check_sound m page61 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page62 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x43744a259 else 0x2414492401c8c46430320c0745e148e86e47210f4c227318fc823b150b46230248b4aa2c) else (bif i.testBit 5 then 0x18930a8562b8f876431b0dc562c1b0d8845e1d89c545c158a452492e908582e141284e4c else 0x2510c5849140c45028141705654309083e200f8a056431189040210f8783e2415878cc22))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x31e2 else 0xc382fdebb72dda0166c00af5aad4014e95101427ce9b2e549911e345) else (bif i.testBit 5 then 0x88021c200020c07ef9e0076e9c8070ddb3568cd93160bd72d5601480 else 0x509c026488d1203e78e9c3668c982e54992203c70d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary62 : Boundary := ⟨0xc421e8c7ff6237bc5ef8ef600e2bc17beb68bdd59c0000000000000000000,0x1000000000000000010804502101442100482,fun m =>
  check_sound m page62 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page63 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd3d7d9595959 else 0x5151525755554747474141413333333131314242424230303031424d3e3c3e30) else (bif i.testBit 5 then 0x313f3b3b3b3a30306649493c493b3b363434343b346361313066663466363434 else 0x3b272a2b27292a2c27412b272b2b2b2b312828272d432d2d281e211e2123241f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x197263 else 0xc58705fbd76e5bb566c57ad56a53a54684f9c026cc972800093223c6) else (bif i.testBit 5 then 0x8b121c28301fbe00f5e0076e9cb86ed9ab466c98b05eb96ac56a94a8 else 0x4e992a44689080407cf1c3664c172c50991203c70d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary63 : Boundary := ⟨0x21409ea17ff6037b95ef0dee9ceeb947beb5858095c0000000000000000000,0x20006004882101442100482,fun m =>
  check_sound m page63 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page64 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x93098bf else (bif i.testBit 5 then 0x84cd83160c583e6cf9dbc84a33349929dc9792334992d9dbb4e9d3aa else 0x50d25345ab56a85b9943cccad5ab4eb53ad50a15ab9a7cf9f40791a4))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x10e100 else (bif i.testBit 5 then 0x10603f7cf5e3b74e5c006ed80350001a3364c582f5cb562b54a5427 else 0x4c9402446890a03e78e80386cd192e58a13244070c16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary64 : Boundary := ⟨0x110bea17dfe037b95ef0dee9deeb9473eb5802c9d80000000000000000000,0x400006004882101442100482,fun m =>
  check_sound m page64 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page65 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xda523a394849474042334331 else 0x613c315741443a3b33565728293c315c3a56662a2730365d362733663b3a303c) else (bif i.testBit 5 then 0x3830302d3749333b3b3031292930312d3c342b423434273b342c3b30663c342a else 0x2b34612b413d343b662d2c6634493144302b2d2b4c432d28281e211e2123241f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1af569d0033e6cb931e2 else 0x3080c002fdebb7005bb566c57ad54054a74a8d0013e7009b32580) else (bif i.testBit 5 then 0x95263c68b121c28301fbe7af1d8074e5c376cd59b262c17ae5a0162b else 0x54a54264a911a24280f9e3a70d9a3058a93244478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary65 : Boundary := ⟨0x24421ea47ff6237bc5ef07be9ceead47beb7858095c0000000000000000000,0x20004806082101442100482,fun m =>
  check_sound m page65 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page66 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xeb164a2412015082411c8c462661f108862a151249248218c062422b89c4e41 else 0x240cc8434150e86e48180c06230150e8ae27180c4603e1e10c7c271816070301e0f47628) else (bif i.testBit 5 then 0x180a8603c188f84e2a1e0f0843b140f84e2a1d8b0aa3b248a4783b160d09229149287627 else 0x1d8d092662609c92341e1286866260ac5628330a0cc2b158a0562b1407c3e1f100784624))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1efd79f1dc000edd7a00e600072e3c000001bf76d01b35ea else 0xd3a33e6cb90063c58705fbd76e5bb566c57ad56a53a5440509f3a6cb) else (bif i.testBit 5 then 0x95264478b121c2820203f7cf5e3b74e1bb66ad19b260bd72d58015aa else 0x52a13a64a8d1214000f9e3a70d993058a94264478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary66 : Boundary := ⟨0x4123ea47dfe237bc5ef07be9deead473eb7802c9d80000000000000000000,0x400004806082101442100482,fun m =>
  check_sound m page66 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page67 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2941645110440 else 0xe8480f42017430160250e4580c456158331083b0e458154300e8340ec420ec481203a0ec230c431) else (bif i.testBit 5 then 0xc41f07c3b0c0220c0301541e108311605a0a4290c45b184421544409c4215c5708844108570e825 else 0x9466198560c0370c0220dc3b0d03b0d03c0d0420d83c0f02209c2a0c43b0ac660b0300b42b09c28))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc98f161 else 0xc002fde017405cb602d00b360057ad54054a74a8d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f1a2c4870a0bf00f5e3b00e9cb86ed9ab466c982f5cb562b54a5427 else 0x4c94024468909f3c74e1b3464b962a00a13244478e1a305080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary67 : Boundary := ⟨0x2150bfa03efa034015ed2bde9deeb547bea3a6f7dcc0000000000000000000,0x10000000000000000000000000006005042101442100482,fun m =>
  check_sound m page67 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page68 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd6374c0512c91c8228200b0a21f2a878aa313015c8228 else 0x21898ba561a108a259170783c5c2a8808c3312970704a189043c1e189588e470f17c8631) else (bif i.testBit 5 then 0x1288068220f8c4ba422110c6e22158e46e30331988447238d06c221d0a454220f8d8c634 else 0x2e10c5626260c06229158783c4a1e0c0562d2391c56281e0a03e2d1589c502d2109ccc3b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x39f2e3c37eedbb35ead3a00670003365 else 0xc98f161c17ef5db96ed59af5aa80a94e951a13e74d98025ca) else (bif i.testBit 5 then 0x93223c6890e1418001fbd78edd3970ddb3568cd93160bd72d56a94a8 else 0x4e012a4008d1214078e1b3464c172c54a13244070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary68 : Boundary := ⟨0x21501f217ffa001a15ef2bda9deeb547beb3a6f7d4c0000000000000000000,0x200000000000000000000000000006005042101442100482,fun m =>
  check_sound m page68 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page69 : Page := ⟨fun i => digit (0x30bac0f24aa60b5dd67ac93b052d172b56a18c2867d124) 7 (i%32),fun i => digit (0x19062f6ad2728c1ee6b00a49cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary69 : Boundary := ⟨0x24523fa47ffe237bc02e8bde9deeb547beb3a01e5800000000000000000000,0x44805102101442100482,fun m =>
  check_sound m page69 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page70 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d45c964b4512c8c866341914ca43a2c18076412a9589241 else 0x32108c23c188c4622a2512474331810888291e12878481a1107a552e8c4742a2b95c602a) else (bif i.testBit 5 then 0x19174783018130683c1d8b066551b8dc7a313315478552b11076341a1308837148ac5649 else 0x188f0562b250a45030150b49430168b0582d1a09c56271689c5a28140ac402111088481f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d39f2e3c37eedbb35ead2034670003365 else 0x190063c58705f017aedcb76acd8af5aad4a74a8d0013e74d992e549) else (bif i.testBit 5 then 0x90023c68b121c28301fbe7af1dba72e1bb66a01a3364018b05eb96ac else 0x54a542700992a4448501e3a70d193058a93244078d16244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary70 : Boundary := ⟨0x24523fa47ffe237bc56b8bde9deeb547beb3a35b4800000000000000000000,0x84805102101442100482,fun m =>
  check_sound m page70 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page71 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xa58de168591443911c301343614827184410a461 else 0x1042a148571904110c2b15c32084430ec2111c33080210cc1f0ec5c1704c1303408c490803312820) else (bif i.testBit 5 then 0xc81f0b0540dc560dc210c84a08c3308843128340d0550d05d15843088230ec28080220a82b0a42a else 0x88560f03c0f0210b02d0ac230ac280b4210ac2c07c2d0ac5d07c280a02d0d02309c361083010c31))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x37eedbb35ead3a33e60197200 else 0xc78b0800182fdebb72ddab362bd6ab529d2a3427809d3664b9524048) else (bif i.testBit 5 then 0x8f1a2c40000043840203f7cf403c76e9cb86ed9a3364c582f5cb562b else 0x54a54274c911a2407cf1d386cc982c54a13244070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary71 : Boundary := ⟨0x24523fa47ffe237bc4e78bde9dee3547beb3a2d75800000000000000000000,0x104805102101442100482,fun m =>
  check_sound m page71 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page72 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x93605952475b483939323e2827 else 0x274c30423830366532345d4630423627465d3f4434462d2d282b4d1f20252422)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xb2baa90289e69648e2 else 0x8607de75c01b69961759551349140f38d30b2881c6143001)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary72 : Boundary := ⟨0x10c87f90fffe077b882e1dee5deeb927beb5903ac800000000000000000000,0x52004821201442100482,fun m =>
  check_sound m page72 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page73 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x71ec0b26029164524115900a6511c958725a1d920663f31908904d else 0x1f09c5456140a0763b180a46649260fcc82718960682d260f860572c0a06c32158ec6636) else (bif i.testBit 5 then 0x1493076481a0ccb03f1c0c4503f1b1585657170ec7c58230d08c271a0d86866140fc6842 else 0x188fc5631180d0cc48138dc8c30170fc622d140c06827268ac9a311407c4021108943e22))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3bf6ebd39f2e3c37eedbb0000d7ab48001a33e6 else 0xcb93180c58705fbd76e5bb564058af5aa80a94e900a3427ce992e549) else (bif i.testBit 5 then 0x90023c68b121c28301f3d00f1dba00e5c3700d803466019315eb96ac else 0x56015294e992a4448501e3a70d193058a93244078d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary73 : Boundary := ⟨0x10c87f90fffe077b8ce71dee5dee3927beb58673c800000000000000000000,0x112004821201442100482,fun m =>
  check_sound m page73 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page74 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xed964a241 else 0x2015072611f94874562e90c6058200f85220210d0ae43188a8422b1d160ac5c1b0dcca65) else (bif i.testBit 5 then 0x150c0ac36199746838108a8424d1e0c470311a08052241c09c5431148a8585e2b9107e2c else 0x1a0ac5632198d06e201089c68371c190442d140c46e2b15924602e249344e4d110a04a1f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x18f161 else 0xc17ef00ba02e000002d80b566c57ad56a53a5468009f3a6cc012e549) else (bif i.testBit 5 then 0x911e3008b121c28301f807cf1db970ddb3568cd93160bc02e5ab15a9 else 0x50992a446890a03e74d9a0064b802c50992203c68c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary74 : Boundary := ⟨0x10c87f90fffe077b89cf1dee5decb927beb5935b4800000000000000000000,0x412004821201442100482,fun m =>
  check_sound m page74 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page75 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x9495525951524855494842495f443a3060393b3449314229423a30462e else 0x46303a313730272a30643b2c27423d5e2e464428362861632d3727342b1f2224)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0x3cefae78df6d74cc0cb1c00beeb6caeaa680279a5 else 0x9238a181f79d71b6985d65544d244f38d30b2891c6103081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary75 : Boundary := ⟨0x20d07fa0fffe077b882e1bde9deeb547beb3a03ac800000000000000000000,0x4a005021201442100482,fun m =>
  check_sound m page75 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page76 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xbe6c9b1 else (bif i.testBit 6 then (bif i.testBit 5 then 0xa7059148521445211c47120290842107c2b07c250c8320a0540cc330a85b11c5a088521205509c57 else 0x198551546017040134530ac320e841100491684209c2d0a0340fc4210440160490b8560b86616049) else (bif i.testBit 5 then 0xe84307c5b0a02b178200cc4d0985c0882b0ac20084210c83a0fc5d084340885d1583f1603b17436 else 0xd0290a8221583f09c380d82b0982b0a03b0843807c2d0ac3f07c580a02d0d02609c361083011831)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x8281807f7e7d7c7b7a797877767473727170006f6e6d006c6b6a6968006700 else 0x6600650064636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434241403f3e3d3c3b3a39383736353432312f2e2d2c2b2a2928 else 0x27262524232221201f1d1c1b1a1918171514131211100e0d0c0a080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary76 : Boundary := ⟨0x20d07fa0fffe077b8ce71bde9dee3547beb3a673c800000000000000000000,0x10a005021201442100482,fun m =>
  check_sound m page76 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page77 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2996ccc22fc591645a168521445916440 else (bif i.testBit 6 then (bif i.testBit 5 then 0x11c330cc42124320c83b100521483f104611585518431168610e8311043a0e04315c4215c3c10842 else 0xf0331082911c3b1243a0e83115c3a0e02b1343d134300c037120370c0311983b0c0300f03d0c049) else (bif i.testBit 5 then 0xd8340f03d0c83f0dc3710c440d0340c43109c2a0cc340c4310a4290a86618c3d0b056110310d034 else 0x9c2d0a42b0ac490c4380ac2b0ac2a0b44d0c02d0b02809c2b09c2d124280a04d08021088220901f)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8c8b8a898887868584 else (bif i.testBit 6 then (bif i.testBit 5 then 0x838281807f7e7d7c7b7a797877007675007400737271706f6e00006d6c6b6a69 else 0x6867666564636261605f5e5d005c5b5a59585756550054535251504f4e4d4c4b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a3938373635343332302f002e2d2c else 0x2a2928272625232221201e1c1b1a181716151312100f0e0c0a09080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary77 : Boundary := ⟨0x20d07fa0fffe077b89cf1bde9decb547beb3a35b4800000000000000000000,0x40a005021201442100482,fun m =>
  check_sound m page77 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page78 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xea595248475654523a47 else (bif i.testBit 6 then (bif i.testBit 5 then 0x58573d41613b3a32483e30294149563227373d413727464255302c2a2829273d else 0x3144413d4c312e282c272b42333f31433b372d30273d564931314d3431313144) else (bif i.testBit 5 then 0x31493b553b3f3f37663434343b42422b41423b3b34292a2b27423b3b66435461 else 0x2b272b2c2b54612b34342b662b272c2b66312c342c283428281f1f1e211e2325)))) 8 (i%32),fun i => digit ((bif i.testBit 7 then 0x898887860085848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x810000807f7e00007d7c7b7a0079787776007574737271706f6e6d6c6b6a else 0x696867000066656463626100605f5e5d5c5b5a595756550054535251504f4e4d) else (bif i.testBit 5 then 0x4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d else 0x2c2b2928272625242322201f1e1c1b191816001413110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary78 : Boundary := ⟨0x10c05e90fff6077b8def0ef65ceebd27beb68680d4c0000000000000000000,0x20012004441201442100482,fun m =>
  check_sound m page78 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page79 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3be59291587232198d0705324120ac491d0ec8265138c07232180a87633138d08241 else (bif i.testBit 5 then 0x1b8c0623e210c4623e1f9986e3d1d90c683d18908c83b18928cc3b1f1087e29148d04e2a else 0x159307a3b1d89ccc2c158b06e3b1a120562b139304e66140a0502b2687c401f1008c4a1e))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x5db96c05ab362bd6ab50053a402880a13e74d992e549911e345 else (bif i.testBit 5 then 0x890e1008301f807c01ebc76e9cb86ed9ab466c98b000bd72d58ad529 else 0x50013a64a8d121407cf1d386cc982c00a13244070c16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary79 : Boundary := ⟨0x887e90fdfe077b8def0ef65deebd273eb68034dc80000000000000000000,0x400012004441201442100482,fun m =>
  check_sound m page79 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page80 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x57 else (bif i.testBit 5 then 0xad0594684c58b082c20cd7ce9f317eed84c76c184977264bb6cd30b1 else 0x69858e668d333468a552c4ea552c4ead5ab56ad5a7589d62850790a4))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x0 else (bif i.testBit 5 then 0x101f807cf5e3b74e400070ddb3568cd90062c17ae5ab15aa52a13a6 else 0x4a911a24280f9e3a70d803464c002e54a13224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary80 : Boundary := ⟨0x20c05ea0fff603398def0ef69ceebd47be9685000540000000000000000000,0x2100a004481201442100482,fun m =>
  check_sound m page80 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page81 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x48b959432acca4a9acc98b34eca0e66309830 else (bif i.testBit 5 then 0x4ea614650eb33f5a9d83a54c63bb60fec2a60ea0ca92eddd550ed842 else 0x87530ab829e13b769d5e686eea6156ada347aaf3286311a2c5a790a3))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x2a53014a8d0013e74d992c0009526447 else (bif i.testBit 5 then 0x8d1624385040407ef9ebc76e9cb86ed803568cd93160bd72d58ad529 else 0x509d325488d121407ce9c3668c982e58a13244078e182c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary81 : Boundary := ⟨0x20c05ea0fff6056b8def0ef69ceebd47beb6818001c0000000000000000000,0x2800a004481201442100482,fun m =>
  check_sound m page81 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page82 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x777c052 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2c900a2312b8dc64302c91c683a1c8c8a6492c8fc62482b920b8541d8cc603a2a9046640 else 0x210dc7c64181208430181506c2a180ec84331f0d068271a10492311d8c4aa3e140c4623e) else (bif i.testBit 5 then 0x150c0cc34260d8923d248d8863d140f890662498c983b2118c943b1389c4e27148a8503b else 0x148a8503b160b05828168d0502d1a0ac562b139984e66140a0562b2687c3e1f100784624)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x82 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d7c7b7a000079787776750074737271007000006f6e6d6c6b6a6968 else 0x6766650064636261605f5e5d5c5b5a5958575554535251504f4e4d004c4b4a00) else (bif i.testBit 5 then 0x4948004700464544434241403f3e3d3c3b3a3938373635343231302f2e2d2c2b else 0x2a2928272625242221201e1d1c1b1a191716141312100e0c0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary82 : Boundary := ⟨0x907ea0fdfe077b8def0ef69deebd473eb6802c9d80000000000000000000,0x40000a004481201442100482,fun m =>
  check_sound m page82 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page83 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x9e9c9b595252513a3a3232323430 else 0x29472a48603b586148344929302d3b5d275c2c3c274c4a281f20232422314243)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0x2db2baa9a279a5922 else 0x8607de75c6da6585d65544d245000f34030a248180103081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary83 : Boundary := ⟨0x144a3f947ffe237bc02e8dee5deeb927beb5901e5800000000000000000000,0x50404901201442100482,fun m =>
  check_sound m page83 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page84 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2a16d4c931c5a18059 else (bif i.testBit 6 then (bif i.testBit 5 then 0x168480845114447080550e452144410e8410c8541085211038100391002a11c301583b1106115866 else 0xac490d05316c300e8290e4210c4310dc490c4320ac3c0ac5d1083615c310d030198550a85e19463) else (bif i.testBit 5 then 0xd034174280842a08455178200843017027080290903b154220dc491785e15c440f0300ac4c12836 else 0xc8330d0310ec2e0a028174340dc340f02c09c340c4370ac550b42d0c02e1242b09c4a088280941f)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x868584 else (bif i.testBit 6 then (bif i.testBit 5 then 0x838281807f7e7d7c7b7a79787776750074737271706f6e6d6c6b006a69000000 else 0x6867666564636261605f5e5d5c5b5a59585700565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434241403f3e3d3c3b3a3938373534333231302f2e2d2c2b2a29 else 0x2827262524232221201e1d1c1b1a18171514131211100e0d0c0a080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary84 : Boundary := ⟨0x144a3f947ffe237bc56b8dee5deeb927beb5935b4800000000000000000000,0x90404901201442100482,fun m =>
  check_sound m page84 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page85 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xaa6a66e45a1646016452164481005111c421585211c47 else 0x1583b124410f8601003b0c4490f06610c2a0dc310c0410ec2b0cc4209c430f0341203410c2817057) else (bif i.testBit 5 then 0xc0360dc560c0300b432154360c0300d0310ec2b0cc420c4310c46615c3c0d0570f8430d03410c29 else 0xac2b198300d02b0ac270a82c104310b02c0f04a09c4c0c4270b8280a0430a01f080210842307c22))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1c786fddb766bd5a7467cd97263 else 0xc58705fbc02edcb768000b362bd6ab529d2a3427ce9b325809526400) else (bif i.testBit 5 then 0x8e02345890e14180fdf3d78edd3970ddb3568cd93160bc02e5ab15aa else 0x52a13a5488d1213e78e9b3464c002c00a93244070d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary85 : Boundary := ⟨0x144a3f947ffe237bc4e78dee5dee3927beb582d75800000000000000000000,0x110404901201442100482,fun m =>
  check_sound m page85 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page86 : Page := ⟨fun i => digit (0x30bac0f24aa60b5dd67ac93b052d172b56a18c2867d124) 7 (i%32),fun i => digit (0x19062f6ad2728c1ee6b00a49cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary86 : Boundary := ⟨0x24523fa47ffe237bc02e8bde9deeb547beb3a01e5800000000000000000000,0x48405101201442100482,fun m =>
  check_sound m page86 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page87 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1e364164b4512c8c866341914ca43a2c18076412a9589241 else 0x32108c23c188c4622a2512474331810888291e12878481a1107a552e8c4742a2b95c602a) else (bif i.testBit 5 then 0x19174783018130683c1d8b066551b8dc7a313315478552b11076341a1308837148ac5649 else 0x188f0562b250a45030150b49430168b0582d1a09c56271689c5a28140ac402111088481f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d39f2e3c37eedbb35ead2034670003365 else 0x190063c58705f017aedcb76acd8af5aad4a74a8d0013e74d992e549) else (bif i.testBit 5 then 0x90023c68b121c28301fbe7af1dba72e1bb66a01a3364018b05eb96ac else 0x54a542700992a4448501e3a70d193058a93244078d16244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary87 : Boundary := ⟨0x24523fa47ffe237bc56b8bde9deeb547beb3a35b4800000000000000000000,0x88405101201442100482,fun m =>
  check_sound m page87 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page88 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xaa8f6168591443911c301343614827184410a461 else 0x1042a148571904110c2b15c32084430ec2111c33080210cc1f0ec5c1704c1303408c490803312820) else (bif i.testBit 5 then 0xc81f0b0540dc560dc210c84a08c3308843128340d0550d05d15843088230ec28080220a82b0a42a else 0x88560f03c0f0210b02d0ac230ac280b4210ac2c07c2d0ac5d07c280a02d0d02309c361083010c31))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x37eedbb35ead3a33e60197200 else 0xc78b0800182fdebb72ddab362bd6ab529d2a3427809d3664b9524048) else (bif i.testBit 5 then 0x8f1a2c40000043840203f7cf403c76e9cb86ed9a3364c582f5cb562b else 0x54a54274c911a2407cf1d386cc982c54a13244070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary88 : Boundary := ⟨0x24523fa47ffe237bc4e78bde9dee3547beb3a2d75800000000000000000000,0x108405101201442100482,fun m =>
  check_sound m page88 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page89 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xeff35152473a else (bif i.testBit 6 then (bif i.testBit 5 then 0x28392d48273a4047392a2942592d284457565841273c3157335341333d3b3355 else 0x313766303133315d3a30573b37384230375e372729344843303149316630302e) else (bif i.testBit 5 then 0x272b574231422e42412929303c2e3030343b304930273b3b2c38382b493b3b38 else 0x54612b5534342c54612b342b6649312e2b6631344a283443281f1f1e211e2325)))) 8 (i%32),fun i => digit ((bif i.testBit 7 then 0x85848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d00007c7b7a79787776757400007372710070006f6e6d6c6b6a6968 else 0x6766006564636261605f5e5d005c5b5a595800575655540053525150004f4d4c) else (bif i.testBit 5 then 0x4b4a494847464544434241403f3e3d3c3b3a3938373534333231302f2e2d2c2b else 0x2a292827262524232221201e1d1c1a191716151312100e0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary89 : Boundary := ⟨0x14421e947ff6237bc5ef07be5ceead27beb78680d4c0000000000000000000,0x20010406041201442100482,fun m =>
  check_sound m page89 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page90 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x54ad5a44080a5cb0 else 0x72a16c8689e4c166c734260c59aa70ada3b62cdbc84f953b066e1cb1) else (bif i.testBit 5 then 0x76c153062f1bc24f09e3c78b18d776c5dbb9355dbbab0d4a96926dbb else 0x52a5a49769f3546ed13e694f252b98d332b56a142b507d01f408d29e))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x68cf9b2e4 else 0xc78b080c17ef5db96c000b566c57ad54054a74a880a13e74d992e549) else (bif i.testBit 5 then 0x911e34588021c28301f807cf5e3b74e5c376cd5a3364c582f5cb562b else 0x54a54274c911a24280f1d386c019005cb14264478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary90 : Boundary := ⟨0x40a3e947dfe237bc5ef07be5deead273eb78034dc80000000000000000000,0x400010406041201442100482,fun m =>
  check_sound m page90 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page91 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xf4523a394849474042334331 else 0x613c315741443a3b33565728293c315c3a56662a2730365d362733663b3a303c) else (bif i.testBit 5 then 0x3830302d3749333b3b3031292930312d3c342b423434273b342c3b30663c342a else 0x2b34612b413d343b662d2c6634493144302b2d2b4c432d28281e211e2123241f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1af569d0033e6cb931e2 else 0x3080c002fdebb7005bb566c57ad54054a74a8d0013e7009b32580) else (bif i.testBit 5 then 0x95263c68b121c28301fbe7af1d8074e5c376cd59b262c17ae5a0162b else 0x54a54264a911a24280f9e3a70d9a3058a93244478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary91 : Boundary := ⟨0x24421ea47ff6237bc5ef07be9ceead47beb7858095c0000000000000000000,0x20008406081201442100482,fun m =>
  check_sound m page91 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page92 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xf3164a2412015082411c8c462661f108862a151249248218c062422b89c4e41 else 0x240cc8434150e86e48180c06230150e8ae27180c4603e1e10c7c271816070301e0f47628) else (bif i.testBit 5 then 0x180a8603c188f84e2a1e0f0843b140f84e2a1d8b0aa3b248a4783b160d09229149287627 else 0x1d8d092662609c92341e1286866260ac5628330a0cc2b158a0562b1407c3e1f100784624))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1efd79f1dc000edd7a00e600072e3c000001bf76d01b35ea else 0xd3a33e6cb90063c58705fbd76e5bb566c57ad56a53a5440509f3a6cb) else (bif i.testBit 5 then 0x95264478b121c2820203f7cf5e3b74e1bb66ad19b260bd72d58015aa else 0x52a13a64a8d1214000f9e3a70d993058a94264478d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary92 : Boundary := ⟨0x4123ea47dfe237bc5ef07be9deead473eb7802c9d80000000000000000000,0x400008406081201442100482,fun m =>
  check_sound m page92 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page93 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x62c252792a109f else 0x3f0d22884793b684c13c362a1e343eedb24cc88f34cc89a2d5aacc1c)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x270269648e2 else 0x84081f79d71b69961759551349140f00e30b2881c6143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary93 : Boundary := ⟨0xa9d4ffa9fffe077b9def1dee9deeb94ef79cabdf59d4600000000000000000,0x490280140a100482,fun m =>
  check_sound m page93 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page94 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x89a25886227ca207c21b8721a else (bif i.testBit 6 then (bif i.testBit 5 then 0x164591645916459164591645914451148521485214451148520c8321545515855154560e4480c030 else 0x1044712047120470ec470a82a1084910049124491204009c39104421043a104470e8580ec4212442) else (bif i.testBit 5 then 0xec421003f0fc480e8390e8410e8441183b0c43d0f83f1103e0c432120360c4310c0310c4360c427 else 0xd8370c43d0dc571082e0c0360dc3010c3709c2a09c2a1284c0b42d0a0280a01f0801f08c2407866)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a5958565554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2a2928 else 0x27262524232221201e1d1c1a1918171615141312100e0d0b0a09080705040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary94 : Boundary := ⟨0x80805e80bdf6077b8def0ef600e2bc0e018e801c5980000000000000000000,0x100000004000040001080450280140a100482,fun m =>
  check_sound m page94 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page95 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x74b346ac8a5260c2 else 0x85124b1bf3585762e98366eeaf2e4eaaeb75aa2f284084f9f4879de1)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0xa279a50248e2 else 0x8607de01d71b6996175950144d245038d30b289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary95 : Boundary := ⟨0xc05e80bdf6077b8def0ef600e2bc0e018e83194940000000000000000000,0x100000004000800001080450280140a100482,fun m =>
  check_sound m page95 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page96 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x10e86dc209038142ae509 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84164b2592c964b2592c964b25229144a25229148a451288cc66572a9008e402a8e88230 else 0x1811c904224108823b200a452492491c8247211048e27208e89046240e480392c1087639) else (bif i.testBit 5 then 0x1c8e476471f92074411f0fc7a48261347e3d220c06633260a05228180c06e37180b89244 else 0x1b158ae372b0ec6e31140a06041148a45c271b10c4e2d168c450310f0843c231287ccc34)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x8887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a5958575554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a393837363534333231302f2d2c2b292827 else 0x262524232221201e1d1c1b1a19180016151412110f0e0c0b0a09080605030201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary96 : Boundary := ⟨0x80805e88fdf6077b8def0ef61ceebd00719e038051c0000000000000000000,0x80000002001080450280140a100482,fun m =>
  check_sound m page96 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page97 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xa059525541423964523b603b405b49 else (bif i.testBit 5 then 0x485e4349424a34305c3830466231315f34313042303431343b46363649373d36 else 0x63634d4c4d446329292e28284c2929292e272d272e272d282d2820211f1f241e))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x274d992e54900024008f1a2c4 else (bif i.testBit 5 then 0x860214180fc03e7a01e3b74e5c376cd5a3364c57ae5ab15aa52a13a6 else 0x4a911a2008501f3c00e9c006cd19005cb14244078d16244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary97 : Boundary := ⟨0x807e80fdfe077b8def0ef61deebd00719e03194940000000000000000000,0x80000800001080450280140a100482,fun m =>
  check_sound m page97 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page98 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x3dfcf566952a5468d591224499326142751233b72e613a75198b1 else 0x98c58306edd82754d14a75ac17aebd1232850db0adc6dd3b4567d124)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x3df3beb9e37db5d33cb1c2fbadb2baa9a279a5923 else 0x2286001f79d71b6995d65544d244f38d30b2891c6103081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary98 : Boundary := ⟨0x20d07fa0fffe077b882e1bde9deeb54ef79aa01e5800000000000000000000,0x4480510280140a100482,fun m =>
  check_sound m page98 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page99 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x37bbc else (bif i.testBit 6 then (bif i.testBit 5 then 0xc9164b25929148a2552a91c6432248d068403194ca6412a980743a308ec923b1d998ae61 else 0x210c48241208ec824d238d08431189187a4623120604422118be30188a8ae311d8f47e32) else (bif i.testBit 5 then 0x2f910603d260d06c3f138a8665d1b8dc60313318c7a2d2b11076341a1109a37148ac5649 else 0x188fc562b141305230150b49a30168bc5a2e1a09c56271689c5a28140ac402111088481f)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d7c7b7a79787776757473007271706f006e6d6c6b6a6968006700 else 0x66656463626160005f005e5d5c5b5a595857565554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x484700464544434241403f3e3d3c3b3a39383635003433323100302f2e2d2c else 0x2a292827260025242221201e1d1c1b191816151312100f0d0b09080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary99 : Boundary := ⟨0x20d07fa0fffe077b856b1bde9deeb54ef79aa35b4800000000000000000000,0x8480510280140a100482,fun m =>
  check_sound m page99 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page100 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0xd0cd595151475628292d2b275353303b4833485833594d48 else 0x30553049273c3820283b2a234a492f3c3b542e3b3c2b5b21212b1f2237344246)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xdf6d74cf2c70bee02db2baa9a009e6964 else 0x8e28607de75c6da6585d65544d24503cd30b2891c5003081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary100 : Boundary := ⟨0x20d07fa0fffe077b8cc01bde9d00154ef79aa2d75800000000000000000000,0x200000000000010480510280140a100482,fun m =>
  check_sound m page100 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page101 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x381932c980664119100a65110920b8232607cb45e1d0cc4a4924998bc3b1a15c9440 else (bif i.testBit 5 then 0x2388084410f9608243268888255110a0865c329987458320a84221100cc78562e8ac3e21 else 0x191243e5811174ac4d248ec7629150889a3f1f8ac462b140b43e2d15974502d1a09c6c30))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0xbb72ddab362bd6ab50053a544000a13e74d980004b9526447 else (bif i.testBit 5 then 0x8d14044870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a9427 else 0x4c952234280f9e3a70d9a3260b962a4c911203c68c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary101 : Boundary := ⟨0x20d07fa0fffe077b88c71bde8d6c054ef79aa2d75800000000000000000000,0x2000000000000010480510280140a100482,fun m =>
  check_sound m page101 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page102 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3b77eb66cd9a3468d7 else (bif i.testBit 5 then 0x64c993060c152a549d3d850a16a0409cfe4772986079258c982f1a3b else 0x84edc3c60c57ca94c616592c5c43408611e3f0f3223cd332268acc1c))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x1264478d16243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e1bb66ad003364c57805cb560056a94a84e992a4 else 0x46890a03e78e80386cd19305cb15284c9101c3400c14244060a0c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary102 : Boundary := ⟨0xa9d4ffa9fffe077b9def37be9deead4ef796aef7dcd4600000000000000000,0x604280140a100482,fun m =>
  check_sound m page102 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page103 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x5b1f96e7f5b5fb6b7d92090482412090482411c8e472391c8e47239008040201008040 else (bif i.testBit 5 then 0x201048241209048241208e8743a1d0e8743a1d0e472391c97cbc5d2f15cb0582c158ac57 else 0x2b0c05030180d85c371b0c44e281409c602d170a07027178c4621e0f0844a240f9985634))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed59b15eb96ac56a94a84e992a4 else 0x46890a03e78e9c3668c982e58a94264888f1c3460b1424406080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary103 : Boundary := ⟨0x88c05e88fff6077b8def17be1ceead0ef7968700c540000000000000000000,0x2001080602280140a100482,fun m =>
  check_sound m page103 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page104 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2167ba147b2157b6137ac481204812048120481204711c4711c4711c4711c40100401004010040 else (bif i.testBit 5 then 0x100411044110441104411043a0e83a0e83a0e83a0e8390e4390e45f1745e17457160581605615c56 else 0x15c270c4310c42e0d8370d8300c0300c03109c270a8380bc2d0a0280a01f07c2009025078660d02b))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed59b15eb96ac56a94a84e992a4 else 0x46890a03e78e9c3668c982e58a94264888f1c3460b1424406080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary104 : Boundary := ⟨0x80847e88fdfe077b8def17be1deead0e77968038cd00000000000000000000,0x40001080602280140a100482,fun m =>
  check_sound m page104 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page105 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x650b2512392480412f170c25a else (bif i.testBit 5 then 0x1d8f8b058208a8663b14934862e1b0cc505c1f158c63415958cc2d148a450661d91cba27 else 0x159587c4d180ac4e331a1186466180c462271a0f46838159608c44180a0622d178784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x2549911e3450002243 else (bif i.testBit 5 then 0x840208080fdf3d7801dba72e1b3568019b262c002f5cb562b54a5426 else 0x4a911a24280f9e3a70d9a3260b96284c911203c00e182c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary105 : Boundary := ⟨0x20c05ea0fff603398def17be9ceead4ef79685000540000000000000000000,0x2100480608280140a100482,fun m =>
  check_sound m page105 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page106 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x1263c0c386141 else (bif i.testBit 5 then 0x74ea1bcc2f1d4989760b17931957aed98b070ee4b06cd983e6ed1831 else 0x68c266668d333468a552d4ea552d56ad5ab56ad7a75e9d6a850790a3))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x23450002243 else (bif i.testBit 5 then 0x850603f00f9ebc0001dba72e1bb66ad19b262c17ae5ab15aa52a13a6 else 0x4a911a24280f9e3a70d803464c002e54a13224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary106 : Boundary := ⟨0x20c05ea0fff6056b8def17be9ceead4ef696818001c0000000000000000000,0x2800480608280140a100482,fun m =>
  check_sound m page106 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page107 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2846fc5916451 else (bif i.testBit 6 then (bif i.testBit 5 then 0x1445615c480c8401643410855124531103b12059120480e0310f8420e43b104310f4311243c0f831 else 0x1942a0e03b154370c4431302a0dc2e0c03e15c340d830160370b8360d05709c300c0300ec310f857) else (bif i.testBit 5 then 0xc44c0c4480bc34124340f0360d82818c490f4281984c1984a18c63120290a8281242709c2709c29 else 0x13428124280b4340bc2f0bc2f0a02d0d0271982b0ac2b0ac271982b0a0280ac1f07c1f0801e08c24)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d7c007b7a79007800777600757400737271706f6e6d6c6b6a696867 else 0x6665646362006160005f005e5d5c5b5a59580057560055545352504f4e4d4c4b) else (bif i.testBit 5 then 0x4a00494847464544434241403f3e3d3b3a393837363534333231302f2e2d2c2b else 0x2a29272625242322211f1e1d1b1a191817161413110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary107 : Boundary := ⟨0x907ea0fdfe077b8def17be9deead4e7796802c9d80000000000000000000,0x40000480608280140a100482,fun m =>
  check_sound m page107 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page108 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x98525148495755594233335546484848 else (bif i.testBit 5 then 0x39424220463149491e3130302142303a1e24491e461e203a302031204c3d303a else 0x3d3022373b3b3b3b3b66345b61225b615e2a226622372e34341e272a222e251f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x13e74d9800000972a4c88f1a2c4 else (bif i.testBit 5 then 0x870a0c000fdf3d78edd3970ddb3568cd93100c17ae5ab15aa00a5427 else 0x4c95223448501f3c74e1b3464c172c54992203c70c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary108 : Boundary := ⟨0x10c87f80bdf603398def0ef65de6bd0c000c93df49c0000000000000000000,0x42000000010804501801412100482,fun m =>
  check_sound m page108 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page109 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x97524031 else 0x3749495555305a484833333a3a42424848593e414142425530201f5d49494857) else (bif i.testBit 5 then 0x25215548303a4255332447203d304949313a49253b3b3b38303342643461614d else 0x24311e663434343d303b202122223b3b222225255b61661e2322371f34282827))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x18f161 else 0xc000000017c05ebb72ddab362bd6ab529d2a3427ce9b325809526447) else (bif i.testBit 5 then 0x8d14044870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a8 else 0x4e99223448501f3c74e1b3464c172c50992224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary109 : Boundary := ⟨0x10487d80b9f6077b8d6f0ef65de6bd00018c135f59c0000000000000000000,0x1040000000010804501801412100482,fun m =>
  check_sound m page109 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page110 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0xe8e6e559515152474741333333303032282855274759423130 else 0x413d49563b4749424943473d282829423b2e2c3b49273d2c1e211e23251f3466)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xe37db5d33cb1c2fbadb2baa99e69648e2 else 0x86001f79d01c6da6585d65405134503cd30b289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary110 : Boundary := ⟨0x805e90fdf6077b8def0ef65ceebd0069bc038051c0000000000000000000,0x800000020010804501801412100482,fun m =>
  check_sound m page110 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page111 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc5c4c35a52525151513941413a3939405231313255 else 0x51403038516034465c474047575b30423938304739313b3b483b4d31345b4942) else (bif i.testBit 5 then 0x3f4034625f2942494d464c303b5c28543b426537375b2949375b4a4428286434 else 0x283434434627283749372828295c2e644d4c2e2c432727272c20211f201f231e))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3a73e5c786fddb766bd5a4068cf9b280 else 0x193161c002fdebb72ddab202c57ad56a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16200870a0c07ef803d78edd3970ddb3568cd93160bc02e5ab15aa else 0x52a132548890a03e78e9c3668c982e58a93244070c16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary111 : Boundary := ⟨0x807e80fdfe077b8def0ef61deebd0069bc029558c0000000000000000000,0x800010000010804501801412100482,fun m =>
  check_sound m page111 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page112 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x8367d9e6789d6689a6679c208 else (bif i.testBit 6 then (bif i.testBit 5 then 0x148521485116459164591645911c47144471445114852120521204110449158560e4481045510442 else 0x1084011c470ec470c44810c3a0e84112449120400c8490e8390e4391044111c3a11c3a0e44812065) else (bif i.testBit 5 then 0xe842108400fc420ec280a04c09c2a0e83a110460e84109c270b03c0f8310c83c118570b8570c431 else 0xd8550c42e0a0370dc5715c3707c200c0300c03008c270a8270a85d0b02e0c0280c41f0d82407866)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b00) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a39373634333231302f2e2d2c2b2a29 else 0x272625242221201f1e1d1c1b1a18171614131211100f0d0b0a08070605040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary112 : Boundary := ⟨0x101009e813df6037b95ef0dee00e2b80d01ad801c5980000000000000000000,0x1000000040000400010404901801412100482,fun m =>
  check_sound m page112 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page113 : Page := ⟨fun i => digit (0x9d52513a2728484a2e2e1f5c1f2321401e5d30313642493b61) 8 (i%32),fun i => digit (0xc5ed5a4c128c00f6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary113 : Boundary := ⟨0x1409e813df6037b95ef0dee00e2b80d01ad829558c0000000000000000000,0x1000000040010000010404901801412100482,fun m =>
  check_sound m page113 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page114 : Page := ⟨fun i => digit (0x105d5755554317906ad6ac7cfa43c7924285264bb776f0a2) 7 (i%32),fun i => digit (0x340ce2f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary114 : Boundary := ⟨0x140bf813df6037b95ef0dee18c6390d01ad83df59c0000000000000000000,0x40000000040000000010404901801412100482,fun m =>
  check_sound m page114 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page115 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x18db0d80cc6633164b25929148a432190c866331995cb057 else 0x238c48049218e0503a1809c763a181087631239088437238ec984d1e0a05243170b03c25)) 9 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b69961759551349140f38d30b289207143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary115 : Boundary := ⟨0x101009e917df6033995ef0dee5ceeb900699d03000140000000000000000000,0x800000021010404901801412100482,fun m =>
  check_sound m page115 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page116 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x595e158c4d46a14f else (bif i.testBit 6 then (bif i.testBit 5 then 0xae998a25229164b25933164825128944a4522c94866481d1548047290c880491c9208448 else 0x2b0ccaa39241248e41199608e3a201907448230d08448211048c5c1d8e47231201247444) else (bif i.testBit 5 then 0x26958823e1f91862281c8cc6647220c066601809c9231210c06e471b8e8a8661d8d8ac30 else 0x1a0b86849188eccc302f0dca8661e11c76301a1289a41140a050291889c5843170784223)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f5e5d5c5b005a59585700565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434241403f3e3d3c3b3a39383735343331302f2e2d2c2b2a2928 else 0x2726242321201f1e1d001c1b1a19181614131211100f0e0d0c0a080705040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary116 : Boundary := ⟨0x101009e917df6027395ef0dee5ceeb900693d018001c0000000000000000000,0x800000024010404901801412100482,fun m =>
  check_sound m page116 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page117 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x60b725ce253918b94ec1a5b else 0x60d9431778d3b4797183094b1bb7987d064c9291ae92c5021847e19e)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2cac0a80a689e6964 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary117 : Boundary := ⟨0x100be817dfe037b95ef0dee1deeb90069bd029558c0000000000000000000,0x800010000010404901801412100482,fun m =>
  check_sound m page117 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page118 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x9aaa06014859144390e83f09c510a058 else 0x158480cc30180560b83c0bc2e154340ec5107c5c09c270ac410a43f0c823154381283409c5509c27) else (bif i.testBit 5 then 0xc05d1204809c310fc3c0b8290d02b0a030104280dc2b088400dc5615848120340d82b0f43d0a036 else 0x18c340ec3b130310c020088661984a10c3108824080210881f10c1f088240881e07c240ec1e19842))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1b35ead3a33e6cb93180 else 0xc58705f0002f00017405cb76ac80b15eb55a94e9509f3804d98025ca) else (bif i.testBit 5 then 0x93223c68b121c28301fbe78edd386ed5a3364c582f5cb562b54a53a6 else 0x4a911a2008501f3c74e1b3464c172c54a13244070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary118 : Boundary := ⟨0x2150bfa03efa034015ed2bde9deeb54defa9a3df59c0000000000000000000,0x10000000000000000000000000008405101801412100482,fun m =>
  check_sound m page118 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page119 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xf252514241513a4740 else 0x39294256315f2e423b40305656323b27425f5c31413439393b474741422c3031) else (bif i.testBit 5 then 0x31282842312b31305c273b305f532020305e613b5c3d1e3b54572b3d3b5e412e else 0x2e66665d3137312b374234423443343b3643432b1e2130422266233124221e1f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd19f3650190063 else 0xc587000be02f00bb72d80b566c57ad54054a74a8d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f1a2c4870a0bf00f5e3b00e9cb86ed9ab466c982f5cb562b54a5427 else 0x4c94024468909f3c74e1b3464b962a00a13244478e1a305080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary119 : Boundary := ⟨0x21501f217ffa001a15ef2bda9deeb54defb9a3df51c0000000000000000000,0x200000000000000000000000000008405101801412100482,fun m =>
  check_sound m page119 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page120 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x91a6860168591645208447 else (bif i.testBit 6 then (bif i.testBit 5 then 0x985516c481485212042158490843911c3a07c5715c3e1285715c3b0985615830078331584216024 else 0xc03a0c8420c02117444158220f4301106610c1e090570dc1e0783b0ec381343a0e8200e8300c422) else (bif i.testBit 5 then 0xec341845f0e05e0f03d0c03a0c0660f4660d0340d0310c43b0ec3b0d0310c42008422078370dc5b else 0x184220a8370dc22094220d034088660b8340d01e094300d01e0c01f09c2a088280a02c0942707c2f)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x88878685848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x810000807f7e7d7c7b7a79787776750000747300007271706f6e6d6c6b6a6900 else 0x686766656463006261605f5e5d005c5b5a59005856555453005251504f4e4d4c) else (bif i.testBit 5 then 0x4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c else 0x2b2a29282725242322211f1e1d1c1b1918161413110f0e0d0c0b0a0807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary120 : Boundary := ⟨0x10c87f80bdf6077b8def17be5de6ad0d01a5977bcd40000000000000000000,0x40000000010806021801412100482,fun m =>
  check_sound m page120 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page121 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xdf595239493b495b474847396340472932 else 0x603b42422c283b483b464058273c4a3d33423246304a6231323b316436292937) else (bif i.testBit 5 then 0x573e3d5e37303463273030313031315f422828372834304d42442744302e3837 else 0x4c2944382f31272f4c2e462f1e1e2165272f65252420211f201f1f25341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xe1bf700da0006cd7ab480d19f365 else 0x1931e2c382fdebb72d80b566c57ad56a00a74a8d09f3a600972a4c8) else (bif i.testBit 5 then 0x8e0234501100438301f3d76e9cb86ed9ab466c988060bd68058ad529 else 0xa13a64a911214078e9c3668c982c54a13224078e1a2c4870c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary121 : Boundary := ⟨0x887e90fdfe077b8def17be5deead0069b5173bcd40000000000000000000,0x800000000010806021801412100482,fun m =>
  check_sound m page121 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page122 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x164ae55e9b4ba6198b2592c964b25928948a452288e8ae55 else 0x23900aa5a20100904224144843a2091c92581c8ec88481d11c62421b8e4723b250c06030) else (bif i.testBit 5 then 0x1e8f88246208dc6e64180cc8c31140d0685c1b0c0662e331988e581c0f0ae3e1391c8e49 else 0x188c060301e134a866138a8704a230d0582b140a450611a0b05c341889c5e43158784223))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d39f2e3c37eedbb35ead3a33e6 else 0xcb931e2c382fdebb72ddab362bd6ab529d2a3427ce013664b9526447) else (bif i.testBit 5 then 0x8d16200870a0c07ef9ebc76e9cb86cd5a3364c582f5c0168058ad529 else 0x4e99223448501f3c74e1b3460b15284c911203868c16244070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary122 : Boundary := ⟨0x111409e917ff6027395ef27be5ceead0def35848004c0000000000000000000,0x24010406041801412100482,fun m =>
  check_sound m page122 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page123 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x15fc43b69d85 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2c998a4592c948b25129148ac512091c724020108903b248e8a6411d10490471d8ecaa54 else 0x1c9108e41211207247188e4804219934764c180f48c3a230c484481d97c66331d8c46834) else (bif i.testBit 5 then 0x21930785c188c466313309c6631239986e571f0c08e2f188d09237180c07837268b86837 else 0x2a15c5028219307030180d04e28140a4702814184582e1889c68271a0bc5e2b1587c3e1e)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84838281807f7e7d7c7b7a7978777675747372710070006f6e6d6c6b6a696800 else 0x67666564636261605f5e5d5c5b5a59585756555400535251504f4e4d4c4b004a) else (bif i.testBit 5 then 0x4948474644434241403f3e3d3c3b3a390038373635343332312f2e2d002c2b2a else 0x2928272625242322201e1c1b1a19181716151412110f0e0c0b0a090705040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary123 : Boundary := ⟨0x1114096916ff6037b95ef23be5ceead09efb580009480000000000000000000,0x2020010406041801412100482,fun m =>
  check_sound m page123 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page124 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xa7666816749966498e6f164591646616459164591445214859148521485110448100511203915855 else 0x100471084011c3b11c410ec4011c4110048124420f83a120580e847104390c43d0e4480e03d10042) else (bif i.testBit 5 then 0xec301103e12831110460e83215c320c83a194310c83e0c0550c031154360c434120660dc4815c37 else 0x198490e034124301204c16c5f0c05b198380dc340f034134280a0270a82709c2c0bc2f0a01f08025))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x7f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c004b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a39383736353332312f2e2d2c2b2a292827 else 0x2625242322201f001e1d1c1b1a19181615131211100f0e0d0b09080705040301))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary124 : Boundary := ⟨0x10108be813df6037b956b27be5de6ad0d01a58030c800000000000000000000,0x40000400090406041801412100482,fun m =>
  check_sound m page124 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page125 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x27c9de0a1645919851 else (bif i.testBit 5 then 0x14859158550e8401045a0e4421443b0e45716c300ec40120310c442134380e047108340d03413443 else 0x19830198320d0480c4480c0380a84309c340dc2c0f02e0c44309c3709c4a0bc4c0bc280a01f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x8d16243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c376cd403466c98b05eb96ac56a94a8009d325 else 0x488d121407cf1d386cd19305cb15284c8901e3868c16284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary125 : Boundary := ⟨0x10108be813df6037b91cf27be5de4ad0d01a580145800000000000000000000,0x40000400410406041801412100482,fun m =>
  check_sound m page125 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page126 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x6ddebb62c964b2522914872481c89c8e272a950aa562f0e8ba30 else (bif i.testBit 5 then 0x14168783b1b1308228150ec7643138b890491d0ac7c47208f0aa661e104845c2b11cb842 else 0x15958844d180accc3d219186466198d060271a0d07038159608c301a0a06231178784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0xad56a53a54684f9d3664b95264470118045 else (bif i.testBit 5 then 0x890e14180fdf3d78edd3970ddb3568cd93160bd7005ab15aa52a13a6 else 0x4a911a24280f9e3a70d9a3260b96284c911203c00d182c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary126 : Boundary := ⟨0x21409ea17ff6033995ef27be9ceead4def9585000540000000000000000000,0x21008406081801412100482,fun m =>
  check_sound m page126 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page127 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xee78ed0a4522c944a251211088e4120924743a20154ac391c8cc6432188c4625c else (bif i.testBit 5 then 0x180c06030208c0763b2f97cc23b188c4b85e2a92484422391c602f209049449248ec5661 else 0x3092468341e0d068341a198cc34330a0522b138a85641158a056271889c5043178784223))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x2e5bb566c57ad56a53a54684f9c0004d992e549911e300 else (bif i.testBit 5 then 0x8b121c28301fbe7af1dba72e1bb66ad19b262c17ae5ab002b54a5427 else 0x4c95223448501f3c74e1b3464c172c54a13244078d18284070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary127 : Boundary := ⟨0x21409ea17ff6016b95ef27be9ceead4deeb5818001c0000000000000000000,0x28008406081801412100482,fun m =>
  check_sound m page127 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page128 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2a3a9c59164511445615c400e8421502715c430ec40 else (bif i.testBit 6 then (bif i.testBit 5 then 0xa051180310f83316459120600a0490c0300c43c0f84012448190310f0310d85515c310c4400c042 else 0xa83818c5715436108310d0430b848154481203010c360c43015c270c0280a03b0e0300c0381303b) else (bif i.testBit 5 then 0x1202f1283b09c420c43b0ec651243c0a0490f049124650f0420a42a0a0490a8280d04a0d02913428 else 0x124280b0340a02f198280f0660a02c0d027198270bc270bc271982b0ac2b0ac1f07c1f0801e08c24)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x908f8e8d8c8b8a8988008700008685 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84830082818000007f007e7d7c7b7a79787776750074737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a59585756555453525150004f4e4d004c) else (bif i.testBit 5 then 0x4b4a004947464544434241403e3d3c3b3a39383736353433323130002f2e002d else 0x2c2a292827262524002321201f1d1c1a1917161413110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary128 : Boundary := ⟨0x110bea17dfe037b95ef27be9deead4d6fb5802c9d80000000000000000000,0x400008406081801412100482,fun m =>
  check_sound m page128 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page129 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x26434f09a3062c58b46109866 else (bif i.testBit 5 then 0x70edc43689de27849d44350f33665f997ca5eed5ca56a21b44084fa2 else 0x6925a2b84acfa4cd990223e8511e3cd1c1f44791226878fab482c711))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x9b3004b95264478d16200 else (bif i.testBit 5 then 0x870a08080fdf3d78edd3970dc0006c01ab466c988060bc02e5ab15aa else 0x52a13a64a911210080f9e3a70d9a305cb14264480e1a2c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary129 : Boundary := ⟨0xd46bf8d7ffe237bd7ff27be1defad0ef7968def9dc0000000a00a80000000,0x840608400100a100482,fun m =>
  check_sound m page129 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page130 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x664b251 else 0x2b11c9a492c958524124954aa512010850491c9907220198a882271989c4631209086031) else (bif i.testBit 5 then 0x148e4503a188d88058188bc76301d8ec5027138c47649328d89030180c07831211087036 else 0x1d89c82201007c763c1c1083c4c121083c1e108bc941e118903e490f924b66111088cc2b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3161 else 0xc17c05e0002edc016ed00b362bd6aa02a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f7cf5e3b74e5c376cd5a3300c98b05eb96ac56a94a8 else 0x4e95223448501f3c74d803464c172c54a12223c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary130 : Boundary := ⟨0x944bf813df6037b977b27be1c038d1debb58def9d40000000000000000000,0x80000000000000008406084801112100482,fun m =>
  check_sound m page130 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page131 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x7dc1669478f524515325cb9 else (bif i.testBit 5 then 0x5ce5ebb8175ec2627ddc250c1049509d3b9829d82963098328edb0b2 else 0x8b353b88ae1c3056e2fa076bd7af3f0afab98790209524f49567f322))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x992e54900024008f1a2c4 else (bif i.testBit 5 then 0x870a0c07e01f3d78edd3970ddb3568cd93160bd72d58ad529509d325 else 0x488d121407cf1d386cd19305cb15284c910003868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary131 : Boundary := ⟨0x9409e897ff6037b977b27be00e3ac1defb58ded9d40000000000000000000,0x1000000000000000008406084801112100482,fun m =>
  check_sound m page131 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page132 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xabad5151474728492d402728595939275641593949425833 else (bif i.testBit 5 then 0x415633634931422a311e30413965655d28302031623138383827624136302020 else 0x1e21584263361e2438382d5555421e21232349243c3c1f3b3b3b5b612222662b))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x2bd6ab529d2a3427ce00026cc972a4c88f1a2c4 else (bif i.testBit 5 then 0x86021008301fbe7af1dba720000070ddb3568cd93160b96ac56a94a8 else 0x4e992a4468901e3a70d19305cb15284c9101e3860b14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary132 : Boundary := ⟨0xc463f843df6237bc77b07be1c038d17bab78def9d40000000000000000000,0x80000000000000008406084201142100482,fun m =>
  check_sound m page132 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page133 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x1c8e3714a452291008040188c46230180d8542a1809c4e59328a850412c9208055 else 0x2a8c4783c248d8763b1e0c06c421d9245229249087627260e078280f87c4024118785666)) 9 (i%32),fun i => digit ((bif i.testBit 5 then 0xf3beb9e37db5d33cb1c2fbacaea029a279a5923 else 0x8a10207de75c6da6585c05955134903ce34b289207143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary133 : Boundary := ⟨0x4021e8c7df6237bc77b07be00e3ac173eb7802c9d00000000000000000000,0x1000000000000400008406084201142100482,fun m =>
  check_sound m page133 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page134 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x7f83825252523a40402731312d3030302a2a4731272940512e51482d63483c5d else (bif i.testBit 5 then 0x5e3262285c56405e5f5f5f5f3b31384138383b3842305f4242424942542d3b38 else 0x3b4938492b425f493b423b5f493b546154614d54612b2b382b20201e211e241f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x5fbd76e5bb566c57ad56a53a5440509d3664b9526447011a280 else (bif i.testBit 5 then 0x1121c180fdf000001ebc76e9cb86ed9ab466c98b05eb96ac56a94a8 else 0x4e992a4448501f3c74e1b3464c172c54a13244070d16284880e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary134 : Boundary := ⟨0x4421e847ff6237bc77b07be00e3ac07beb785298d40000000000000000000,0x1000000000008000008406084201142100482,fun m =>
  check_sound m page134 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page135 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x285168591204714841 else (bif i.testBit 5 then 0x1083210461110310c4420e842078331043e0ec220c02111430078240782410845080560803a0c04c else 0xe8550f4300e8380883a0ec3b0ec341983c16c610882a0d034088660b0300d01e09c2a0882c08c1f))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x2345890e141 else (bif i.testBit 5 then 0x101f8000f9e8078edd3970ddb3568cc03262c17ae5ab15aa52a13a6 else 0x4a911a24280f9e3a70d9a3260b962a50992203c70c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary135 : Boundary := ⟨0x10c87f80bdf6056b877b17be5de7ad05000595ef1d40000000000000000000,0x50000000004806084801112100482,fun m =>
  check_sound m page135 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page136 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2cd5ad22bb285058c7 else (bif i.testBit 5 then 0x8b26b3284e223baac4fa13ef5d449b0909f46c1e4270c121e68c1830 else 0x48ea4e668d1a3d61090214479dbb76891a2b78511e468b31f68a1427))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x4901200478d16200 else (bif i.testBit 5 then 0x10c0428301fbe7af1dba72e1b8000d9ab466c98b05eb96ab54a5427 else 0x4c95223448501f3c74e1b3464c172c50992224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary136 : Boundary := ⟨0x10c86f809df6077b837b17be5de7ad0000a511ef9d40000000000000000000,0x8040000000004806084801112100482,fun m =>
  check_sound m page136 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page137 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xb05a59333240525232 else (bif i.testBit 5 then 0x563a37413b4731283a624227303b3a302842303a322c493c2740275b2930463b else 0x34284d3d2f4938494c292121212f4c2e1f1f6527451e202144421f42341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x911e3450110043 else (bif i.testBit 5 then 0x850603f7cf5e3b7401cb86ed9ab466c988060bd72d58ad529509d325 else 0x488c0224280f9e0074e1b3464c162a4c910003868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary137 : Boundary := ⟨0x887e90fdfe077b877b17be5defad0069b515af9d40000000000000000000,0x800000000004806084801112100482,fun m =>
  check_sound m page137 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page138 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xbab8b759525251515155414141 else (bif i.testBit 6 then (bif i.testBit 5 then 0x393942313139303b5c5b4242313b3142345b533031303442661e422765383843 else 0x3b3c2031662e3b2929455c5f3b3d30663b30434a5b2828314731313b3b3b653b) else (bif i.testBit 5 then 0x4249344949274d38385b615f31613838384c4a303834342238383434342f273b else 0x2730342021221e202143422828282226221f42341f271e261e66261f222f2b0b)))) 8 (i%32),fun i => digit ((bif i.testBit 7 then 0x8c8b8a89888786858483 else (bif i.testBit 6 then (bif i.testBit 5 then 0x8281807f7e7d7b7a797877007675740073720071706f6e6d006c006b006a6968 else 0x67006665006463626100605f5e5d5c005b5a0000595857565554535251504f4e) else (bif i.testBit 5 then 0x4d4c4b4a494847464544434241403f3e3d3c3b3a3938373534333231302f2d2c else 0x2b292726252423222100201f1e1d1b1a191716151412100f0d0c0a0806040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary138 : Boundary := ⟨0x144a3f947ffe237bc7ff07be5defad0defb595ef9dc0000000000800000000,0x4806084101012100482,fun m =>
  check_sound m page138 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page139 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3c59a3224c9 else (bif i.testBit 5 then 0x92ea44876ea4b984ee43c4f098425d15dc598c18bc62dd93684d93c5 else 0x6115829709e3348b957a954b5c2856ad7afc29d5e568a159f408d222))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x45890e100 else (bif i.testBit 5 then 0x10603f7cf403c76e9cb86ed9ab466c98b000bd72d58ad529509d325 else 0x488d121407cf1d386cd193000b952648011203868c16243860a0c001))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary139 : Boundary := ⟨0x10c87f90fffe077b883617be5def2d2ef796902e9800000000000000000000,0x4480608480120a100482,fun m =>
  check_sound m page139 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page140 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc7a90c05a2c944a439240e8a247290d080612017c8c5920914ac63240ec7246 else 0x189146421250c478301a0b88020310ccaa361c17860461a178be561f15868372e8d86442) else (bif i.testBit 5 then 0x188ccbc3b1b0c068301c0d060321d8f8ac2010924be662f9608c3e1e8d0444c269244022 else 0x188d04021248a09829260846022260b45c34148a85627138bc562f158ac4e2f110a04c1f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3dfaf3e3bf6ebd0073e5c7800dfbb680d9ac000d5a7467 else 0xcc032e4c78b0e0bf7aedcb76ac80b15eb550150053a54684f9c026cc) else (bif i.testBit 5 then 0x972a4c88f162428301fbe7af1dba72e1bb66ad003364c57ae00b562b else 0x52a13a64a900234480f1c3668c172c54a13224070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary140 : Boundary := ⟨0x10c87f90fffe077b867317be5def2d2ef796956b8800000000000000000000,0x8480608480120a100482,fun m =>
  check_sound m page140 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page141 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2811685914441100471785b1844d168481643a1585d0ec41 else 0x1343a10c3c0a4200a04309c3c108490a8211342a1702f1542d0e84c190640e03e1582e1582b0c028) else (bif i.testBit 5 then 0x842a0ac2d0ec2b09c3c09c200a44c0bc560f820084490b45f160490b82b0f4221304d0c0320cc2b else 0x19020084420a04c0a4310d02f0ec221142d0b8380a03e0d03009c3409c380d02b0c0380883108c1f))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3971e1bf76d000006cd7a80690003467 else 0xcd94064c78b0e0bf7aedcb768059b15eb00ab529d2a3427ce9b325ca) else (bif i.testBit 5 then 0x93223c68b1214180fdf007af1dba72e1bb66ad19b262bd7005ab15aa else 0x52a13a64a012234280f9d386cc982c54a13224070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary141 : Boundary := ⟨0x10c87f90fffe077b8ad717be5ded2d2ef79691cf1800000000000000000000,0x40480608480120a100482,fun m =>
  check_sound m page141 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page142 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x8e595247 else 0x483a322a315f2d425c582b5f5e1e565c4021385c1f404133221f212342423160) else (bif i.testBit 5 then 0x211f555e3133425e581e3a3a3831495c4d5d28281e1f1f4d4942271f1e665f1e else 0x4961495642224254562b24492643452d2d66221f42342b242b1e382266313430))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x18f161 else 0xc002fdeba02e5bb402c800162b80ad56a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16200870a08080f9ebc76e9cb86ed9ab466c98b05eb962b5201427 else 0x4c95223448501f3c74e1b3400c982e58a93244478e1a2c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary142 : Boundary := ⟨0x14481f147ffa235bc6f707005def2c27beb795ef9cc0000000000000000000,0x400000000000000000004806084101242100482,fun m =>
  check_sound m page142 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page143 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0xd2595257474962411e51331f4a3157201f405d1e1f2261424766363329 else 0x492a34312b31292229343857242d66423139362266333e24344c30392b3d2e28)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xf3beb9e00df6035d33c80c2fbadb2ba80a689c09a5 else 0x9238a181f79d71b69961759551349140f38c2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary143 : Boundary := ⟨0x100a3f147efe237bc6b700305def2d26b69015ef9cc0000000000000000000,0x8000000000000100000004806084101242100482,fun m =>
  check_sound m page143 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page144 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xbb5a59512a2936593234563731494231424131414247332a55 else (bif i.testBit 5 then 0x5d222431203128492063662622201e1f1f1f2134231e1e1f1e1e2a2a5542434c else 0x42562942434a4534245523494a282966221e4c2b2c24341f2c2266282b303027))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0xb15eb55a800053a54684f9c026cc972a480911e300 else (bif i.testBit 5 then 0x114044870a0c07e0003e7af1dba72e1b3568cd93160b96ac56a94a8 else 0x4e99223448501f3c7401c3668c982e54a13224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary144 : Boundary := ⟨0x100a3d147eee233bc6b700005def2c27beb615eb9cc0000000000000000000,0x8800000000000000000004806084101242100482,fun m =>
  check_sound m page144 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page145 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2f327934b2572590c823f772c964b2592c964a45228944a45229144a2512891c9047 else 0x239008e40201049048249248242240e874392490480402111c8231188f872451c9047248) else (bif i.testBit 5 then 0x230c0603a1d0e8723b1c8e47631208e4823a240f47e4220110605e188c460301991c8e30 else 0x1b8c06e36251306c562b0c45029188d8aa2c0f0845056120b46c5c1389c3c28118b03e66))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xfbf3dfaf3e3bf6ebd39f2e3c37eedbb35ea else 0xd3a33e6cb931e2c382fdebb72ddab362bd6ab529d2a3427ce9b325ca) else (bif i.testBit 5 then 0x931e345890e14180fdf3d78edd3970ddb3568cd90062c17ae5ab15aa else 0x50992a3448501f3c70d9a305cb1426488901c3460b12203860a10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary145 : Boundary := ⟨0x80805e80bdf6077b877b0ef61c039d0038b605809540000000000000000000,0x8000080000002000a004484201142100482,fun m =>
  check_sound m page145 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page146 : Page := ⟨fun i => digit (0xa9525139303141456536361e211e2420471f5c27282c49423b5b) 8 (i%32),fun i => digit (0x19c5ed5a00139460f6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary146 : Boundary := ⟨0x807e80bdf6077b877b0ef61c039d0038b605298d40000000000000000000,0x8000080000800000a004484201142100482,fun m =>
  check_sound m page146 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page147 : Page := ⟨fun i => digit (0x121cb3aec6b3f5162455aa78f1f468cfc9930a13b776f0a2) 7 (i%32),fun i => digit (0x359062f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary147 : Boundary := ⟨0xc07f80bdf6077b877b0ef61c039d06329685ef9d40000000000000000000,0x8001000000000000a004484201142100482,fun m =>
  check_sound m page147 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page148 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x70e4490e3f8fa3d7e63716452148591645114466144511445112047 else 0x12059100411044711c49124510c4390e4490e840100290c0310c4400fc410e42a0e830104410e43a) else (bif i.testBit 5 then 0x15c3e190361743a160400e8411043609c2a1083d0c4320c431108270b43b0c4370c0310a44812036 else 0x1585d0c028128300d8391543609c2a0d84909c2d09c3b0b0550ec420a048150660a02b1341f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3af4e7cb8f0dfbb6ecd7ab4e8 else 0xcf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cb9526447) else (bif i.testBit 5 then 0x8c00045890c0428301fbe7af1dba72e1bb66ad193160b962b54a5427 else 0x4c95222427cf1d386cd19305cb1426488901e3860b14244060a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary148 : Boundary := ⟨0x80805e88fdf6077b86730ef600e33c173eb680249800000000000000000000,0x100000000000040010a004484201142100482,fun m =>
  check_sound m page148 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page149 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x2398e1f71645916452148520e4481203b11c40120400e8470e83b else 0x1003e10844114470c4320c4360e03018c3e154420f4661503b0a42b0ac4c0a82d124270ac2807c24)) 10 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b6985d500051349140f38d300289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary149 : Boundary := ⟨0x80805e88fdf6077b835b0ef600e1bc173eb6800c1800000000000000000000,0x100000000000040040a004484201142100482,fun m =>
  check_sound m page149 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page150 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x16aec26d759274ec2e2c else 0x589d628b8ee4c9befddc2711a13b8a790d4c31122b84a1020927a69f)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2aa40a279a5024 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary150 : Boundary := ⟨0xc05e80fff6077b877b0ef600e3bc07beb685298d40000000000000000000,0x100000000000800000a004484201142100482,fun m =>
  check_sound m page150 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page151 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x33aae2c968a2592b0e88e3e2b1689252 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2a94874332a8a0b2341f160a4342389c7c21181607e3a1589cb02a158886855150c05028 else 0x24158502b2b8b06056190b09227158845855158fc60561399864393307c4e271e0d8683b) else (bif i.testBit 5 then 0x108d87632120ec503b1a0b4605f1587c6641331343e2b1f8a05a232c118504911884424d else 0x111243e2726888921f2488ccc211d92446663307c443f0f8883c411a0c462441c0786045)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8d8c8b8a8988878600008584 else (bif i.testBit 6 then (bif i.testBit 5 then 0x838281807f007e7d00007c7b7a7978770076757473007100706f6e6d6c6b6a else 0x69686766650064636261605f5e5d5c5b5a595857560055545352514f4e4d4c4b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a3938363534333231302f2e2d2c2b2a else 0x2928272625242321201f1e1d1c1b1a1918161413110f0e0d0c0b0a0807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary151 : Boundary := ⟨0x10c87f903efa077a87001dee5def9927beb595ef9d40000000000000000000,0x2000000000000000000000006004884201142100482,fun m =>
  check_sound m page151 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page152 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1cc2914492391d1488028 else 0x238c84e64249546c2e2a9547647248d0be5e1412060491d8a4804024124743b1d0ac6231) else (bif i.testBit 5 then 0x248a090281409cca53180ec4e3b138a0c83c2e96c762710884783b2a158683f0f998c428 else 0x1b0d8cc462e92456491a0b4502d1d8b0984d159345627248883e201a0a046233307c441e))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd19f365c800063 else 0xc587000be02f5d0172dda0164058af5aad4a74a8d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f18045890c04280fdf3d76e9cb86ed9ab466c98b05eb96ac54014a8 else 0x4e992a446890a03c74e1b34640182c54a12224078e1a2c5080e14181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary152 : Boundary := ⟨0x10087f10fefe077b80381d6e5defb927beb595ef9d00000000000000000000,0x40000000000000000000000006004884201142100482,fun m =>
  check_sound m page152 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page153 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x34fa3 else 0xd1164a45229144a255209048e391c8e46231180c06c5c1391c92281b1085a27318e87628) else (bif i.testBit 5 then 0x210ec922d2a0f8c63e208ec683b180ec84491b0d86836159085229250c4564c330ac4e49 else 0x330d85a4918934cc281a10c4e2b1a124682b210a040220f884441e0f8883c220f07c4819))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x0 else 0x18705fbd76e5bb566c57ad56a53a5427ce9b3004b9526447011a2c4) else (bif i.testBit 5 then 0x870a0c07e01f007af1dba72e1bb66ad19b262c17ae00b560056a9427 else 0x992a446011203e00e9c3668c972c50992224078e182c4880c10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary153 : Boundary := ⟨0x1194cbf997ffe037b86f72ef65def3d37beb69def9cc8000000000000000000,0x2004484101242100482,fun m =>
  check_sound m page153 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page154 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x20251dff7f5fc4fd3a4e4330cc591645916459164320c8521445114851144290a4551004015440 else (bif i.testBit 5 then 0x1002a0a8480e83a1203a0e821084400c431100310c4200e8300e8301703115431154580c0480c048 else 0x15c280a0280a02709c270f8360d8280d03407c2d0ac4d0ac2d0c020084310884d10c1f0786610849))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed5a3262bd72d58ad529509d325 else 0x488d121407ce9b3464c172c54a13244480f1c3460b1200406080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary154 : Boundary := ⟨0x111481f117ffa035b86f70d005def3827beb595ef9cc0000000000000000000,0x400000000000000000006004884101242100482,fun m =>
  check_sound m page154 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page155 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x25794a516017d5f25f608591485216452148330cc511445114451144320c855104411544110429 else (bif i.testBit 5 then 0xa4470e43911c390e42a0a8410c431104310c421084390c0390c0200c45c0c45c17c3011c3011c57 else 0xa0280a0281542709c300d8360f8340d0270b42b0a02b0b44d080210c42210c1e0784307c6612442))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed9a3362bd72d58ad529509d325 else 0x488d1214078e1b3464c172c54a13244480f1c3460a0024386080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary155 : Boundary := ⟨0x11008bf117efe037b86b700685def3927beb515ef9cc0000000000000000000,0x8000000000000000000006004884101242100482,fun m =>
  check_sound m page155 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page156 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x8922387df187a1d7be1986217 else (bif i.testBit 6 then (bif i.testBit 5 then 0x164591645916459164591645914451148521485214452148510c832154561545515439120560c030 else 0x11c4811c411203b11c470a82a1244012442124481004909c41108410e43a11c3a10457108491083b) else (bif i.testBit 5 then 0xec400f8420f83a0e43a12041110450e83b0f43f0f831110310c83f120310c4300d8310d8310c436 else 0xe03109c3d16038108300d82f0e03010c270a83809c2a1282d1342d0a0280a01f0801f08c2407866)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a5958565554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2b2a2928 else 0x272625242322211f1e1d1c1a1918171615141311100e0d0b0a09080705040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary156 : Boundary := ⟨0x80805e80bdf6077b8bdf0ef600e1bc0e018e802c9980000000000000000000,0x100000004000040000a00448420180a100482,fun m =>
  check_sound m page156 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page157 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x73b346ac8a5260c2 else 0x85124b1bd3185862e983670eaf2f4eaaeb85aa2fa84084f9f4879de1)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0xa279a50248e2 else 0x8607de01d71b6996175950144d245038d30b289206143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary157 : Boundary := ⟨0xc05e80bdf6077b8bdf0ef600e1bc0e018e85298940000000000000000000,0x100000004000800000a00448420180a100482,fun m =>
  check_sound m page157 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page158 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x10c85dbe03007fdc60f06 else (bif i.testBit 6 then (bif i.testBit 5 then 0x82964b2592c964b2592c964b25229148a25229148a451288cc66572a91c8055201047430 else 0x1811c90482110484401d8a45249249048e422391c8227208e88a481c92072402b9087639) else (bif i.testBit 5 then 0x1c8ec723e2392074411f0fc903d261347c3d220c0664d198a05228180c06e301c0b89244 else 0x1b15870582b0ec7031140a06041148a45c271b10c4e2d168c450310f0843c231307ccc34)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x8887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a5958575554535251504f4e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a393837363534333231302f2d2c2b292827 else 0x262524232221201e1d1c1b1a19180016151412110f0e0c0b0a09080605030201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary158 : Boundary := ⟨0x80805e88fdf6077b8bdf0ef61cedbd00719e058091c0000000000000000000,0x80000002000a00448420180a100482,fun m =>
  check_sound m page158 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page159 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x9f595255414239643b52603b5b4049 else (bif i.testBit 5 then 0x485f4943424a3430305c3745623131315e343042303434313b45363638493d36 else 0x63634d4c4d446329292e28284c2929292e272d272e272d282d2820211f1f241e))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x274d992e54901200008f1a2c4 else (bif i.testBit 5 then 0x860214180fc03e7af003b74e5c376cd5a3364c582e5ab15aa52a13a6 else 0x4a911a2008501f3c00e9c006cd19005cb14244078d16244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary159 : Boundary := ⟨0x807e80fdfe077b8bdf0ef61dedbd00719e05298940000000000000000000,0x80000800000a00448420180a100482,fun m =>
  check_sound m page159 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page160 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x93224b990f1bb084c26bb8aa13bc629d842 else 0x719194561762c46909b2954b62dd56ad6c4689d5ad5aa159f408d222)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x33032c7002fbad02caeaa689e6964 else 0x8e28607de75c6da6585c05954d201140e34c2c91c6143001)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary160 : Boundary := ⟨0x10c87f90fffe077b881e1dee5dedb92ef79c902e9800000000000000000000,0x4600488420180a100482,fun m =>
  check_sound m page160 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page161 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x2806eca72a0a61685916459164521485110441 else (bif i.testBit 6 then (bif i.testBit 5 then 0xa455154330cc200c8410c4210d0551085a0b4530e8390c8400e83b0ec421985d108640ec4215c5b else 0xe8400804710841150411243c11422170470c433108311545e1985f128451603f0f0341603f0c021) else (bif i.testBit 5 then 0xa8571883e0c03b0c03009c200a4440ec3b09c2a184381245f17c581083e0f82e0d04d130360c833 else 0xd0310e020084280a05d0d0380d0650882d09c340c4380ac2b0b42d0c02f1242b09c4c088280981f)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8e8d8c8b8a8988878685 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84838281807f7e7d7b7a79007877767574737271706f6e6d00006c006b6a0069 else 0x6867666564636261605f5e5d5c5b5a59585756555453525150004f4e4d00004c) else (bif i.testBit 5 then 0x4b4a49484645444241403f003e3d3c3b3a3938373635343332302f2e2d2c2b2a else 0x2928272625242322201f1e1d1b0019181615141211100e0d0c0a080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary161 : Boundary := ⟨0x10c87f90fffe077b835b1dee5dedb92ef79c956b8800000000000000000000,0x8600488420180a100482,fun m =>
  check_sound m page161 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page162 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcfcccb5951515247475733332930 else 0x302b2828535a6127484741565a594a4a43563342555941413b2934283c3a3a43) else (bif i.testBit 5 then 0x3e2b2b493b3c3c3a30662f4d4955433c3643322e3b54563334314233643e2d2d else 0x3431343b582f3b3f2b31382b3c283e3442302f49273845274c3034283121211f))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1b766bd5a7467cd97263 else 0xc58705fbc0005cb76ac800162bd6aa02a53a4028d09f3a6cc972a4c8) else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86e01b3568cd93160bd72d58ad529 else 0x509d32548011a2407cf1d3868c982e54a13224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary162 : Boundary := ⟨0x10c05e90fff6077b8ad71dee5ced392ef79c84809000000000000000000000,0x2010600488420180a100482,fun m =>
  check_sound m page162 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page163 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x1bea0c59164511485710032108340ec60 else (bif i.testBit 5 then 0x14c3f120480c430104380f82a0cc3109c56158420c06509c4810c31160640a0341944a10c291343b else 0x1206618c3c0ec280f836124290ac2b0f0270d0360d02a0bc4a0c034198270ac310b4280ac1f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x1325ca93223c68b12180 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c376cd4034660193160bc02e5ab002b54a4028 else 0x4e992a446850003e78e9c3664c002e54a13224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary163 : Boundary := ⟨0x887e90fdfe077b8ad71dee5ded392e779c80249800000000000000000000,0x40010600488420180a100482,fun m =>
  check_sound m page163 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page164 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x910a63982a5056777e64046d98d53e9f13b66c10b9 else (bif i.testBit 5 then 0xac9df3672ee029b0e1da766c2ab8cb258366d22129532a0b662ed441 else 0x4f2613b8508fb150c611f6290f213cc521e4698f493f26de1448b32b))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x57ad56a00a600052a3427ce9b325ca93223c6 else (bif i.testBit 5 then 0x8b121c28301fbe00f5e3b74e5c376cd5a3364c40305e0172d58ad529 else 0x4e992a446890a03c74e1b3464c172c54a12203c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary164 : Boundary := ⟨0x944bf813df6037b93df2ef61c019d1debbc8def99c0000000000000000000,0x8000000000000000a004484101812100482,fun m =>
  check_sound m page164 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page165 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x878559595151563248303a3a3947322a2729302e5d2f else (bif i.testBit 5 then 0x3227575c303d2c482065653b3b284a292949494940272c543b305c62412c6131 else 0x2843312b364a424266313b2054614242421f2b49431e20211f491f242b1e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0xab529d2a3427ce9b30000972a4c88f18045 else (bif i.testBit 5 then 0x890e14180fdf3d780003b74e1bb66ad19b262bd72d58ad50052a13a6 else 0x4a911a1407cf1d0070d9a3260b962a50911203868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary165 : Boundary := ⟨0x9409e897ff6037b93df2ef600e1bc1defbc8ded99c0000000000000000000,0x100000000000000000a004484101812100482,fun m =>
  check_sound m page165 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page166 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x80e619765c9664d9324b7fa54 else (bif i.testBit 6 then (bif i.testBit 5 then 0x148521445216459164591645911c4711c51144521485114848120411244115839120561544110442 else 0x1004211c3b11c471203110c3a1043a1244810049124320e8390e439104470e8410e8470e4481903a) else (bif i.testBit 5 then 0x120421003e1083b108280a0270a84d0e8441143a1043a09c2c09c3c0c4320fc450f0581602f0c436 else 0xc4311542f0a038160380e05807c200c0300c03008c270a8270a85d0b02e0c0280c41f0d82407866)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c004b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a39373534333231302f2e2d2c2b2a28 else 0x272625242221201f1e1d1c1b1a18171614131211100f0d0b0a08070605040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary166 : Boundary := ⟨0x101009e813df6037b93df0dee00e1b80d01ad802c9980000000000000000000,0x1000000040000400006004884101812100482,fun m =>
  check_sound m page166 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page167 : Page := ⟨fun i => digit (0x8c52513a2728484a2f2f1f5c1f2321401e5d30313642493b61) 8 (i%32),fun i => digit (0xc5ed5a4c128c00f6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary167 : Boundary := ⟨0x1409e813df6037b93df0dee00e1b80d01ad84a598c0000000000000000000,0x1000000040010000006004884101812100482,fun m =>
  check_sound m page167 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page168 : Page := ⟨fun i => digit (0x105d5755554317906ad6ac7cfa43c7924285264bb776f0a2) 7 (i%32),fun i => digit (0x340ce2f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary168 : Boundary := ⟨0x140bf813df6037b93df0dee18c5390d01ad85ef99c0000000000000000000,0x40000000040000000006004884101812100482,fun m =>
  check_sound m page168 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page169 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x183a2d10cc6633164b25929148a432190c8663319960b057 else 0x2390062491b90c50301d09c743b180ec84312111c84471c0ec984d1e0a05243170b03c26)) 9 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b69961759551349140f38d30b289207143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary169 : Boundary := ⟨0x101009e917df6033993df0dee5cedb900699d05000140000000000000000000,0x800000021006004884101812100482,fun m =>
  check_sound m page169 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page170 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x525a93cbfcd66933 else (bif i.testBit 6 then (bif i.testBit 5 then 0xa0998a25229164b25933164825128944a4522c94866481d1548e40290c880491c9209042 else 0x2b0ccaa392412482471995c8e3a201947445240d08448211048a5c1d8e47231201247444) else (bif i.testBit 5 then 0x26158823e1f91462281c8cc6647220c066601809c9231210c06e471c0e8a8661d8d8ac30 else 0x1a0bc6849188eccc302f8e0a8661e11c76301a1289841140a050291889c5843178784223)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f5e5d5c5b005a59585700565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434241403f3e3d3c3b3a39383735343331302f2e2d2c2b2a2928 else 0x2726242321201f1e1d001c1b1a19181614131211100f0e0d0c0a080705040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary170 : Boundary := ⟨0x101009e917df6016b93df0dee5cedb90068bd018001c0000000000000000000,0x800000028006004884101812100482,fun m =>
  check_sound m page170 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page171 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x60b725ce253958b94ec1a5b else 0x60d9431778d3b4797183094b1c38987d065cb291af92c5021847e19e)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2cac0a80a689e6964 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary171 : Boundary := ⟨0x100be817dfe037b93df0dee1dedb90069bd04a598c0000000000000000000,0x800010000006004884101812100482,fun m =>
  check_sound m page171 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page172 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xa3a2 else 0xa159595952525256333333303029292927273057313121211e3434315a2d3043) else (bif i.testBit 5 then 0x3b27665e422830342020493b271e423c66662e66273c432b4a2b284334284342 else 0x3449342b422b2e4a662220221f21221e1f34661f221e2222341e1f2b240b0e11))) 8 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x0 else 0x18705fbd76e5bb566c57ad56a53a5427ce9b325ca90023c68a02200) else (bif i.testBit 5 then 0x870804180fdf3d78edd3970d9ab4000198064c582f00b968058ad529 else 0x509d325488d1210080f9e3a70d9a305cb14264480e1a2c4870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary172 : Boundary := ⟨0xd46bf8d7ffe237bd7ffabde1defb50ef79a8bdf5bc0000000a00a80000000,0x840510400100a100482,fun m =>
  check_sound m page172 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page173 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x668b251 else 0x2b11c98492c958524124954aa512010850491c9947220198a882271989c4631209086031) else (bif i.testBit 5 then 0x148e4503a188d88057188b876301d8ec5027138c47649320d89030180c07831211086e36 else 0x1d89c82201007c763c1b9083c4c121083c1e108b8941e118903e490f924b66111088cc2b))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3161 else 0xc17c05e0002edc016ed00b362bd6aa02a53a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f7cf5e3b74e5c376cd5a3300c98b05eb96ac56a94a8 else 0x4e95223448501f3c74d803464c172c54a12223c68c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary173 : Boundary := ⟨0x944bf813df6037b977b2bde1c03951debb98bdf5b40000000000000000000,0x80000000000000008405104801112100482,fun m =>
  check_sound m page173 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page174 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x7ec1669478f524515325cb9 else (bif i.testBit 5 then 0x5ee5ebb8175ec2627ddc250c1049509d3b9829d82963098328edb0b2 else 0x8d313b78cddbb056def2076b972e3f0af2b98790209524f49567f322))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x992e54900024008f1a2c4 else (bif i.testBit 5 then 0x870a0c07e01f3d78edd3970ddb3568cd93160bd72d58ad529509d325 else 0x488d121407cf1d386cd19305cb15284c910003868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary174 : Boundary := ⟨0x9409e897ff6037b977b2bde00e3b41defb98bdd5b40000000000000000000,0x1000000000000000008405104801112100482,fun m =>
  check_sound m page174 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page175 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x19756164b251289549247201249241 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2b90092331c9488848188ec62561c958723b2b1046062209546255180e8aa42221588439 else 0x180e470311d17460271c8ec763b1d8ec603b1e158765e228a47649188a060281b0c45036) else (bif i.testBit 5 then 0x1e0d86c4a18928602d1b0b44e30168a05020100b86028139284e2e138a85a1e320d85a37 else 0x140dc50371389c6e270f87c401e0f084501e108904623120b8481e0f87cb66111088cc2b)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8c8b8a8988878685008483 else (bif i.testBit 6 then (bif i.testBit 5 then 0x820081807f7e7d7c7b7a0079007800007776007574737271706f6e6d6c6b6a else 0x69686766650064636261605f5e5d5c5b5a005900005857565554535251504f4e) else (bif i.testBit 5 then 0x4d4c4b4a494847464544434241403f3e3d3c3b3a380036353332312f2e2d2c2b else 0x2a29282725242321201f1e1d1c1b1a191817151412110f0d0b09080706040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary175 : Boundary := ⟨0xc463f843df6237bc77b8bde1c039517bab38bdf5b40000000000000000000,0x80000000000000008405104201142100482,fun m =>
  check_sound m page175 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page176 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x71cb251241489240308e874321d0fc7642 else 0x1c0c48c5f209008e301810480312b9245232210a86029261084e271d8a476281d9145829) else (bif i.testBit 5 then 0x30958785d1e174645c158c450311b09c6c5e248c05a36140a0c62d249284e4a180b45630 else 0x158b894371b8a04e2e138ac982e0f87c405e140dcbc2411880401e108783c241587ccc22))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x376dd80358001ab4e8cf9b280 else 0xc98f100c382fdebb72dda0166c57ad56a53014a8d09f3a6cb94024c8) else (bif i.testBit 5 then 0x8f1a2c486021417ef9ebc76e9cb86ed9ab466c988060bd68058ad529 else 0x50013a64a911213e78e9c3668c982c54a13224078e1a2c4870c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary176 : Boundary := ⟨0xc421e8c7ff6237bc77b8bde00e3b417beb38bdd5b40000000000000000000,0x1000000000000000008405104201142100482,fun m =>
  check_sound m page176 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page177 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x286168591204714841 else (bif i.testBit 5 then 0x1083210461110310c4420e842078331043f0ec220c02111830078240782410846080560803a0c04d else 0xe8550f4300e8370883a0ec3b0ec341983c16c610882a0d034088660b0300d01e09c2a0882c08c1f))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x2345890e141 else (bif i.testBit 5 then 0x101f8000f9e8078edd3970ddb3568cc03262c17ae5ab15aa52a13a6 else 0x4a911a24280f9e3a70d9a3260b962a50992203c70c14244070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary177 : Boundary := ⟨0x10c87f80bdf60673877b1bde5de7b509000993df1b40000000000000000000,0x48000000004805104801112100482,fun m =>
  check_sound m page177 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page178 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2cd5ad22c3285058c7 else (bif i.testBit 5 then 0x8b26b3284de23baac4fa13ef5d44990909f46c1e426ec121e68c1830 else 0x48ea4e668d1a3d61090214479dbb76891a2b78511e468b31f68a1427))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x4901200478d16200 else (bif i.testBit 5 then 0x10c0428301fbe7af1dba72e1b8000d9ab466c98b05eb96ab54a5427 else 0x4c95223448501f3c74e1b3464c172c50992224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary178 : Boundary := ⟨0x10c87780adf6077b857b1bde5de7b500012911df5b40000000000000000000,0x4040000000004805104801112100482,fun m =>
  check_sound m page178 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page179 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xb15a59333240525232 else (bif i.testBit 5 then 0x563a38413b4731283a624227303b3a302842303a322c493c2740275b2930453b else 0x34284d3d2e4937494c292121212e4d2e1f1f6427451e202144421f42341e6622))) 8 (i%32),fun i => digit ((bif i.testBit 6 then 0x911e3450110043 else (bif i.testBit 5 then 0x850603f7cf5e3b7401cb86ed9ab466c988060bd72d58ad529509d325 else 0x488c0224280f9e0074e1b3464c162a4c910003868c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary179 : Boundary := ⟨0x887e90fdfe077b877b1bde5defb50069b9139f5b40000000000000000000,0x800000000004805104801112100482,fun m =>
  check_sound m page179 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page180 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xa3a91164591485210056078480804115440 else (bif i.testBit 6 then (bif i.testBit 5 then 0x120211044210425090421245e0e8570e85f0ec390ec570c82a0e8320e4390ec3d154300b0660c430 else 0xc8300c43110431084420dc380ec31198370cc380782008c470f0310c0490c03a0c4300941e17057) else (bif i.testBit 5 then 0xec300ec250ec31080200c443108310c4341083112438078421083b0e03808849108420d05b18422 else 0x184240d03408c5b184220c0221983408c30094221983c0d02207c3409c2a124280a02c1282707c2e)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8d8c8b8a8988878685000084 else (bif i.testBit 6 then (bif i.testBit 5 then 0x83828180007f7e7d7c007b7a790000787700767574737271706f6e6d6c006b6a else 0x69686766656463620061605f005e5d5c5b5a595800575655545352504f4e4d4c) else (bif i.testBit 5 then 0x4b4a494847464544434241403f3e3d3c3b3a3837363534333231302f2e2d2c2b else 0x2a002928272625242321201f1e1c1b1918171513110f0e0d0c0b0a0807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary180 : Boundary := ⟨0x144a3f843df6237b83df8bde5de5b50d01a993df5bc0000000000000000000,0x40000000004805104101812100482,fun m =>
  check_sound m page180 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page181 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x12addd3ee502162ee4c98e7dcb4 else 0x611e3b2927982850ed429850d831709d82e62d2132611f2c07b71831) else (bif i.testBit 5 then 0x6101c4242850a178c1d9e770e1a33c7905e790a15c8572f313c81054 else 0x92810498ab21ca3d31bdb3d297433e7da1f3ea14a8530962e689f322))) 7 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xddb766bd40000001a7467 else 0xcd97263c58705fbc02edc0002ddab35eb54a602951a0027ce9b325ca) else (bif i.testBit 5 then 0x93223c68b121c28301fbe7af003b72e1bb66ad19b262c17ae5ab15aa else 0x52a13a64a91180420101f3a70d9a3058a12203c70d182c4870c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary181 : Boundary := ⟨0x40a3e947dfe237b83df8bde5dedb50069b9139f5bc0000000000000000000,0x800000000004805104101812100482,fun m =>
  check_sound m page181 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page182 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x3cd9a3224c9 else (bif i.testBit 5 then 0x9321d4874ee4b9770a43c849d8428cbddc69ac583c62e1b3284d93b0 else 0x8d198294ede2b48cbb22954b5ba856ad72ec29d5e468a159f408d222))) 7 (i%32),fun i => digit ((bif i.testBit 6 then 0x45890c042 else (bif i.testBit 5 then 0x10603f7cf403c76e9cb86ed9ab466c98b000bd72d58ad529509d325 else 0x488d121407cf1d386cd193000b952648011203868c16243860a0c001))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary182 : Boundary := ⟨0x10c87f90fffe077b88361bde5def352ef79a901e5800000000000000000000,0x4480510480120a100482,fun m =>
  check_sound m page182 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page183 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xc8294c05a2c944a439240e8a247290d08061201788a5920918ac63240ec7245 else 0x189186421250c478301a0bc8020310ccaa361b97c60451a17cbe561f95868382e8d86442) else (bif i.testBit 5 then 0x188ccbc3b1b0c068301b8d060321d8fcac2010924bc662f15c8a3f1e8d0444d269244022 else 0x188d04021248a09829268846022268b45c34148a85627138b8562e158ac4e2e110a04a1f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3dfaf3e3bf6ebd0073e5c7800dfbb680d9ac000d5a7467 else 0xcc032e4c78b0e0bf7aedcb76ac80b15eb550150053a54684f9c026cc) else (bif i.testBit 5 then 0x972a4c88f162428301fbe7af1dba72e1bb66ad003364c57ae00b562b else 0x52a13a64a900234480f1c3668c172c54a13224070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary183 : Boundary := ⟨0x10c87f90fffe077b86731bde5def352ef79a935b4800000000000000000000,0x8480510480120a100482,fun m =>
  check_sound m page183 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page184 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2821685914441100471785b1844c168481643a1585d0ec41 else 0x1303a10c3c0a4200a04309c3c108490a8211302a1702e1542d0e84d194650dc3f1582f1582b0c028) else (bif i.testBit 5 then 0x842a0ac2d0ec2b09c3c09c200a44c0b8560fc20084490b45e15c490bc2b0f4221344d0c0320cc2b else 0x19420084420a04c0a4310d02e0ec221182d0b8370a03f0d03009c3409c370d02b0c0370883108c1f))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3971e1bf76d000006cd7a80690003467 else 0xcd94064c78b0e0bf7aedcb768059b15eb00ab529d2a3427ce9b325ca) else (bif i.testBit 5 then 0x93223c68b1214180fdf007af1dba72e1bb66ad19b262bd7005ab15aa else 0x52a13a64a012234280f9d386cc982c54a13224070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary184 : Boundary := ⟨0x10c87f90fffe077b8ce71bde5dee352ef79a91cf1800000000000000000000,0x20480510480120a100482,fun m =>
  check_sound m page184 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page185 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x8d8a5959513a3227342d29302a32 else 0x6051586348486049495c3b3027613b2b3427293c574c4a281f20232422314243)) 8 (i%32),fun i => digit ((bif i.testBit 5 then 0xb6caeaa689e69648e2 else 0x8607c079d71b6996175955134913ce34030a248180103081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary185 : Boundary := ⟨0x144a3f947ffe237bc0368bde5def3527beb3901e5800000000000000000000,0x44805104101242100482,fun m =>
  check_sound m page185 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page186 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x35757aae9964b2592c9488241288e46633208ec624024120a85b2111c7239 else 0x229087a571897c6066308c4a634208dc7434180d86042190f040342b0d876471a154bc24) else (bif i.testBit 5 then 0x2b0d0c6612b0c466552b080425c1b8d060321d95444492f198bc57228f06055261289220 else 0x110c4683b24928522825084603c250b05a34148a85627138b8562e158ac4e2e110a04a1f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1ebcf8efdbaf4e7cb8f0dfbb66bd5a7400cf9b2e4 else 0xc78b080c002f80bd76e5bb566c57ad56a53a54684f9d3664b0128049) else (bif i.testBit 5 then 0x911e345890e14180fdf3d78edd3970ddab466c98b000bd72d00b15aa else 0x529d32548011a2427ce9c3664c172c54a13224070d18284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary186 : Boundary := ⟨0x144a3f947ffe237bc6738bde5def3527beb3935b4800000000000000000000,0x84805104101242100482,fun m =>
  check_sound m page186 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page187 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xd736db1d529144a259 else 0x288e47251198a452561a09c8020100e842211d980562b21198ba5f1514ca8401011c403b) else (bif i.testBit 5 then 0x2490c444910920602d2e198803d2688056211510c58651109c40291d90cae3418178ae3c else 0x2e108623c190cc565e218dc9434160d0604c2089c6e34138c460371590c622e110a0461f))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcf9b2e4 else 0xc78b0e0bf7aedcb766c57ad56a53a5440509e0004e9b325ca93223c6) else (bif i.testBit 5 then 0x8b121c28301f807cf5e3b74e5c376cd5a3364c582f5cb562b54a5427 else 0x4c95223448501f3c74e1a3260b962a4c911203c68c16284070c10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary187 : Boundary := ⟨0x144a3f947ffe237bc4e78bde5dee3527beb391cf1800000000000000000000,0x204805104101242100482,fun m =>
  check_sound m page187 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page188 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x117bac54b259 else (bif i.testBit 5 then 0x33148a2592a9547448239689239288e876561d9248e41201849a61221148241208cc6658 else 0x231186238248c462301c0c06066268d86c29158a44e271709c562b168ac5c28140784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x2243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c376cd5a3364c582f5c0168058ad529509d325 else 0x488d080407cf1c3668c982e58a9426488901e3868c16284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary188 : Boundary := ⟨0x88c05e80bdf60673877b1bde1c039517ba3385000540000000000000000000,0x8000000000002400a005024201142100482,fun m =>
  check_sound m page188 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page189 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcac72e71b8b442230f2c964b2592c964b25929144a25128944a452241048e41 else 0x1d15480472390092401d92084481d91c8047209248e411e8e48239200e89046140f0742e) else (bif i.testBit 5 then 0x1e11c76391c89c943d1412898411e8fcac31181785029228c0665818110662c180d86029 else 0x148e0ac372b8c44e58188c48266188c05042171046c2d30990842715984cc37158784224))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8 else 0xcf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a480) else (bif i.testBit 5 then 0x911e345890e14180fdf3d78edd3970ddb3568cd93160bd72c56a5427 else 0x4c952234484f9e3a6cd19305cb15284c911203c70c14244070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary189 : Boundary := ⟨0x88c05e80bdf6056b877b1bde1c039517bab383000340000000000000000000,0x8000000000002800a005024201142100482,fun m =>
  check_sound m page189 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page190 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x2338a62889e2e8b4591645916459198511445214851 else 0x1645715c39120550e84711c3b11c41170491244810042148641044111c3a0e45710842108400fc3b) else (bif i.testBit 5 then 0x120470e83a114461204015c4a0f03d0c432130460c4620c4310dc310c4300ec360d8560d8360d03f else 0xc0300c0300d83609c2a09c3418c630b02e09c29130280a02e0a02d1982b09c340a02b1341f08025))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1c37eedbb35ead3a33e6 else 0xcb931e2c382fdebb72ddab362bd6ab52980a54684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f00f9ebc76e9cb86ed9ab464c582f5cb562b54a5427 else 0x4c911a24280f9e3a70d9a305cb1500509111e3868c14244060a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary190 : Boundary := ⟨0x80847e88fdfe077b86731bde1def35173eb38030c800000000000000000000,0x40010a005024201142100482,fun m =>
  check_sound m page190 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page191 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x8bdc18d1f37d466164521485916452144511483a15447 else 0x120551704012449100520e8410e43a1203b1083a0ec4716442180391044210039150490e84411c44) else (bif i.testBit 5 then 0xf0490c4310c44c0c8550e0340c4420c03d0c437160340c030110270a830178300c4340ec2c09c30 else 0x124360dc3f1782e0d04d18c4c0f42809c270a42a0a0660b82e0a02d0dc2b0ac270d0280ac1f07c1e))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x71e1bf76dd9af569d19f365 else 0xc98f161c17ef5db96ed59b15eb55a94c052014684f9d3664b9526447) else (bif i.testBit 5 then 0x8d16243850603f0001f3d78edd3970ddb3568cd93160b96ac56a5427 else 0x4c95223448501f3c74e1a3260b962a50992203c70d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary191 : Boundary := ⟨0x80847a88fdde077b877b1bce19efb5173eb38000c600000000000000000000,0x48000a005024201142100482,fun m =>
  check_sound m page191 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page192 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0xce164a24724948a456200c864521d91c8e47 else (bif i.testBit 5 then 0x1f8ec76291f8c09249138c06231150ec6241138b492271f89c5241188a46029261106241 else 0x220c45637211088442211986854308aca8612b89c5666158dc5634170d05c28140784225))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x13e74d9800000972a4c88f1a2c4 else (bif i.testBit 5 then 0x870a0c000fdf3d78edd3970ddb3568cd93100c17ae5ab15aa00a5427 else 0x4c95223448501f3c74e1b3464c172c54992203c70c00284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary192 : Boundary := ⟨0x10c05e90fff60339877b1bde5cefb527be9386000640000000000000000000,0x21006005044201142100482,fun m =>
  check_sound m page192 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page193 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0xcf1647230 else 0x1b9249252290c4a647238c86441208ec824723948663a1d0ec7655188a44e56249248e57) else (bif i.testBit 5 then 0x170b8aa47189047655190b09029220c49249180ec922e211088438188c876641a184c24d else 0x168c04e661a0d0684418908522a158ac8442158ac5c2e2a184cc27160ac6e281a07c3e1e))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x18f161 else 0xc000000017c05ebb72ddab362bd6ab529d2a3427ce9b325809526447) else (bif i.testBit 5 then 0x8d14044870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a8 else 0x4e99223448501f3c74e1b3464c172c50992224078d18284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary193 : Boundary := ⟨0x10405c90fbf6077b877b1ade5cefb526beb38000c600000000000000000000,0x820006005044201142100482,fun m =>
  check_sound m page193 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page194 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x1cb7268a164591645114451100401543a else (bif i.testBit 5 then 0xe8480c4310e83010832154310c03b0c031194420f44409c540a83b0ec490d04c0f042108420dc37 else 0xec490dc3b12029124270d0621282c1202e0ac290a8620a0660a03c0d04809c660a02b1341f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x264b95264478d16243 else (bif i.testBit 5 then 0x850603f7cf003b74e5c376cd403466c98b05eb968058015aa52a13a6 else 0x4a911a24280f9e3a70d9a3260b962a509111e3868c14244060a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary194 : Boundary := ⟨0x887e90fdfe077b856b1bde5deeb5273eb380249800000000000000000000,0x400206005044201142100482,fun m =>
  check_sound m page194 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page195 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x28b72a8716459 else 0x1643a144520c0410e8321003015c511505c14432154340e451120551205e0fc39104480c4480c454) else (bif i.testBit 5 then 0xe0400c4441343010047124440ec390d0300ec3b09c420fc580d04916c2c1246515431108570ec34 else 0x154480dc540dc421983c128640d0490a82b09c290a4340ac2e0b827198270ac2b130280a01f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x3263 else 0xc58705fbd76e5bb566c00ae00056ab529d2a3427ce9b325ca9322380) else (bif i.testBit 5 then 0x8d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a5427 else 0x4c95223448501f3c74d9a3260b962a50992223c70c16240070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary195 : Boundary := ⟨0x887e90fdfe077b835b1bde5dedb5273eb380145800000000000000000000,0x400406005044201142100482,fun m =>
  check_sound m page195 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page196 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x316128f493ec143478b733168ed3b4 else 0x6cc1b3b4e9d8a878b97365b9a1ab569da4250ad59f3f98f344891119)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0xc00beeb6caea0290280279a5 else 0x9238a181f79d71b6996005d65534913cd30b2891c6144081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary196 : Boundary := ⟨0x1194cbf997ffe037b86f72bde5def3537beb3977bce48000000000000000000,0x2005024101242100482,fun m =>
  check_sound m page196 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page197 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0xc250a7d3da54de7136a3604b259 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2c944b2592c964a45928944a24828944a452239488e411d124ae552011c7455249007640 else 0x2412084481811c7447208e492492390466491e0e4803a1d0e8904624104823c23994823b) else (bif i.testBit 5 then 0x1d8e4723b21100944c0f08482411e8fc823a140a05223219146033218fc582c2f0c06036 else 0x2e0c03e1f140dc6e572b8dc3c2e188c4623112878421e1095846251887c60281b0b44e66)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8b8a else (bif i.testBit 6 then (bif i.testBit 5 then 0x898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a else 0x696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d004c4b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a3938363534333231302f2d2c2b2a28 else 0x27262524232221201f1e1c1b1a18171614131211100f0d0b0a08070605040201)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary197 : Boundary := ⟨0x101009e813df6037b86f72bde1c03150038b30680d6c0000000000000000000,0x80000800000020006005044101242100482,fun m =>
  check_sound m page197 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page198 : Page := ⟨fun i => digit (0x35a59208783e47288e47227148a44e2e141789a252b0c460361d9248461) 9 (i%32),fun i => digit (0x19c5ed5052728c1ee6b16941cc520c41) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary198 : Boundary := ⟨0x1409e813df6037b86f72bde1c0315052ab18680d6c0000000000000000000,0x80020000000020006005044101242100482,fun m =>
  check_sound m page198 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page199 : Page := ⟨fun i => digit (0x5ebd7183074eae5daca142d4e9d6bb77264c285530ab) 7 (i%32),fun i => digit (0x62f6ad2728c1ee6b16a4a0e629061) 5 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary199 : Boundary := ⟨0x1409e817ff6037b86f72bde18c73107beb38680d6c0000000000000000000,0x40000000000000020006005044101242100482,fun m =>
  check_sound m page199 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page200 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x20495a55198661985916459148330cc330c8320c85815c5715455 else 0x120411044910831104301081f0f0300783b0f0311203b10c37120301304d0ec1f0803c0942309c2e)) 10 (i%32),fun i => digit ((bif i.testBit 5 then 0xd33cb1c2fbadb2baa9a279a5923 else 0x8a181f79d71b69961759551349140f38d30b289207143081)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary200 : Boundary := ⟨0x10108be813df6033986f72bde5de7350600028034ce80000000000000000000,0x42000400006005044101242100482,fun m =>
  check_sound m page200 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page201 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x29297a0196a5093e4e98859164591985916459 else (bif i.testBit 6 then (bif i.testBit 5 then 0x1983a1445116451148521643011c410cc570e44814832124400c8470ec4715856100471604912040 else 0xc8481043915c4111c3a0d03b0ec3a0fc47190421003f0c0391043d134491543a114460fc2710032) else (bif i.testBit 5 then 0xc8411203d0c4321802d10c490c0310ec310dc480c04216c66108420d8560c4310e8340e8490c042 else 0xdc3015c370c05b1982a0d03c0c43c0d02c198270a8270a8431202c0b04a1341f07c1f0801e08c25)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x8e8d8c8b8a8988 else (bif i.testBit 6 then (bif i.testBit 5 then 0x87868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f005e5d5c5b005a595857565554535251504f4e4d4c4b4a) else (bif i.testBit 5 then 0x494847464544434200413f3e3d3c3a393837363534333231302f2e2c2b2a2827 else 0x26252400232221201f1e1c1b1918171615141312110f0d0c0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary201 : Boundary := ⟨0x10108be813df6027386f72bde5de73503000380349e80000000000000000000,0x48000400006005044101242100482,fun m =>
  check_sound m page201 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page202 : Page := ⟨fun i => digit ((bif i.testBit 5 then 0x60a92606241918403cc5a54 else 0x62d8fb0858cf3486a58b150b1bb798b3164c9291a592c14aa76a1e27)) 7 (i%32),fun i => digit ((bif i.testBit 5 then 0x2cac0a80a689e6964 else 0x8e28607de75c6da6585d655401349140f34b2892071840c1)) 6 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary202 : Boundary := ⟨0x100be817dfe037b86f72bde1def35052ab18034de80000000000000000000,0x20000000400006005044101242100482,fun m =>
  check_sound m page202 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page203 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x5a9f5697cda1f1677b92090482412090482411c8e472391c8e47239008040201008040 else (bif i.testBit 5 then 0x201048241209048241208e8743a1d0e8743a1d0e472391c97cba5f2f15cb0572c158ae56 else 0x2b0a06030180bc70361b09c5028188c05a2f138dc4e28188c45c1e1087848260f9985634))) 9 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed59b15eb96ac56a94a84e992a4 else 0x46890a03e78e9c3668c982e58a94264880f1c3460b1424386080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary203 : Boundary := ⟨0x88c05e88fff6077b8bdf1bde1cedb50ef79a8700c340000000000000000000,0x2000a00502420180a100482,fun m =>
  check_sound m page203 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page204 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2127aa117a6107a20f79c481204812048120481204711c4711c4711c4711c40100401004010040 else (bif i.testBit 5 then 0x100411044110441104411043a0e83a0e83a0e83a0e8390e4390e45e17c5d1745815c581605615857 else 0x15c270c4310c42f0e0360d8300c0300c03109c2a09c370b42e0a0280a01f07c2009025078660d02b))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8 else (bif i.testBit 5 then 0x8f1a2c4870a0c07ef9ebc76e9cb86ed59b15eb96ac56a94a84e992a4 else 0x46890a03e78e9c3668c982e58a94264880f1c3460b1424406080c101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary204 : Boundary := ⟨0x80847e88fdfe077b8bdf1bde1dedb50e779a8038cb00000000000000000000,0x40000a00502420180a100482,fun m =>
  check_sound m page204 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page205 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x6459c602c964a452 else (bif i.testBit 6 then (bif i.testBit 5 then 0x2b1205259238acaa4029924b24524104745e2b8ec94572b908785d2b0c482322b0ecaa2d else 0x189046627188a8ae3d2b0ac88311e9987637138b4ac2713908843826904783014904622b) else (bif i.testBit 5 then 0x210d0c2581c15c8631220c482662219868341a0c06034211088430180a4542b138dc6e27 else 0x2a18456371b8ac5c2b1a0d0562b330d06827170c45c34170c450281407c3e1e108784626)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x8685848382 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f007e7d7c7b7a7900787776750000747300007271706f6e6d6c6b6a6900 else 0x686766656463006261605f5e5d005c005b5a595856555453005251504f4e4d4c) else (bif i.testBit 5 then 0x4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c else 0x2b2a2928272524232221201e1d1c1b191816151300110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary205 : Boundary := ⟨0x10c05e90fff6077b8bdf1bde5cedb52ef79a8680d2c0000000000000000000,0x2000600504420180a100482,fun m =>
  check_sound m page205 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page206 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x27f164511544810051 else (bif i.testBit 6 then (bif i.testBit 5 then 0x18043124631083412042120421245e0c03b0e44715c3b1203d0e4431303b128321143f1283109c31 else 0xdc420d062160310c4621082f0c0290b4300ec3d0cc3f16038160430c03b0bc440c43d0c0300c03b) else (bif i.testBit 5 then 0x1944a0dc3c194300dc3809c2a0d03d1903c0c44a0ec37190650b4660fc290a43409c4d0f4310a429 else 0xd02a0ac271982e0e03f0d0271982b0b82b0ac271982b13027134280ac280a01f0801f080230941e)))) 10 (i%32),fun i => digit ((bif i.testBit 7 then 0x868584838200 else (bif i.testBit 6 then (bif i.testBit 5 then 0x81807f7e7d7c7b7a797877760075747372000071706f006e6d6c6b6a else 0x69680067006564636261605f5e5d5c005b005a595857565554535251504e4c4b) else (bif i.testBit 5 then 0x4a494847464544434241403f3e3d3c3b3a393836353433323130002f2e2d2c else 0x2b2a29272625242322201f1e1d1b1a181715001300110f0d0b0a090807050301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary206 : Boundary := ⟨0x887e90fdfe077b8bdf1bde5dedb52e779a8034da80000000000000000000,0x40000600504420180a100482,fun m =>
  check_sound m page206 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page207 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x343a0cf964b25929144a2562b1588e4723924924930180c041198cc9048241085028 else 0x188c4623b178b88442210f04e272190c8628180c0944a250bc763b180dc6030138f07865) else (bif i.testBit 5 then 0x250ec623b1d8c082413212478641e0f06e42210a4542814930504d141986231188a05e66 else 0x140bccc28170d03c210f09c68271a09c5c24130ac562b0f87c3e20158904a660f0d04419))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1f7e7bf5e7c77edd7a73e5c786f000006edbb35ead3a33e6 else 0xcb931e2c382fdebb72ddab362bd6ab529d2a3427ce9a0264b9526400) else (bif i.testBit 5 then 0x11e345890e14180fdf3d78edd3970ddb35680198064018b05eb5600 else 0x54a40284e992a4468501e3a6cd182e549911e3868c16284070a10101))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary207 : Boundary := ⟨0x1194cbf997ffe037b93df2bde5dedb51defb9977bcb48000000000000000000,0x2005024101812100482,fun m =>
  check_sound m page207 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
def page208 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x148a04ee652f98198b2592c964b25929148a452288e8ae55 else 0x23900aa5a20100904224144843a2091c92571c8ec88481d11c62421c0e4723b250c06030) else (bif i.testBit 5 then 0x1e8fc8245208e07065180cc8a31140d0685c1b0c0662f331988e571b8f0b03f1391c8e49 else 0x188c060301e130a866138a86e4a228d0582b140a450611a0b05e341889c5c43158784223))) 9 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x1d39f2e3c37eedbb35ead3a33e6 else 0xcb931e2c382fdebb72ddab362bd6ab529d2a3427ce013664b9526447) else (bif i.testBit 5 then 0x8d16200870a0c07ef9ebc76e9cb86cd5a3364c582f5c0168058ad529 else 0x4e99223448501f3c74e1b3460b15284c911203868c16244070a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary208 : Boundary := ⟨0x111409e917ff6016b93df2bde5cedb50deeb9828002c0000000000000000000,0x28006005044101812100482,fun m =>
  check_sound m page208 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page209 : Page := ⟨fun i => digit ((bif i.testBit 7 then 0x143bf346637b else (bif i.testBit 6 then (bif i.testBit 5 then 0x2c998a4592c948b25129148ac512091c724020108903b248e8a6411d10490471d8ecaa54 else 0x1c9108e41211207247188e4804219930764d180f48a3a228c484481d97866331d8c46834) else (bif i.testBit 5 then 0x21934785c188c466313309c66342399870581f8c08e2e188e09238180c0784c1c0bc6837 else 0x2a1605028218dc9a30180d04e28140a46e2814184582e1889c68271a0b85c2b1587c3e1e)))) 9 (i%32),fun i => digit ((bif i.testBit 7 then 0x0 else (bif i.testBit 6 then (bif i.testBit 5 then 0x84838281807f7e7d7c7b7a7978777675747372710070006f6e6d6c6b6a696800 else 0x67666564636261605f5e5d5c5b5a59585756555400535251504f4e4d4c4b004a) else (bif i.testBit 5 then 0x4948474644434241403f3e3d3c3b3a390038373635343332312f2e002d2c2b2a else 0x2928272625242322201e1c1b1a19181716151412110f0e0c0b0a090705040301)))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary209 : Boundary := ⟨0x111408e915ff6037b93df23de5cedb505efb980005280000000000000000000,0x4020006005044101812100482,fun m =>
  check_sound m page209 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page210 : Page := ⟨fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x9624a9224794e8d925fb1985916459164591645916452148521445114852144480e4561544112040 else 0x100470ec471044011c4210440120491083b1004715c3a11c410e43f0e848120370f4401083b0c43d) else (bif i.testBit 5 then 0xe44a0c4441143a0c8301103f0e8640c4320fc30160320c831154360c434154300e0481603819848 else 0x1983412430120490dc3016c660dc4d16c5e0f034130380d0270a8270a0280b02e09c280b81f08025))) 10 (i%32),fun i => digit ((bif i.testBit 6 then (bif i.testBit 5 then 0x7f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968 else 0x67666564636261605f5e5d5c5b5a595857565554535251504f004e4d4c4b4a49) else (bif i.testBit 5 then 0x4847464544434241403f3e3d3c3b3a3938373635343231302f2d2c2b2a292827 else 0x2625242221201f1e1d1c1b001a19181615141211100f0e0d0b0a080605040301))) 8 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary210 : Boundary := ⟨0x10108be813df6037b935b2bde5de5b50d01a98030c800000000000000000000,0x40000400086005044101812100482,fun m =>
  check_sound m page210 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
def page211 : Page := ⟨fun i => digit ((bif i.testBit 6 then 0x2608025b1646616451 else (bif i.testBit 5 then 0x164521583a15440168410e4511083b1605b0e430100480ec311084c0c43711c420dc340d04c10c34 else 0x198300c830198480c4300d0480a8430d03709c2c0f0310bc4309c270e04a0b82e134280a01f08023))) 10 (i%32),fun i => digit ((bif i.testBit 6 then 0x8d16243 else (bif i.testBit 5 then 0x850603f7cf5e3b74e5c376c01ab466c98b05eb96ac56a94a8009d325 else 0x488d121407cf1d386cd19305cb1528488901e3868c16284870a10181))) 7 (i%32)⟩
set_option maxRecDepth 32000 in
def boundary211 : Boundary := ⟨0x10108be813df6037b91cf2bde5de4b50d01a980249800000000000000000000,0x40000400206005044101812100482,fun m =>
  check_sound m page211 (fun _ _ _ => false) (by simp) (depth := 40) (node := 0) (by decide +kernel)⟩
end MarkedClassCompact

namespace MarkedClassCompact
open MarkedChoiceTree MarkedClassData MarkedTripleDesign
set_option maxRecDepth 32000 in
def boundary (i : Nat) : Boundary := (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 4 then (bif i.testBit 1 then (bif i.testBit 0 then boundary211 else boundary210) else (bif i.testBit 0 then boundary209 else boundary208)) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary207 else boundary206) else (bif i.testBit 0 then boundary205 else boundary204)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary203 else boundary202) else (bif i.testBit 0 then boundary201 else boundary200))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary199 else boundary198) else (bif i.testBit 0 then boundary197 else boundary196)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary195 else boundary194) else (bif i.testBit 0 then boundary193 else boundary192))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary191 else boundary190) else (bif i.testBit 0 then boundary189 else boundary188)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary187 else boundary186) else (bif i.testBit 0 then boundary185 else boundary184))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary183 else boundary182) else (bif i.testBit 0 then boundary181 else boundary180)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary179 else boundary178) else (bif i.testBit 0 then boundary177 else boundary176)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary175 else boundary174) else (bif i.testBit 0 then boundary173 else boundary172)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary171 else boundary170) else (bif i.testBit 0 then boundary169 else boundary168))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary167 else boundary166) else (bif i.testBit 0 then boundary165 else boundary164)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary163 else boundary162) else (bif i.testBit 0 then boundary161 else boundary160))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary159 else boundary158) else (bif i.testBit 0 then boundary157 else boundary156)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary155 else boundary154) else (bif i.testBit 0 then boundary153 else boundary152))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary151 else boundary150) else (bif i.testBit 0 then boundary149 else boundary148)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary147 else boundary146) else (bif i.testBit 0 then boundary145 else boundary144)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary143 else boundary142) else (bif i.testBit 0 then boundary141 else boundary140)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary139 else boundary138) else (bif i.testBit 0 then boundary137 else boundary136))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary135 else boundary134) else (bif i.testBit 0 then boundary133 else boundary132)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary131 else boundary130) else (bif i.testBit 0 then boundary129 else boundary128))))))) else (bif i.testBit 6 then (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary127 else boundary126) else (bif i.testBit 0 then boundary125 else boundary124)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary123 else boundary122) else (bif i.testBit 0 then boundary121 else boundary120))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary119 else boundary118) else (bif i.testBit 0 then boundary117 else boundary116)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary115 else boundary114) else (bif i.testBit 0 then boundary113 else boundary112)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary111 else boundary110) else (bif i.testBit 0 then boundary109 else boundary108)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary107 else boundary106) else (bif i.testBit 0 then boundary105 else boundary104))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary103 else boundary102) else (bif i.testBit 0 then boundary101 else boundary100)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary99 else boundary98) else (bif i.testBit 0 then boundary97 else boundary96))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary95 else boundary94) else (bif i.testBit 0 then boundary93 else boundary92)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary91 else boundary90) else (bif i.testBit 0 then boundary89 else boundary88))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary87 else boundary86) else (bif i.testBit 0 then boundary85 else boundary84)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary83 else boundary82) else (bif i.testBit 0 then boundary81 else boundary80)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary79 else boundary78) else (bif i.testBit 0 then boundary77 else boundary76)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary75 else boundary74) else (bif i.testBit 0 then boundary73 else boundary72))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary71 else boundary70) else (bif i.testBit 0 then boundary69 else boundary68)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary67 else boundary66) else (bif i.testBit 0 then boundary65 else boundary64)))))) else (bif i.testBit 5 then (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary63 else boundary62) else (bif i.testBit 0 then boundary61 else boundary60)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary59 else boundary58) else (bif i.testBit 0 then boundary57 else boundary56))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary55 else boundary54) else (bif i.testBit 0 then boundary53 else boundary52)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary51 else boundary50) else (bif i.testBit 0 then boundary49 else boundary48)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary47 else boundary46) else (bif i.testBit 0 then boundary45 else boundary44)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary43 else boundary42) else (bif i.testBit 0 then boundary41 else boundary40))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary39 else boundary38) else (bif i.testBit 0 then boundary37 else boundary36)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary35 else boundary34) else (bif i.testBit 0 then boundary33 else boundary32))))) else (bif i.testBit 4 then (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary31 else boundary30) else (bif i.testBit 0 then boundary29 else boundary28)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary27 else boundary26) else (bif i.testBit 0 then boundary25 else boundary24))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary23 else boundary22) else (bif i.testBit 0 then boundary21 else boundary20)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary19 else boundary18) else (bif i.testBit 0 then boundary17 else boundary16)))) else (bif i.testBit 3 then (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary15 else boundary14) else (bif i.testBit 0 then boundary13 else boundary12)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary11 else boundary10) else (bif i.testBit 0 then boundary9 else boundary8))) else (bif i.testBit 2 then (bif i.testBit 1 then (bif i.testBit 0 then boundary7 else boundary6) else (bif i.testBit 0 then boundary5 else boundary4)) else (bif i.testBit 1 then (bif i.testBit 0 then boundary3 else boundary2) else (bif i.testBit 0 then boundary1 else boundary0))))))))
def cut (i a c : Nat) := (a == (boundary i).active) && (c == (boundary i).chosen)
def rootPage : Page := ⟨fun i => digit ((bif i.testBit 9 then 0xdfb7ddd373dc770da367d5754d4b51 else (bif i.testBit 8 then (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then 0xd2347d033fcf73cca327c7f1ec731bc2b09b8ae1b7edeb4ad1b2ecab22c707b7cdef750a3720af6e else 0xdb76cdaf6ada41fd775cd581fd4c22d3b4dd2b4908b4107b3e08b3bceb33ccb31cc32aca41ec9b25) else (bif i.testBit 5 then 0xc801fc7422c6b19c6317c5714c430fc330b08afcbeee30a2e00aed4b4c1fb301eb2422aceb2abeae else 0xac26de778ddf760ac340782309034d9b65d9363d8b61d835fd782ed6f5ad675808834d434f08b4c)) else (bif i.testBit 6 then (bif i.testBit 5 then 0xd2c220d346d1743d08220ac3cce738cdf36cd02f08b2fcbb2dcac1f0ac25c9323c8b21088340882c else 0xc581fc4f120c70ec34220d307c1b05c1303c0b01c02ffbfafd07efabe6f8bdef6bd6f4bcef2bc6f0) else (bif i.testBit 5 then 0xbbeeebb6ecbaeeaba6e8b9ee60ac34b76dcb6ed9b62d7b58240d2d0b3eceb34220aec4b0ec2b06c0 else 0xafebdaf2bbaeab9ae2b7adab5ad028ac02bab6ac0882208822088220781e0ac2b0d0340ac340782b))) else (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then 0xec420d03b0782b0d034088220ac490ac2b088220782b088220781e088220781e07849088220d034 else 0x881e0ec3b088340ac340882b108220ac1e0ac2b0d0340537a050190536f050190380e02c0e0380e) else (bif i.testBit 5 then 0x64190641906744064190380ecd40e0380e050190601906418050190641905019064190501907018 else 0x60180601506019062e406418b6819062d50641806419b141906419af8190701806018060190601a)) else (bif i.testBit 6 then (bif i.testBit 5 then 0x681a0680a0400ad5c15054150540a0400acb01b070150701ac4415c201b0541b06c1c0701406c1d else 0x701b070150701a07015b181b0541b06c1c07014ac41d0700e0380b038110400e0380b038110401a) else (bif i.testBit 5 then 0x681b06c1d0601b0701bb941a0681b06c1d0601b0701baac0a040180640a040180641d0741a0681d else 0x741a06813068130680a03c0e03c0f03c0e03c1d074100400b0401c04c1304816030021c8711c06f)))))) 10 (i%32),fun i => digit ((bif i.testBit 9 then 0x0 else (bif i.testBit 8 then (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then 0x82800000008200081800 else 0x20400000002020020000000000007f8007f0007e800000000000000000001f800000) else (bif i.testBit 5 then 0x1f6001f400000000000000000000000007c800000007c0007b800001ec001ea001e80000000000 else 0x79de5000000000078de177ddd76dda00000000000000000000001d80000000000759d40000074800)) else (bif i.testBit 6 then (bif i.testBit 5 then 0x1d073c0000000001cd72dc90000000000001c77140000000001c3709c000000000006f9bc6e9b8 else 0x1b6000006d000001b26c40000000000000000000000000006bc000000000000000000000000000) else (bif i.testBit 5 then 0x6b5ab000000000000000001a96a00000000001a6690000000000000 else 0x1a2001a0000006799c66998659946458e6318a62186611825fd7d))) else (bif i.testBit 7 then (bif i.testBit 6 then (bif i.testBit 5 then 0x5ed795dd755c9705b96c5a96859964589605795c56557555535414d52d49519435013e4f13a4e136 else 0x4d1314bd2d4ad2949d2548d2147d1d46d18459144491043c004390d4300042d0a4250841d0641504) else (bif i.testBit 5 then 0x40d02405003fc003f8fd3f0fb000fa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e8000e7 else 0x398e5390e3388e13800037cde000dd3700036cda364d8000d7358d5000d4000d3348d1340cf338cc)) else (bif i.testBit 6 then (bif i.testBit 5 then 0x328c8318c4308c0000be2f0ba2e0b62d0b2000b02bcad2b0aa000a8000a6290a2284a027c9d26c9a else 0x264972589424c912408e0008c2288821c862148300082204801fc7e1f47b1e4781dc761d4731c46f) else (bif i.testBit 5 then 0x1b46b1a467194631845f0005d16c5915c5514c5113c4d0004b1244811c4510c421043f0f43a0dc35 else 0xcc300b42b0a4270942408c220842007c1e0741b06417054130440f0340b02007018050100300801)))))) 10 (i%32)⟩
set_option maxRecDepth 32000 in
theorem end_search {a} (m : Model data a) : False := by
  refine check_sound m rootPage cut ?_ (depth := 40) (node := 0) ?_ (initial data a)
  · intro k x y good live
    simp only [cut,Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨rfl,rfl⟩ := good
    exact (boundary k).closed m live
  · decide +kernel
theorem closed : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  apply classification
  intro F d
  obtain ⟨e,ok,dy,hn⟩ := normalized d
  apply catalogued_of_rename ok
  by_contra missing
  exact end_search (witnessed dy hn missing)
end MarkedClassCompact

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := MarkedClassCompact.closed
