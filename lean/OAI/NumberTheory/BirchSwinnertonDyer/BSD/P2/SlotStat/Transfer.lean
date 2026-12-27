module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Stage

/-!
# Transfer to the boundary

We will use strict and non-strict numerical inertia tests counting
also a prescribed set v of axes (using motion at the cuts).
The strict tests get us the boundary tests by splitting with CRT:
a positive Betti number survives a strict perturbation in either
direction on a finite set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

/-- Conditions to run the inertia bounds counting t and v.
`key ps i lost` will open up budget at i, at possible expense on `lost`. -/
structure Ticket (key : List (Cut T) → I → Finset I → Prop)
    (ps : List (Cut T)) (t v : Finset I) : Prop where
  disjoint : Disjoint t v
  avoids : Avoids ps t
  size : ps.length = v.card
  keys (i : I) : i ∈ v → ∃ lost, Disjoint (t ∪ v) lost ∧ key ps i lost

/-- Inputs for marking and deletion. -/
structure Rig (b : SlotStat T) extends b.Kit where
  thick : Cut P → Prop
  exists_thick : ∃ x, thick x
  thick_pos {x} : thick x → 0 < mass x.val
  split {x} : thick x → ∃ y z, thick y ∧ thick z ∧ apart y.val z.val ∧ y+z=x
  crt (i : I) {x y : Cut P} : apart x.val y.val →
    ∀ ps D k, b.betti (unaryCut i (x+y) :: ps) D k =
      b.betti (unaryCut i x :: ps) D k + b.betti (unaryCut i y :: ps) D k
  generate (r : Cut S) : ∃ x y : Cut S, toParent x.val ∧ toParent y.val ∧
    r.val = x.val + rev y.val
  key : List (Cut T) → I → Finset I → Prop
  unary_key (i : I) (p : Cut P) : key [unaryCut i p] i ∅
  edge_key {i j : I} {r : Cut S} : i ≠ j → toParent r.val → key [seamCut i j r] i {j}
  key_mono {ps qs : List (Cut T)} {i : I} {lost : Finset I} :
    ps.Subperm qs → key ps i lost → key qs i lost
  discharge {ps : List (Cut T)} {i j : I} : i ≠ j → key ps i {j} → key ps j ∅ → key ps i ∅
  low {ps : List (Cut T)} {t v : Finset I} {D : T} :
    Ticket key ps t v → Room (-D) t → b.Floor ps D t.card
  high {ps : List (Cut T)} {t v : Finset I} {D : T} :
    Ticket key ps t v → Room D t →
    b.Ceil ps D (Fintype.card I - t.card - v.card)

variable {K : b.Rig}

namespace Rig

variable (K)

omit [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S] in
lemma exists_small [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {b : SlotStat T} (K : b.Rig) (f : Cut P → ℝ)
    (h : ∀ x y : Cut P, apart x.val y.val → f (x+y) = f x + f y)
    {a : ℝ} (ha : 0 < a) : ∃ x : Cut P, 0 < mass x.val ∧ f x < a := by
  by_contra! hx
  let r := f '' {x | K.thick x}
  have hlow : a ∈ lowerBounds r := by
    rintro _ ⟨x,hx',rfl⟩
    exact hx x (K.thick_pos hx')
  have hr : r.Nonempty := Set.Nonempty.image _ K.exists_thick
  obtain ⟨_,⟨p,hp,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hr (lt_add_of_pos_right _ ha)
  obtain ⟨x,y,hx',hy,hxy,rfl⟩ := K.split hp
  rw [h x y hxy] at hlt
  exact hlt.not_ge (add_le_add (csInf_le ⟨_,hlow⟩ ⟨x,hx',rfl⟩) (hx y (K.thick_pos hy)))

include K

lemma move_down (hb : 0 < b.betti ps D k) (i : I) :
    ∃ x : Cut P, 0 < mass x.val ∧ 0 < b.betti ps (D - unary i x.val) k := by
  obtain ⟨x,hx,h⟩ := K.exists_small (fun x => b.betti (unaryCut i x :: ps) D k)
    (fun _ _ h => K.crt i h ..) hb
  exact ⟨x,hx,pos_of_lt_add_left (h.trans_le ((K.cons (unaryCut i x) ps D).mid k))⟩

lemma move_up (hb : 0 < b.betti ps D k) (i : I) :
    ∃ x : Cut P, 0 < mass x.val ∧ 0 < b.betti ps (D + unary i x.val) k := by
  let f (x : Cut P) := b.betti (unaryCut i x :: ps) (D + unary i x.val) (k-1)
  have hadd (x y : Cut P) (ha : apart x.val y.val) : f (x+y) = f x + f y := by
    dsimp only [f]
    rw [K.crt i ha]
    congr 1
    · rw [Nonneg.coe_add, unary_add, ← add_assoc]
      exact congrFun (K.betti_add (K.chinese i (Apart.symm ha) ps _)) _
    · rw [Nonneg.coe_add, unary_add, add_comm (unary i _), ← add_assoc]
      exact congrFun (K.betti_add (K.chinese i ha ps _)) _
  obtain ⟨x,hx,h⟩ := K.exists_small f hadd hb
  have ht := (K.cons (unaryCut i x) ps (D + (unaryCut i x).val)).left k
  rw [add_sub_cancel_right] at ht
  exact ⟨x,hx,pos_of_lt_add_right (h.trans_le ht)⟩

end Rig

lemma strictify {I P S : Type*} [Fintype I]
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
    [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
    [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
    {t : Finset I} {D : Twist I P S} (R : Twist I P S → Prop)
    (h : ∀ D, R D → ∀ i ∈ t, ∃ x : P, 0 < mass x ∧ R (D + unary i x))
    (hD : R D) (hw : D.BigOn t 0) : ∃ E, Room E t ∧ R E := by
  suffices aux : ∀ u ⊆ t, ∃ E, R E ∧ E.seam = D.seam ∧ D.width ≤ E.width ∧
      ∀ i ∈ u, D.width i < E.width i by
    obtain ⟨E,hE,he,-,hl⟩ := aux t Subset.rfl
    obtain ⟨_,hc,hc'⟩ := bigOn_iff.mp hw
    simp only [Pi.zero_apply,add_zero] at hc'
    exact ⟨E,⟨_,he.symm ▸ hc,fun i hi => (hc' i hi).trans_lt (hl i hi)⟩,hE⟩
  intro u
  induction u using Finset.induction_on with
  | empty => exact fun _ => ⟨D,hD,rfl,le_rfl,by simp⟩
  | @insert i u _ ih =>
    intro hu
    obtain ⟨hi,hu⟩ := insert_subset_iff.mp hu
    obtain ⟨E,hE,he,hge,hgt⟩ := ih hu
    obtain ⟨x,hx,hx'⟩ := h E hE i hi
    have hle : E.width ≤ (E + unary i x).width := by
      intro j
      by_cases hj : j = i
      · simpa [hj] using hx.le
      · simp [hj]
    refine ⟨_,hx',by simpa, hge.trans hle,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj'
    · exact (hge j).trans_lt (by simpa)
    · exact (hgt j hj').trans_le (hle j)


lemma Ticket.ceil (h : Ticket K.key ps t v) (hw : D.BigOn t 0) :
    b.Ceil ps D (Fintype.card I - t.card - v.card) := by
  intro k hk
  by_contra hn
  let R (E : T) := 0 < b.betti ps E k
  have step (E : T) (hE : R E) (i) (_ : i ∈ t) :
      ∃ x : P, 0 < mass x ∧ R (E + unary i x) := by
    obtain ⟨x,hx,hx'⟩ := K.move_up hE i
    exact ⟨_,hx,hx'⟩
  obtain ⟨E,hr,hp⟩ := strictify R step ((K.nonneg ..).lt_of_ne (Ne.symm hn)) hw
  exact hp.ne' (K.high h hr hk)

lemma Ticket.floor (h : Ticket K.key ps t v) (hw : (-D).BigOn t 0) :
    b.Floor ps D t.card := by
  intro k hk
  by_contra hn
  let R (E : T) := 0 < b.betti ps (-E) k
  have step (E : T) (hE : R E) (i) (_ : i ∈ t) :
      ∃ x : P, 0 < mass x ∧ R (E + unary i x) := by
    obtain ⟨x,hx,hx'⟩ := K.move_down hE i
    refine ⟨_,hx,?_⟩
    unfold R
    rwa [neg_add']
  have hR : R (-D) := by
    unfold R
    rw [neg_neg]
    exact (K.nonneg ..).lt_of_ne (Ne.symm hn)
  obtain ⟨E,hr,hp⟩ := strictify R step hR hw
  exact hp.ne' (K.low h (by simpa) hk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
