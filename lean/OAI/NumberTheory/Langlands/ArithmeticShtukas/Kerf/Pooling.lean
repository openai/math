module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Press

/-!
# Pooling coupons: fares add in a joint graft

As in the Pane wave calculation. Interface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

def Pooling : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    {h : Perch x U F G m} {bt n}, h.ValidAt bt n →
    ∀ {j}, F.Graft G j →
    ∀ {M : Type} (t : Trolley h M) (v : h.seed)
      (p : h.tX.Packet) (q : h.tY.Packet),
      h.hedgeY.Grown t.sat →
      F.White (v.grain.width + p.val.tag.width) →
      G.White (t.moon.width + q.val.tag.width) →
      ∃ y k a, Swell (x.machine m) (m.station U j)
        (t.label v p q) (t.joint v p q) y k a

omit [Serre.Available] in
lemma add_white {G : Face} {x : Qty} (sx : G.supports x) (b : ℚ) :
    ∃ c, ∀ y : Qty, G.supports y → (∀ i ∈ G, c ≤ y i) →
      G.White (x + y) ∧ (∀ i ∈ G, b ≤ (x + y) i) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i : G => max b 1 - x i)).bddAbove
  refine ⟨c, fun y sy k => ?_⟩
  have h (i) (hi : i ∈ G) : max b 1 ≤ (x+y) i :=
    sub_le_iff_le_add'.mp ((hc (Set.mem_range_self (⟨i,hi⟩ : G))).trans (k i hi))
  have s : G.supports (x+y) := fun i hi => by rw [Pi.add_apply, sx i hi, sy i hi, add_zero]
  have pos (i) (hi : i ∈ G) : 0 < (x+y) i :=
    zero_lt_one.trans_le ((le_max_right _ _).trans (h i hi))
  refine ⟨⟨s, ?_, ?_⟩, fun _ hi => (le_max_left ..).trans (h _ hi)⟩
  · intro i
    exact if hi : i ∈ G then (pos _ hi).le else (s _ hi).ge
  · intro i hi
    obtain ⟨⟨_,j⟩,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,pos _ hj⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
