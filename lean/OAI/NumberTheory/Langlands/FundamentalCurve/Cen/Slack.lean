module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cap

/-!
# Slack under projection

With an arithmetic quotient map, carrying source constraint X into target
constraint U. The target capacity pays for the capacity drop. When injective
on X, the slack is nonnegative; here are its width monotonicity and meet
subadditivity.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac


variable {R : Arith} [Compatible R] {G : Type} (z : TimeGroup G)
  {A B C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
  (e : Bundle.SES A B C i p)
  {X Y D : B.Cut} {U V : C.Cut}

include e

lemma slack_pays (hx : X ≤ p.pull U) (w : ℝ) :
    cap z B X w - cap z B (X ⊓ p.ker) w ≤ cap z C U w := by
  rw [sub_le_iff_le_add']
  exact (cap_exact z e w X).trans (add_le_add le_rfl (cap_mono _ _ ((p.gc _ _).mpr hx) _))

lemma slack_nonneg (hx : X ≤ p.pull U) (hd : X ⊓ p.ker = ⊥) (w : ℝ) :
    0 ≤ cap z C U w - cap z B X w := by
  rw [sub_nonneg]
  simpa [hd] using slack_pays z e hx w

lemma slack_mono (hx : X ≤ p.pull U) (hd : X ⊓ p.ker = ⊥) :
    Monotone (fun w => cap z C U w - cap z B X w) := by
  intro v w h
  have H := cap_cross_le z e h hd U
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr ((p.gc _ _).mpr hx)] at H
  linarith only [H]

omit [Compatible R] e in
lemma tightens {α : Type*} [Lattice α] [OrderBot α] {x y z : α}
    (h : x ≤ y) (hz : y ⊓ z = ⊥) : x ⊓ z = ⊥ :=
  bot_unique ((inf_le_inf h le_rfl).trans_eq hz)

lemma slack_meet (hx : X ≤ p.pull U) (hy : Y ≤ p.pull V)
    (hX : X ≤ D) (hY : Y ≤ D) (hd : D ⊓ p.ker = ⊥) (w : ℝ) :
    cap z C (U ⊓ V) w - cap z B (X ⊓ Y) w ≤
      (cap z C U w - cap z B X w) + (cap z C V w - cap z B Y w) := by
  let T := X ⊓ p.pull (U ⊓ V)
  have h₁ : cap z B X w + cap z C (U ⊓ V) w ≤ cap z B T w + cap z C U w :=
    (cap_cross z e w _ _).trans (add_le_add le_rfl (cap_mono _ _
      (sup_le ((p.gc _ _).mpr hx) inf_le_left) _))
  have tx : T ≤ X := inf_le_left
  have tv : T ≤ p.pull V := inf_le_right.trans (p.pull_mono inf_le_right)
  have h₂ := slack_nonneg z e (sup_le tv hy) (tightens (sup_le (tx.trans hX) hY) hd) w
  linarith only [h₁, h₂, cap_supermod z B w T Y,
    cap_mono z B (inf_le_inf tx (le_refl Y)) w]

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
