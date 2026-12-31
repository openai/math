module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Doubly bounded lift

Via a quotient projection. For a box X ⊞ K, projecting along the quotient
by K. Compare its capacity to the predicted projected capacity from X when
quotient slopes concentrate.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open _root_.MeasureTheory

variable {R : Arith} [Ambient R] [ChargeTensorAPI]
  {G : Type} (z : TimeGroup G)

lemma cap_tRight (A : R.Bundle) {B : R.Bundle} (h : B.Neutral)
    (X : A.Cut) (w : ℝ) :
    cap z (A.tensor B) ((tRight _).sub X) w = B.rank * cap z A X w := by
  unfold cap; rw [h.capacity_tRight, mul_div_assoc]

lemma cap_tLeft {A : R.Bundle} (h : A.Neutral) (B : R.Bundle)
    (Y : B.Cut) (w : ℝ) :
    cap z (A.tensor B) ((tLeft _).sub Y) w = A.rank * cap z B Y w := by
  unfold cap; rw [h.capacity_tLeft, mul_div_assoc]

omit [Ambient R] [ChargeTensorAPI] in
lemma rk_le (A : R.Bundle) (X : A.Cut) : rk X ≤ A.rank :=
  (rk_mono le_top).trans_eq (Sb.rk_top _)

omit [Ambient R] [ChargeTensorAPI] in
lemma rank_nn (A : R.Bundle) : 0 ≤ A.rank :=
  R.rank_nonneg _

/-- Compare capacity on a tensor with flat slope transport, error at most deviation
at the desired slope (width difference). -/
lemma projected_estimate (A B : R.Bundle) (X : A.Cut) (w v : ℝ) :
    |cap z (A.tensor B) ((tRight _).sub X) w - B.rank * cap z A X v| ≤
      A.rank * (B.dAbs (scale z * (v-w)) / scale z) := by
  let r := scale z * (v-w)
  have hd : (∫ t, |t-r| ∂B.degree.hn.law) = B.dAbs r := by
    change (∫ t, |t-r| ∂B.slope) = _
    rw [VTape.slope_dev, Bundle.dAbs, Bundle.dNeg, Bundle.dPlus_eq_profit]
    ring
  unfold cap
  rw [Bundle.capacity_tRight, ← mul_div_assoc, ← sub_div,
    abs_div, abs_of_pos (scale_pos z), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (scale_pos _).le
  have h := A.degree.concentration_capacity B.degree X (scale z * w) r
  rw [show scale z * w + r = scale z * v by dsimp [r]; ring, Sb.rk_top, hd] at h
  rw [mul_comm A.rank]
  exact h.trans (mul_le_mul_of_nonneg_left (rk_le A X) (B.dAbs_nonneg _))

lemma box_estimate {A B : R.Bundle} (ha : A.Neutral) (hb : B.Neutral)
    (X : A.Cut) {K : B.Cut} (hk : B.Rational K)
    (w v : ℝ) (hv : 0 ≤ v) {d : ℝ}
    (hd : hk.quotBundle.dAbs (scale z * (v-w)) / scale z ≤ d) :
    cap z (A.tensor B) (X.boxPlus K) w - hk.quotBundle.rank * cap z A X v ∈
      Set.Icc (A.rank * (w * B.rank - hk.quotBundle.rank * v - 2*d))
        (A.rank * (cap z B K w + d)) := by
  let J := hk.quotBundle
  let f : Mor (A.tensor B).gen (A.tensor J).gen := A.gen ◁ₐ K.proj
  let e := hk.ses.left A
  let up (X : A.Cut) : (A.tensor J).Cut := (tRight _).sub X
  let C := cap z (A.tensor B)
  let D := cap z (A.tensor J)
  let Y := f.pull (up X)
  have hy : Y = X.boxPlus K := VTape.pull_proj_cyl X K
  rw [← hy]
  have herr (X : A.Cut) : |D (up X) w - J.rank * cap z A X v| ≤ A.rank * d :=
    (projected_estimate z A J X w v).trans
      (mul_le_mul_of_nonneg_left hd (rank_nn A))
  constructor
  · have hc : C ⊤ w + D (up X) w ≤ C Y w + D ⊤ w :=
      (cap_cross z e w ⊤ (up X)).trans (add_le_add
        (cap_mono _ _ inf_le_right _) (cap_mono _ _ le_top _))
    have hc₀ : A.rank * (w * B.rank) ≤ C ⊤ w := by
      unfold C
      rw [show (⊤ : (A.tensor B).Cut) = (tLeft A.gen).sub ⊤ by simp,
        cap_tLeft z ha, cap_top z hb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_max_left ..) (rank_nn B)) (rank_nn A)
    have ht := (abs_le.mp (herr ⊤)).2
    rw [cap_top z ha, max_eq_left hv, show up ⊤ = ⊤ by simp [up]] at ht
    change _ ≤ C Y w - J.rank * _
    linarith only [hc₀, (abs_le.mp (herr X)).1, ht, hc]
  · have hd' : C Y w ≤ A.rank * cap z B K w + D (up X) w := by
      refine (cap_exact z e w Y).trans (add_le_add ?_
        (cap_mono _ _ (f.gc.l_u_le (up X)) _))
      rw [← cap_tLeft z ha, VTape.ker_proj_right]
      exact cap_mono _ _ inf_le_right _
    change C Y w - J.rank * _ ≤ _
    linarith only [hd', (abs_le.mp (herr X)).2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
