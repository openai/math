module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CanSpecContinuous

/-!
# Recovery of distance (Paper 1, amb:recover)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} (v : R.Place) (a b : ℝ) {A : R.Bundle}

theorem QuotLen.diff {v : R.Place} {T : R.C} [IsTorsion T] {X Y : Sb T} {r : ℝ}
    (h : v.QuotLen X Y r) :
    Ranked.rk X - Ranked.rk Y = v.weight * r := by
  rw [← h.eq, len, R.deg_quot, R.deg_pull, Sb.range_incl, inf_eq_left.mpr h.le,
    X.incl_monic.ker, R.deg_bot, zero_add, mul_div_cancel₀ _ v.weight_pos.ne']
  rfl

def twiceSurplus (A : R.Bundle) (X Y : A.Cut) : ℝ :=
  2 * ((A.d (X ⊔ Y)).toReal + (A.d (X ⊓ Y)).toReal - (A.d X).toReal - (A.d Y).toReal)

/-- Multiply the claimed inequality by weight × width (then true at zero width too). -/
theorem distance_recovery_rat {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    let g := v.weight * width a b * dist X Y -
      dist (v.spRat a b A X) (v.spRat a b A Y)
    0 ≤ g ∧ g ≤ twiceSurplus A X Y := by
  refine ⟨sub_nonneg.mpr (v.dist_spRat a b hx hy), ?_⟩
  obtain ⟨e, h, k⟩ := excess_pair (fun _ : Unit => v) (by simp [Pairwise])
    (fun _ => a) (fun _ => b) hx hy
  specialize k {()}
  rw [Finset.sum_singleton] at k
  have hr {X : A.Cut} (hx : A.Rational X) :
      Ranked.rk (v.spRat a b A X) = v.weight * width a b * Ranked.rk X :=
    v.deg_spRat a b hx
  rw [twiceSurplus, dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, mul_sub,
    ← hr (hx.sup hy), ← hr (hx.inf hy)]
  linarith only [k, (h ()).1.diff, (h ()).2.diff]

variable [IsDense R] [Complete R]

theorem dist_canSpec (X Y : A.Cut) :
    dist (v.canSpec.sp a b A X) (v.canSpec.sp a b A Y) ≤
      v.weight * width a b * dist X Y := by
  have hc := v.continuous_canSpec a b A
  induction X using A.rational_induction with
  | h => exact isClosed_le (hc.dist continuous_const)
            (continuous_const.mul (continuous_id.dist continuous_const))
  | k X hx =>
    induction Y using A.rational_induction with
    | h => exact isClosed_le (continuous_const.dist hc)
              (continuous_const.mul (continuous_const.dist continuous_id))
    | k Y hy =>
      rw [v.canSpec_rat a b hx, v.canSpec_rat a b hy]
      exact v.dist_spRat a b hx hy

/-- As width tends to +∞, normalized distances tend to original distance. -/
theorem distance_recovery (X Y : A.Cut) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ a b : ℝ, M < width a b →
      let g := dist X Y -
        dist (v.canSpec.sp a b A X) (v.canSpec.sp a b A Y) / (v.weight * width a b)
      0 ≤ g ∧ g < ε := by
  obtain ⟨P, hp, dp⟩ := A.dense.exists_dist_lt X (show 0 < ε / 8 by positivity)
  obtain ⟨Q, hq, dq⟩ := A.dense.exists_dist_lt Y (show 0 < ε / 8 by positivity)
  refine ⟨max 0 (twiceSurplus A P Q / (v.weight * (ε / 2))), ?_⟩
  intro a b hw
  obtain ⟨wp, hw⟩ := max_lt_iff.mp hw
  let c := v.weight * width a b
  have cp : 0 < c := mul_pos v.weight_pos wp
  refine ⟨sub_nonneg.mpr ((div_le_iff₀' cp).mpr (v.dist_canSpec a b X Y)), ?_⟩
  rw [sub_lt_comm, lt_div_iff₀' cp]
  let f := v.canSpec.sp a b A
  change c * (dist X Y - ε) < dist (f X) (f Y)
  have D (U V) : dist (f U) (f V) ≤ c * dist U V := v.dist_canSpec _ _ _ _
  have t := dist_triangle4 (f P) (f X) (f Y) (f Q)
  have u := mul_le_mul_of_nonneg_left (dist_triangle4 X P Q Y) cp.le
  rw [dist_comm (f P) (f X)] at t
  rw [dist_comm Q Y] at u
  rw [div_lt_iff₀ (mul_pos v.weight_pos (half_pos hε)),
      ← mul_assoc, mul_comm (width a b)] at hw
  have k : c * dist P Q - dist (f P) (f Q) < c * (ε / 2) := by
    dsimp only [f]
    rw [v.canSpec_rat a b hp, v.canSpec_rat a b hq]
    exact lt_of_le_of_lt (v.distance_recovery_rat a b hp hq).2 hw
  linarith only [D X P, D Y Q, u, t, k, mul_lt_mul_of_pos_left dp cp,
    mul_lt_mul_of_pos_left dq cp]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
