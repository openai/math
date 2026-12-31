module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.PositiveSteps

/-!
# Matching positive step sequences, and log clocks

The axes of an observed pair of readings are modelled by
positive step sequences, using the *same* period index (`Spot`).
Up to bounded errors, closeness (or ordering) on either axis
forces closeness (respectively ordering) on the other.

When negative log time remaining is modelled by such an axis,
it can be replaced by negative log time *elapsed* between
sufficiently separated readings (`Accurate`, `Rising`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section
noncomputable section

open Filter Real
open scoped Topology

variable {U V : ℕ → ℝ} {a : ℝ}

/-- Near the grid of readings, with a constant error allowance. -/
@[expose] def Spot (U V : ℕ → ℝ) (C u v : ℝ) : Prop :=
  ∃ n, |u - U n| ≤ C ∧ |v - V n| ≤ C

private lemma forward_bound {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f (n+1) ≤ f n) :
    ∃ C, ∀ n m, n ≤ m → f m - f n ≤ C := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  let F := Set.image f (Set.Iic k)
  have hF : F.Finite := (Set.finite_Iic k).image _
  obtain ⟨a, ha⟩ := hF.bddBelow
  obtain ⟨b, hb⟩ := hF.bddAbove
  refine ⟨b-a, fun n m hnm => ?_⟩
  induction m, hnm using Nat.le_induction with
  | base =>
    have v : f k ∈ F := ⟨_, le_refl k, rfl⟩
    exact (sub_self _).trans_le (sub_nonneg.mpr ((ha v).trans (hb v)))
  | succ m hnm ih =>
    rcases le_or_gt k m with km|mk
    · exact (sub_le_sub_right (hk m km) _).trans ih
    · exact sub_le_sub (hb ⟨_, mk, rfl⟩) (ha ⟨_, hnm.trans mk.le, rfl⟩)

lemma Spot.swap {C u v} : Spot U V C u v → Spot V U C v u :=
  fun ⟨n, a, b⟩ => ⟨n, b, a⟩

lemma Spot.mono {C D u v} (le : C ≤ D) : Spot U V C u v → Spot U V D u v :=
  fun ⟨n, a, b⟩ => ⟨n, a.trans le, b.trans le⟩

private lemma PositiveSteps.ordered (hU : PositiveSteps U) (hV : PositiveSteps V) (C : ℝ) :
    ∃ r > (0:ℝ), ∃ K, ∀ ⦃u v x y M⦄, Spot U V C u v → Spot U V C x y →
      0 ≤ M → x - u ≤ M → y - v ≤ r * M + K := by
  obtain ⟨c, hc, _, h⟩ := hU
  obtain ⟨b, hb, d, k⟩ := hV
  obtain ⟨_, db, db'⟩ := k.exists
  let r := d / c
  have hr : 0 < r := div_pos (hb.trans_le (db.trans db')) hc
  obtain ⟨D, hD⟩ := forward_bound (f := fun n => -V n) <|
    k.mono fun _ kn => neg_le_neg (sub_nonneg.mp (hb.le.trans kn.1))
  have both : ∀ᶠ n in atTop, V (n+1) - r * U (n+1) ≤ V n - r * U n := by
    have eq : r * c = d := div_mul_cancel₀ d hc.ne'
    filter_upwards [h, k] with n hn kn
    linear_combination kn.2 + r * hn.1 - eq
  obtain ⟨A, hA⟩ := forward_bound (f := fun n => V n - r * U n) both
  refine ⟨r, hr, max D (A + 2*r*C) + 2*C, ?_⟩
  rintro u v x y M ⟨n, hu, hv⟩ ⟨m, hx, hy⟩ pos p
  suffices V m - V n ≤ r * M + max D (A + 2*r*C) from by
    linear_combination this + (abs_le.mp hv).1 + (abs_le.mp hy).2
  rcases le_total m n with hmn|hnm
  · rw [← neg_sub_neg]
    exact (hD _ _ hmn).trans ((le_max_left ..).trans
      (le_add_of_nonneg_left (mul_nonneg hr.le pos)))
  · refine le_trans ?_ (add_le_add_right (le_max_right ..) (r*M))
    linear_combination hA n m hnm + r * (p + (abs_le.mp hu).2 + (abs_le.mp hx).1)

lemma PositiveSteps.coarse (hU : PositiveSteps U) (hV : PositiveSteps V) (C : ℝ) :
    ∃ r > (0:ℝ), ∃ K, ∀ ⦃u v x y⦄, Spot U V C u v → Spot U V C x y →
      |y - v| ≤ r * |x - u| + K := by
  obtain ⟨r, hr, K, h⟩ := hU.ordered hV C
  refine ⟨r, hr, K, fun _ _ _ _ p q => abs_le'.mpr
    ⟨h p q (abs_nonneg _) (le_abs_self _), ?_⟩⟩
  rw [neg_sub, abs_sub_comm]
  exact h q p (abs_nonneg _) (le_abs_self _)

lemma PositiveSteps.close (hU : PositiveSteps U) (hV : PositiveSteps V) (C D M : ℝ) :
    ∃ K, ∀ ⦃u v x y⦄, Spot U V C u v → Spot U V D x y → |x - u| ≤ M → |y - v| ≤ K := by
  obtain ⟨r, hr, K, h⟩ := hU.coarse hV (max C D)
  exact ⟨r*M + K, fun _ _ _ _ p q e =>
    (h (p.mono (le_max_left ..)) (q.mono (le_max_right ..))).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left e hr.le) _)⟩

lemma PositiveSteps.far (hU : PositiveSteps U) (hV : PositiveSteps V) (C D M : ℝ) :
    ∃ K, ∀ ⦃u v x y⦄, Spot U V C u v → Spot U V D x y → K ≤ x - u → M < y - v := by
  obtain ⟨r, _, K, h⟩ := hV.ordered hU (max C D)
  exact ⟨r*|M| + K + 1, fun _ _ _ _ p q e => lt_of_not_ge fun le =>
    (lt_add_one _).not_ge (e.trans (h (p.swap.mono (le_max_left ..)) (q.swap.mono (le_max_right ..))
      (abs_nonneg _) (le.trans (le_abs_self _))))⟩

lemma steps_linear (p : 0 < a) : PositiveSteps (fun n => a * n) :=
  ⟨a, p, a, Eventually.of_forall fun n => by
    dsimp only
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_sub_cancel_left]
    exact ⟨le_rfl, le_rfl⟩⟩

lemma floor_error (p : 0 < a) {u : ℝ} (q : 0 ≤ u) : |u - a * ⌊u / a⌋₊| ≤ a := by
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀' p).mp (Nat.floor_le (div_nonneg q p.le))))]
  have h := (div_lt_iff₀' p).mp (Nat.lt_floor_add_one (u / a))
  rw [mul_add, mul_one] at h
  exact sub_le_iff_le_add'.mpr h.le

lemma spot_floor (V : ℕ → ℝ) (p : 0 < a) {u : ℝ} (q : 0 ≤ u) :
    Spot (fun n => a * n) V a u (V ⌊u / a⌋₊) :=
  ⟨_, floor_error p q, by simpa using p.le⟩

/-- Predictor growing uniformly at large positive arguments separated by a large ratio. -/
structure Rising (p : ℝ → ℝ) : Prop where
  top : Tendsto p atTop atTop
  gap (M : ℝ) : ∃ Λ > 1, ∀ ⦃y z⦄, 1 ≤ y → Λ * y ≤ z → M ≤ p z - p y

private lemma log_gap (M : ℝ) :
    ∃ Λ > 1, ∀ ⦃y z : ℝ⦄, 1 ≤ y → Λ * y ≤ z → M ≤ log z - log y := by
  obtain ⟨K, hK⟩ := exists_gt (max M 0)
  obtain ⟨h, p⟩ := max_lt_iff.mp hK
  refine ⟨_, one_lt_exp_iff.mpr p, fun y z hy hz => ?_⟩
  apply h.le.trans
  apply le_sub_iff_add_le.mpr
  have yp := zero_lt_one.trans_le hy
  simpa only [log_mul (exp_pos K).ne' yp.ne', log_exp] using log_le_log (mul_pos (exp_pos K) yp) hz

lemma mark_rising (p : 0 < a) : Rising (fun y => log y / a) where
  top := tendsto_log_atTop.atTop_div_const p
  gap M := by
    obtain ⟨Λ, L, h⟩ := log_gap (M * a)
    exact ⟨Λ, L, fun _ _ hy hz => by rw [← sub_div]; exact (le_div_iff₀ p).mpr (h hy hz)⟩

lemma PositiveSteps.clock_rising (h : PositiveSteps U) (p : 0 < a) :
    Rising (fun y => U ⌊log y / a⌋₊) where
  top := h.tendsto.comp (tendsto_nat_floor_atTop.comp (mark_rising p).top)
  gap M := by
    obtain ⟨K, step⟩ := (steps_linear p).far h a a M
    obtain ⟨Λ, L, j⟩ := log_gap K
    refine ⟨Λ, L, fun y z hy hz => ?_⟩
    have hz' := (one_le_mul_of_one_le_of_one_le L.le hy).trans hz
    exact (step (spot_floor U p (log_nonneg hy)) (spot_floor U p (log_nonneg hz')) (j hy hz)).le

/-! ### From remaining time to elapsed time -/

namespace Accurate
variable {C D x y v w : ℝ}

lemma pos (h : Accurate C x v) : 0 < x := h.1

lemma mono (h : Accurate C x v) (le : C ≤ D) : Accurate D x v :=
  ⟨h.1, h.2.trans le⟩

lemma shift (h : Accurate C x v) (e : |w - v| ≤ D) : Accurate (C+D) x w := by
  refine ⟨h.1, ?_⟩
  rw [← add_sub_cancel v w, ← add_assoc]
  exact (abs_add_le ..).trans (add_le_add h.2 e)

lemma sep (h : Accurate C x v) (k : Accurate D y w) :
    w - v - C - D ≤ log x - log y := by
  linear_combination (abs_le.mp h.2).1 + (abs_le.mp k.2).2

lemma later (h : Accurate C x v) (k : Accurate D y w)
    (step : C + D < w - v) : y < x :=
  (log_lt_log_iff k.pos h.pos).mp (sub_pos.mp ((show 0 < w-v-C-D from by
    linear_combination step).trans_le (h.sep k)))

lemma shorter (h : Accurate C x v) (k : Accurate D y w)
    (step : log 2 + C + D ≤ w - v) : 2 * y ≤ x := by
  apply (log_le_log_iff (mul_pos zero_lt_two k.1) h.1).mp
  rw [log_mul two_ne_zero k.1.ne']
  linear_combination h.sep k + step

lemma diff (h : Accurate C x v) (pos : 0 < y) (short : 2 * y ≤ x) :
    Accurate (C+log 2) (x-y) v := by
  have g : x/2 ≤ x-y := by linear_combination short / 2
  have p := half_pos h.1
  have l := log_le_log p g
  rw [log_div h.1.ne' two_ne_zero] at l
  have r := p.trans_le g
  refine ⟨r, abs_le.mpr ⟨?_,?_⟩⟩
  · linear_combination l + (abs_le.mp h.2).1
  · linear_combination log_le_log r (sub_le_self x pos.le) +
      (abs_le.mp h.2).2 + Real.log_nonneg one_le_two

end Accurate

lemma Rising.run {p} (h : Rising p) (C : ℝ) :
    ∃ Λ > 1, ∀ ⦃y z x x' : ℝ⦄, 1 ≤ y → Λ * y ≤ z →
      Accurate C (-x) (p y) → Accurate C (-x') (p z) →
      Accurate (C + log 2) (x'-x) (p y) := by
  obtain ⟨Λ, L, g⟩ := h.gap (log 2 + C + C)
  refine ⟨Λ, L, fun _ _ _ _ hy hz hx hx' => ?_⟩
  simpa only [neg_sub_neg] using hx.diff hx'.1 (hx.shorter hx' (g hy hz))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
