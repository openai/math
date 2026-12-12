module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Integral series for an absolute value
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MvPowerSeries

variable {K σ : Type*} [Field K]

/-- Coefficients integral for `v`. -/
def IntegralSeries (v : AbsoluteValue K ℝ) (x : MvPowerSeries σ K) : Prop :=
  ∀ d, v (coeff d x) ≤ 1

namespace IntegralSeries

variable {v : AbsoluteValue K ℝ} {x y : MvPowerSeries σ K}

lemma one : IntegralSeries v (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp

private lemma sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {f : ι → K} (s : Finset ι)
    (h : ∀ i, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simp) (fun i _ => h i)

lemma mul (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (hy : IntegralSeries v y) :
    IntegralSeries v (x * y) := by
  classical
  intro d
  rw [coeff_mul]
  refine sum_le_one hv _ fun _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hx _)).trans (hy _)

lemma pow (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (n : ℕ) :
    IntegralSeries v (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx

lemma smul (hx : IntegralSeries v x) {a : K} (ha : v a ≤ 1) :
    IntegralSeries v (a • x) := by
  intro d
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans (hx _)

lemma rename [Finite σ] {τ : Type*} (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (e : σ → τ) : IntegralSeries v (rename e x) := by
  intro d
  rw [coeff_rename]
  exact sum_le_one hv _ fun _ => hx _

lemma univariate {f : PowerSeries K} :
    IntegralSeries v f ↔ ∀ n, v (PowerSeries.coeff n f) ≤ 1 := by
  refine ⟨fun h n => h _, fun h d => ?_⟩
  rw [show d = Finsupp.single () (d ()) by ext; simp]
  exact h _

lemma subst (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (hx' : PowerSeries.HasSubst x) {f : PowerSeries K} (hf : IntegralSeries v f) :
    IntegralSeries v (PowerSeries.subst x f) := by
  intro d
  rw [PowerSeries.coeff_subst hx', finsum_eq_sum _ (PowerSeries.coeff_subst_finite hx' f d)]
  refine sum_le_one hv _ fun i => ?_
  rw [smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (univariate.mp hf i)).trans (hx.pow hv i d)

end IntegralSeries

end OAI.NumberTheory.ExtendedRiemannHypothesis
