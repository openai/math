module
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Dyadic tangents in an algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
open Filter Module
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[2] A]

/-- Tangents via strictly differentiable curves. -/
def tangent (H : Submonoid A) : Submodule ℚ_[2] A where
  carrier := {x | ∃ f : ℚ_[2] → A, f 0 = 1 ∧ HasStrictDerivAt f x 0 ∧
    ∀ᶠ t in 𝓝 0, f t ∈ H}
  zero_mem' := ⟨_, rfl, hasStrictDerivAt_const _ 1, Eventually.of_forall fun _ => H.one_mem⟩
  add_mem' := by
    rintro x y ⟨f, h, d, m⟩ ⟨g, k, e, n⟩
    exact ⟨f*g, by simp [h, k], by simpa [h, k] using d.mul e,
      (m.and n).mono fun _ p => H.mul_mem p.1 p.2⟩
  smul_mem' := by
    rintro a x ⟨f, h, d, m⟩
    let l := ContinuousLinearMap.toSpanSingleton ℚ_[2] a
    have d' : HasStrictDerivAt f x (l 0) := by simpa
    refine ⟨fun t => f (l t), by simpa, ?_, ?_⟩
    · simpa [l] using
        (d'.hasStrictFDerivAt.comp 0 l.hasStrictFDerivAt).hasStrictDerivAt
    · exact (show Tendsto l (𝓝 0) (𝓝 0) by simpa using l.continuous.tendsto 0).eventually m

namespace Tangent

variable {H N : Submonoid A}

theorem mono (h : N ≤ H) : tangent N ≤ tangent H := by
  rintro x ⟨f, hf, d, m⟩
  exact ⟨f, hf, d, m.mono fun _ ht => h ht⟩

variable [FiniteDimensional ℚ_[2] A]

/-- Any proposed Jacobian with values tangent is realizable. -/
private theorem jet (d : A →L[ℚ_[2]] A) (hd : ∀ x, d x ∈ tangent H) :
    ∃ f : A → A, f 0 = 1 ∧ HasStrictFDerivAt f d 0 ∧ ∀ᶠ x in 𝓝 0, f x ∈ H := by
  let b := finBasis ℚ_[2] A
  let l i := (b.coord i).toContinuousLinearMap
  let c i := (ContinuousLinearMap.toSpanSingleton ℚ_[2] (d (b i))).comp (l i)
  have e : d = ∑ i, c i := by
    ext x
    simp only [c, sum_apply, ContinuousLinearMap.comp_apply]
    calc
      _ = d (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp [l]
  rw [e]
  generalize (Finset.univ : Finset (Fin (finrank ℚ_[2] A))) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨_, rfl, hasStrictFDerivAt_const 1 _, Eventually.of_forall fun _ => H.one_mem⟩
  | @insert i s hi ih =>
    obtain ⟨f, h, a, m⟩ := ih
    obtain ⟨g, k, dg, n⟩ := hd (b i)
    have dg : HasStrictDerivAt g (d (b i)) (l i 0) := by simpa
    have dd : HasStrictFDerivAt (fun x => g (l i x)) (c i) 0 :=
      dg.hasStrictFDerivAt.comp _ (l i).hasStrictFDerivAt
    rw [Finset.sum_insert hi]
    refine ⟨f * fun x => g (l i x), by simp [h, k], by simpa [h, k] using a.mul' dd, ?_⟩
    have t : Tendsto (l i) (𝓝 0) (𝓝 0) := by simpa using (l i).continuous.tendsto 0
    exact (m.and (t.eventually n)).mono fun _ hp => H.mul_mem hp.1 hp.2

/-- Inverse function theorem with a linear defect. -/
theorem around (D : End ℚ_[2] A) (hd : ∀ x, x - D x ∈ tangent H) :
    ∀ᶠ y in 𝓝 (1 : A), ∃ x, y - D x ∈ H := by
  have := FiniteDimensional.complete ℚ_[2] A
  let d := LinearMap.toContinuousLinearMap D
  obtain ⟨f, h, a, m⟩ := jet (ContinuousLinearMap.id _ _ - d) hd
  have g : HasStrictFDerivAt (fun x => f x + d x)
      (ContinuousLinearEquiv.refl ℚ_[2] A : A →L[ℚ_[2]] A) 0 := by
    simpa using! a.add d.hasStrictFDerivAt
  rw [show 1 = f 0 + d 0 by simp [h], ←g.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [m] with x hx
  exact ⟨x, by simpa [d]⟩

private theorem inv {f : ℚ_[2] → A} {x} (h : f 0 = 1)
    (d : HasStrictDerivAt f x 0) :
    HasStrictDerivAt (fun t => Ring.inverse (f t)) (-x) 0 := by
  have := FiniteDimensional.complete ℚ_[2] A
  have e := hasStrictFDerivAt_ringInverse (𝕜 := ℚ_[2]) (1 : Aˣ)
  rw [Units.val_one, inv_one, Units.val_one] at e
  have a := (show HasStrictFDerivAt _ _ (f 0) from h.symm ▸ e)
  simpa [ContinuousLinearMap.mulLeftRight_apply, h] using
    (a.comp _ d.hasStrictFDerivAt).hasStrictDerivAt

theorem bracket (unit : ∀ x ∈ H, IsUnit x)
    (comm : ∀ x ∈ H, ∀ y ∈ H, x*y*Ring.inverse x*Ring.inverse y ∈ N)
    {x y} (hx : x ∈ tangent H) (hy : y ∈ tangent H) :
    x*y - y*x ∈ tangent N := by
  have turn (z) (hz : z ∈ H) : z*y*Ring.inverse z - y ∈ tangent N := by
    have eq := Ring.mul_inverse_cancel z (unit z hz)
    obtain ⟨f, h, d, m⟩ := hy
    refine ⟨fun t => z * f t * Ring.inverse z * Ring.inverse (f t),
      by simp [h, eq], ?_, m.mono fun _ ht => comm z hz _ ht⟩
    simpa [h, eq, sub_eq_add_neg] using!
      ((d.const_mul z).mul_const (Ring.inverse z)).mul (inv h d)
  obtain ⟨f, h, d, m⟩ := hx
  have a : HasStrictDerivAt (fun t => f t * y * Ring.inverse (f t)) (x*y - y*x) 0 := by
    simpa [h, sub_eq_add_neg] using! (d.mul_const y).mul (inv h d)
  apply (tangent N).closed_of_finiteDimensional.mem_of_tendsto a.hasDerivAt.tendsto_slope
  filter_upwards [m.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module, h, one_mul, Ring.inverse_one, mul_one]
  exact (tangent N).smul_mem _ (turn _ ht)

open NormedSpace FormalMultilinearSeries
open scoped NNReal

omit [FiniteDimensional ℚ_[2] A] in
private theorem radius : 0 < (expSeries ℚ_[2] A).radius := by
  let p := expSeries ℚ_[2] A
  suffices ((2⁻¹ : ℝ≥0) : ENNReal) ≤ p.radius from lt_of_lt_of_le (by positivity) this
  apply p.le_radius_of_bound (max 1 ‖p 0‖)
  intro n
  rcases n.eq_zero_or_pos with h|h
  · subst n; simp
  apply le_max_of_le_left
  simp only [NNReal.coe_inv, NNReal.coe_ofNat]
  rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
  unfold p
  rw [expSeries_eq_ofScalars]
  refine (ofScalars_norm_le _ _ _ h).trans ?_
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (padicValNat_factorial_le 2 n)

private theorem exp_tangent (closed : IsClosed (H : Set A))
    (x) (hx : x ∈ Metric.eball 0 (expSeries ℚ_[2] A).radius)
    (hy : exp x ∈ H) : x ∈ tangent H := by
  have := FiniteDimensional.complete ℚ_[2] A
  have ball (t : ℤ_[2]) : (t : ℚ_[2]) • x ∈ Metric.eball 0 (expSeries ℚ_[2] A).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at *
    rw [norm_smul]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) t.2)) hx
  have cont : Continuous (fun t : ℤ_[2] => exp ((t : ℚ_[2]) • x)) :=
    continuousOn_exp.comp_continuous (by fun_prop) ball
  have path (t : ℤ_[2]) : exp ((t : ℚ_[2]) • x) ∈ H := by
    refine PadicInt.denseRange_natCast.induction_on t (closed.preimage cont) ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, PadicInt.coe_add, PadicInt.coe_one, add_smul, one_smul,
        exp_add_of_commute_of_mem_ball ((Commute.refl x).smul_left _) (ball _) hx]
      exact H.mul_mem ih hy
  refine ⟨fun t => exp (t • x), by simp, ?_, ?_⟩
  · simpa using hasStrictDerivAt_exp_smul_const_of_mem_ball x _ (ball 0)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℚ_[2]) one_pos] with t ht
    exact path ⟨t, (show ‖t‖ < 1 by simpa [Metric.mem_ball] using ht).le⟩

/-- Near one, a closed monoid lies in any algebra containing the tangent. -/
theorem locally (closed : IsClosed (H : Set A))
    (S : Submodule ℚ_[2] A) (one : (1 : A) ∈ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) (le : tangent H ≤ S) :
    ∀ᶠ x in 𝓝 (1 : A), x ∈ H → x ∈ S := by
  have := FiniteDimensional.complete ℚ_[2] A
  have h : HasStrictFDerivAt exp
      (ContinuousLinearEquiv.refl ℚ_[2] A : A →L[ℚ_[2]] A) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos radius
  rw [← exp_zero, ← h.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [Metric.eball_mem_nhds (0 : A) (radius (A := A))] with x hx hy
  have hs := le (exp_tangent closed x hx hy)
  have hp (n : ℕ) : x^n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact mul _ ih _ hs
  apply S.closed_of_finiteDimensional.mem_of_tendsto
    (expSeries_hasSum_exp_of_mem_ball' x hx)
  exact Eventually.of_forall fun _ => Submodule.sum_mem _ fun _ _ => S.smul_mem _ (hp _)

end Tangent

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
