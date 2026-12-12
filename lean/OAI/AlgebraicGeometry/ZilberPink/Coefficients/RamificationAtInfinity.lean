module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.NegativeCycles
import Mathlib.Analysis.Polynomial.Basic

/-!
# Infinity puncture

At infinity there is just one cluster; use the wave corrected by
dividing by t^(N/2+1). Its 2N-th power times x tends to a nonzero
constant, by leading-term asymptotics.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

open Filter
open scoped _root_.Topology
open FlagGeneration.CurveDetection.CocycleAction

def half := D.N/2 + 1

private lemma cancellation (t k r : ℂ) (ht : t ≠ 0) (hr : r ≠ 0) :
    (k * (t^D.N * t^D.N) / (r * t^(D.N-1)) / (t^D.half)^2)^D.N * t^D.N = (k/r)^D.N := by
  rw [← mul_pow, div_div, ← pow_mul]
  congr 1
  rw [div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ ht)) (pow_ne_zero _ ht)) hr]
  have e : D.N - 1 + D.half * 2 = D.N + D.N + 1 := by
    obtain ⟨a,h⟩ := D.even
    have := D.pos
    unfold half; omega
  rw [mul_assoc r, ← pow_add t (D.N - 1), e]
  ring

open Polynomial Asymptotics in
lemma infinity_ratio (m : ℂ → D.J.Mark)
    (hx : Tendsto (fun z => D.f (D.T (m z))) high (Bornology.cobounded ℂ)) :
    Steady (fun z => D.wave D.half (m z) ^ (2 * D.N) * D.f (D.T (m z))) := by
  let t := fun z => D.T (m z)
  have ht : Tendsto t high (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact] at hx ⊢
    have c : Continuous (D.f (R := ℂ)) := by unfold f; fun_prop
    exact (show Tendsto t high (comap D.f (cocompact ℂ)) from
      tendsto_comap_iff.mpr hx).mono_right (comap_cocompact_le c)
  let r := (derivative (D.p (0 : ℂ))).leadingCoeff
  have hr : r ≠ 0 :=
    leadingCoeff_ne_zero.mpr (derivative_ne_zero.mpr (by rw [D.degree]; exact D.pos.ne'))
  have a (b : ℂ) : (fun z => D.f (t z) - b) ~[high] (fun z => t z ^ D.N) := by
    simpa only [Function.comp_def, eval_p, (D.monic b).leadingCoeff, one_mul, D.degree]
      using (isEquivalent_cobounded_leading_monomial (P := D.p b)).comp_tendsto ht
  have x : (fun z => D.f (t z)) ~[high] (fun z => t z ^ D.N) := by simpa using a 0
  have s : (fun z => D.f' (t z)) ~[high] (fun z => r * t z ^ (D.N-1)) := by
    simpa only [Function.comp_def, eval_derivative_p, natDegree_derivative, D.degree]
      using (isEquivalent_cobounded_leading_monomial (P := derivative (D.p 0))).comp_tendsto ht
  have e : (fun z => D.wave D.half (m z) ^ 2) ~[high]
      (fun z => D.k * (t z ^ D.N * t z ^ D.N) /
        (r * t z ^ (D.N-1)) / (t z ^ D.half)^2) := by
    simp only [wave, div_pow, root_formula]
    exact ((((show (fun _ => D.k) ~[high] _ from .refl).mul (x.mul (a D.c))).div s).div
      (show (fun z => (t z ^ D.half)^2) ~[high] _ from .refl))
  simp only [pow_mul]
  exact ⟨_,pow_ne_zero D.N (div_ne_zero D.k_ne hr), ((e.pow D.N).mul x).symm.tendsto_nhds
    (tendsto_const_nhds.congr (fun z => (D.cancellation (t z) D.k _ (D.T_ne _) hr).symm))⟩

lemma infinity_packet (a) (M) (ha : Meridian D.U.toArithmeticSystem a M)
    (x : ℂ → ℂ) (hx : AnalyticAt ℂ x 0) (z0 : x 0 = 0) (d : deriv x 0 ≠ 0)
    (coord_cond : ∀ᶠ z in high, coord (a z) = (x (q z))⁻¹) :
    M.val ^ D.N = -1 := by
  have step : Steady (fun z => (coord (a z))⁻¹ / q z) := by
    refine (disk_step x hx d).congr ?_
    filter_upwards [coord_cond] with z e
    rw [z0, e, inv_inv, sub_zero]
  have nz (s : D.H.Mark) : coord s ≠ 0 :=
    ((good_iff _ _ _).mp (D.base.good_coord _)).1
  have tx : Tendsto (fun z => coord (a z)) high (Bornology.cobounded ℂ) := by
    have l : Tendsto (fun z => x (q z)) high (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨z0 ▸ hx.continuousAt.tendsto.comp (tendsto_q.mono_right nhdsWithin_le_nhds), by
          filter_upwards [coord_cond] with z e
          exact fun h => nz _ (e.trans (by rw [show x (q z) = 0 from h, _root_.inv_zero]))⟩
    exact (tendsto_inv₀_nhdsNE_zero.comp l).congr' (coord_cond.mono fun _ h => h.symm)
  have size (i) : D.cycleLength (fun _ => 0) i = D.N := by simp [cycleLength,I]
  have p := D.negative M a ha (fun _ => 0) D.half (fun _ => 0)
    (fun _ => tendsto_const_nhds) (fun i => by
      rw [size]
      have u := D.infinity_ratio (fun z => D.g.sheetLift i (a z)) (by simpa only [f_sheetLift])
      refine (u.mul step).congr (Eventually.of_forall (fun z => ?_))
      dsimp only
      rw [f_sheetLift, ← mul_div_assoc, mul_inv_cancel_right₀ (nz _)])
  exact proj_ext (fun i => by simpa [size] using p.power i)

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
