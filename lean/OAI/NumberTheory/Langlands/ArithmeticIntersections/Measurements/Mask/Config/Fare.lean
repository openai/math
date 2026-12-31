module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Flight
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Exact baseline rates and vanishing correction from cutoffs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter Topology

variable {I J W : Type} (r : Config I J W)

def actual (n : ℕ) (i) := 2 * r.bonus i * dslope Real.log r.far (r.speed n i)

variable [Fintype I]

/-- Correction for the exact cutoff cost. -/
def error (n : ℕ) : ℝ :=
  (∑ i, ∑ _ : Bool, r.actual n i) - r.bonusFee

lemma tendsto_error {r : Config I J W} (h : r.Valid) : Tendsto r.error atTop (𝓝 0) := by
  have hd := Real.hasDerivAt_log (h.near_pos.trans h.near_lt).ne'
  have h1 := continuousAt_dslope_same.mpr hd.differentiableAt
  have h2 (i) : Tendsto (fun n => r.actual n i) atTop (𝓝 (2 * r.bonus i / r.far)) := by
    simpa only [Function.comp_apply,actual,dslope_same,hd.deriv,div_eq_mul_inv] using
      (h1.tendsto.comp (h.tendsto_speed i)).const_mul (2 * r.bonus i)
  rw [← sub_self r.bonusFee]
  exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun _ _ => h2 i))).sub_const _

variable [Fintype J]

def stripRent (m : ℝ) (n : ℕ) : ℝ :=
  ∑ _ : I, ∑ s, ∑ _ : J, r.span n * stripRate r.near r.far m s

def rent (m : ℝ) (n : ℕ) : ℝ :=
  r.fuel n m + r.stripRent m n

def fare (m : ℝ) (n : ℕ) : ℝ :=
  r.rent m n + r.maskFee

variable {r} {m : ℝ} {n : ℕ}

omit [Fintype I] [Fintype J] in
private lemma fly_fee (h : r.Valid) (hm : 0 < m) (hn : r.Long n) (i s) :
    (r.flight n i s).fee m = r.span n * cutRate r.far m + r.actual n i := by
  have he := sub_smul_dslope Real.log r.far (r.speed n i)
  obtain he' : _ := congrArg (r.span n * ·) he
  rw [smul_eq_mul,← mul_assoc, show r.span n * (r.speed n i - r.far) = -r.bonus i by
      simp [speed,mul_div_cancel₀ _ hn.span.ne']] at he'
  rw [VCut.fee,hn.abs_slope,cutRate,one_div,one_div,Real.log_inv,Real.log_inv,
    Real.log_mul hm.ne' (hn.speed i).ne',
    Real.log_mul hm.ne' (h.near_pos.trans h.near_lt).ne']
  dsimp only [actual,flight]
  linear_combination 2*he'

lemma fare_eq (h : r.Valid) (hm : 0 < m) (hn : r.Long n) :
    r.fare m n = r.fee m n + r.error n := by
  simp only [fare,rent,fuel,fly_fee h hm hn,fee,error,wireRate,stripRent,
    Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  abel

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
