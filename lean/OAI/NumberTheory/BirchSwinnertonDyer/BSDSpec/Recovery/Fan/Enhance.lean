module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex
open scoped ContDiff Real

abbrev FilterOp := (ℂ → ℂ) → ℂ → ℂ

/-- Laplace transform (i.e. `Sonar.lap`). -/
def forth (f : ℝ → ℂ) (z : ℂ) := ∫ s : ℝ, exp (z*s) * f s

def back (h : ℂ → ℂ) (s : ℝ) := (∫ v : ℝ, exp (-I*v*s) * h (I*v)) / (2*π)

def Line (h : ℂ → ℂ) := Integrable fun v : ℝ => h (I*v)

structure Enhance (r c : ℝ) (J : ℝ → ℂ) (H : FilterOp) : Prop where
  rad : 0 ≤ r
  smooth : ContDiff ℝ ∞ J
  bound (s : ℝ) : ‖J s‖ ≤ c
  continuous {h} : Continuous h → Continuous (H h)
  diff {h} : Differentiable ℂ h → Differentiable ℂ (H h)
  norm_le {h} (hh : Continuous h) (z : ℂ) {b : ℝ}
    (hb : ∀ v : ℝ, |v| ≤ r → ‖h (z + I*v)‖ ≤ b) : ‖H h z‖ ≤ c * b
  translate (h : ℂ → ℂ) (a z : ℂ) :
    H (fun w => h (w+a)) z = H h (z+a)
  forth_mul {f} (hf : Continuous f) (hf' : HasCompactSupport f) :
    forth (fun s => f s * J s) = H (forth f)
  line {h} (hh : Continuous h) (hl : Line h) : Line (H h)
  back_mul {h} (hh : Continuous h) (hl : Line h) (s : ℝ) :
    back (H h) s = back h s * J s

theorem back_int {h} (hl : Line h) (s : ℝ) :
    Integrable fun v : ℝ => exp (-I*v*s) * h (I*v) :=
  hl.bdd_mul (by fun_prop) (ae_of_all _ fun v => show ‖_‖ ≤ 1 by simp [norm_exp])

theorem forth_int {f : ℝ → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (z : ℂ) : Integrable fun s : ℝ => exp (z*s) * f s :=
  ((show Continuous (fun s : ℝ => exp (z*s)) by fun_prop).mul hf)
    |>.integrable_of_hasCompactSupport hf'.mul_left

namespace Enhance
variable {r c : ℝ} {J : ℝ → ℂ} {H : FilterOp}

theorem nonneg (e : Enhance r c J H) : 0 ≤ c :=
  (norm_nonneg _).trans (e.bound 0)

theorem mono {r' c'} (e : Enhance r c J H) (hr : r ≤ r') (hc : c ≤ c') :
    Enhance r' c' J H :=
  { e with
    rad := e.rad.trans hr
    bound := fun s => (e.bound s).trans hc
    norm_le := fun hh z _ hb => (e.norm_le hh z (fun v hv => hb v (hv.trans hr))).trans
      (by gcongr; exact (norm_nonneg _).trans (hb 0 (by simpa using e.rad.trans hr)))
  }

theorem ident : Enhance 0 1 (fun _ => 1) (fun h => h) where
  rad := le_rfl
  smooth := contDiff_const
  bound _ := by simp
  continuous hh := hh
  diff hh := hh
  norm_le _ z _ hb := by simpa using hb 0 (by simp)
  translate _ _ _ := rfl
  forth_mul _ _ := by simp
  line _ hl := hl
  back_mul _ _ _ := by simp

theorem comp {r' c' J' H'} (e : Enhance r c J H) (e' : Enhance r' c' J' H') :
    Enhance (r+r') (c*c') (fun s => J' s * J s) (fun h => H (H' h)) where
  rad := add_nonneg e.rad e'.rad
  smooth := e'.smooth.mul e.smooth
  bound s := by
    rw [mul_comm, norm_mul]
    exact mul_le_mul (e.bound s) (e'.bound s) (norm_nonneg _) e.nonneg
  continuous hh := e.continuous (e'.continuous hh)
  diff hh := e.diff (e'.diff hh)
  norm_le hh z _ hb := by
    rw [mul_assoc]
    refine e.norm_le (e'.continuous hh) z fun v hv => e'.norm_le hh _ fun w hw => ?_
    rw [add_assoc, ← mul_add, ← ofReal_add]
    exact hb _ ((abs_add_le ..).trans (add_le_add hv hw))
  translate h a z := by
    rw [show H' (fun w => h (w+a)) = _ from funext (e'.translate h a), e.translate]
  forth_mul hf hf' := by
    simp only [← mul_assoc]
    rw [← e'.forth_mul hf hf']
    exact e.forth_mul (hf.mul e'.smooth.continuous) hf'.mul_right
  line hh hl := e.line (e'.continuous hh) (e'.line hh hl)
  back_mul hh hl s := by rw [e.back_mul (e'.continuous hh) (e'.line hh hl), e'.back_mul hh hl, mul_assoc]

theorem iterate (e : Enhance r 1 J H) (n : ℕ) :
    Enhance (n*r) 1 (fun s => J s ^ n) (H^[n]) := by
  induction n with
  | zero => simpa using! ident
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, Function.iterate_succ']
    simpa [pow_succ] using! e.comp ih

theorem sum {ι : Type*} (t : Finset ι) (p : ι → ℂ) (hr : 0 ≤ r)
    {j : ι → ℝ → ℂ} {f : ι → FilterOp} {a : ι → ℝ}
    (e : ∀ i ∈ t, Enhance r (a i) (j i) (f i)) :
    Enhance r (∑ i ∈ t, ‖p i‖ * a i) (fun s => ∑ i ∈ t, p i * j i s)
      (fun h z => ∑ i ∈ t, p i * f i h z) where
  rad := hr
  smooth := ContDiff.sum fun i hi => contDiff_const.mul (e i hi).smooth
  bound s := (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((e i hi).bound s) (norm_nonneg _))
  continuous hh := continuous_finsetSum _ fun i hi =>
    continuous_const.mul ((e i hi).continuous hh)
  diff hh := Differentiable.fun_sum fun i hi =>
    (differentiable_const _).mul ((e i hi).diff hh)
  norm_le hh z _ hb := by
    rw [Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((e i hi).norm_le hh z hb) (norm_nonneg _)
  translate h a z := Finset.sum_congr rfl fun i hi => by rw [(e i hi).translate]
  forth_mul {g} hg hg' := by
    funext z
    simp only [forth, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext s
      arg 2
      ext i
      rw [mul_left_comm (g s), mul_left_comm _ (p i)]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_const_mul, ← (e i hi).forth_mul hg hg']
      rfl
    · exact fun i hi => (forth_int (hg.mul (e i hi).smooth.continuous) hg'.mul_right z).const_mul _
  line hh hl := integrable_finsetSum t fun i hi =>
    Integrable.const_mul ((e i hi).line hh hl) _
  back_mul {h} hh hl s := by
    simp only [back, Finset.mul_sum]
    conv_lhs =>
      lhs
      arg 2
      ext v
      arg 2
      ext i
      rw [mul_left_comm _ (p i)]
    rw [integral_finsetSum, Finset.sum_div]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_const_mul, mul_div_assoc, ← back, (e i hi).back_mul hh hl, mul_left_comm]
      rfl
    · exact fun i hi => (back_int ((e i hi).line hh hl) _).const_mul _

end Enhance
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
