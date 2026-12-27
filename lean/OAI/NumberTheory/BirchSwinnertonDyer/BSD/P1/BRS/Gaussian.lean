module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp

/-!
# Gaussian insertion, contour shift and reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory
open scoped Real

def rail (c y : ℝ) := (c : ℂ) + I * y

@[simp] lemma rail_re (c y : ℝ) : (rail c y).re = c := by simp [rail]
@[simp] lemma rail_im (c y : ℝ) : (rail c y).im = y := by simp [rail]

variable {c B : ℝ}

lemma continuous_rail {f : ℂ → ℂ} (hf : ∀ z : ℂ, z.re = c → ContinuousAt f z) :
    Continuous (fun y => f (rail c y)) :=
  continuous_iff_continuousAt.mpr fun y =>
    (hf _ (rail_re c y)).comp (by unfold rail; fun_prop)

def gauss (η : ℝ) (w : ℂ) := exp (η * (w - 1/2)^2)

lemma gauss_an (η : ℝ) (w : ℂ) : AnalyticAt ℂ (gauss η) w := by
  unfold gauss; fun_prop

lemma gauss_norm (η : ℝ) (w : ℂ) :
    ‖gauss η w‖ = Real.exp (η * ((w.re - 1/2)^2 - w.im^2)) := by
  simp [gauss, sq, norm_exp]

variable {η : ℝ}

private lemma decay {f : ℂ → ℂ} (g : ExpBound c f) (p : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box c, ‖gauss η w * f w‖ ≤ C * Real.exp (-|w.im|) := by
  obtain ⟨A, b, hA, H⟩ := g
  refine ⟨A * Real.exp (η * (c - 1/2)^2 + (b+1)^2 / (4*η)), by positivity, fun w hw => ?_⟩
  rw [norm_mul, gauss_norm]
  grw [H w hw]
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  gcongr 2
  have hr := mem_box.mp hw
  grw [show (w.re - 1/2)^2 ≤ (c - 1/2)^2 from sq_le_sq.mpr (hr.trans (le_abs_self _))]
  suffices (b+1)*|w.im| - η*w.im^2 ≤ (b+1)^2 / (4*η) by linarith
  rw [le_div_iff₀ (by positivity), ← sq_abs w.im]
  nlinarith [sq_nonneg (2*η*|w.im| - (b+1))]

/-- Vertical Cauchy with change of variables w ↦ 1 − w on the left line. -/
private lemma shift {s : ℂ} {f : ℂ → ℂ}
    (hs : s.re ∈ Ioo (1-c) c)
    (af : AnalyticOnNhd ℂ f (box c))
    (bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ box c, ‖f w‖ ≤ C * Real.exp (-|w.im|)) :
    (∫ y : ℝ, f (rail c y) / (rail c y - s) -
      f (1-rail c y) / (1-rail c y - s)) = 2 * π * f s := by
  obtain ⟨C, hC, H⟩ := bd
  have ic {x} (hx : x ∈ Icc (1-c) c) : Integrable (fun y => f (rail x y)) := by
    have ct := continuous_rail (c := x) (f := f) fun z hz =>
      (af _ (show z.re ∈ Icc _ _ from hz.symm ▸ hx)).continuousAt
    refine ((integrable_exp_neg_abs zero_lt_one).const_mul C).mono' ct.aestronglyMeasurable
      (.of_forall fun y => ?_)
    simpa using H (rail x y) (show (rail x y).re ∈ Icc _ _ by simpa using hx)
  have hc := (hs.1.trans hs.2).le
  have il := ic (left_mem_Icc.mpr hc)
  have ir := ic (right_mem_Icc.mpr hc)
  simp only [show ∀ y : ℝ, 1 - rail c y = rail (1-c) (-y) by
    intro y; simp only [rail, ofReal_neg, ofReal_sub, ofReal_one]; ring]
  rw [integral_sub]
  · rw [integral_neg_eq_self (fun y => f (rail (1-c) y) / (rail (1-c) y - s))]
    exact vertical_cauchy hs af.differentiableOn il ir
      ⟨C, fun z hz => (H z hz).trans (mul_le_of_le_one_right hC (by simp))⟩
  · exact integrable_vertical_div hs.2.ne ir
  · exact (integrable_vertical_div hs.1.ne' il).comp_neg

variable {V Q : ℂ → ℂ}

private lemma rod_growth (d : Slice) : ExpBound c d.rod := by
  have hg : ExpBound c (fun w => high d.e (-(w/2))) := by
    obtain ⟨M, h⟩ := d.power (-c/2-1)
    refine ExpBound.bounded (A := M) (fun w hw => ?_)
    have g : 1 ≤ (-(w/2)).re - (-c/2-1) := by rw [neg_re, div_ofNat_re]; linarith [hw.2]
    exact (h.bound_high (by linarith)).trans (div_le_self h.nonneg g)
  have i := ExpBound.id (c := c)
  exact ((ExpBound.const _).mul (i.sub (.const _))).mul
    (i.add ((i.sub (.const _)).mul (((i.mul hg).mul (.const _)).sub (.const _))))

lemma rail_mem (hc : 1/2 ≤ c) (y : ℝ) : rail c y ∈ box c := by
  change (rail c y).re ∈ Icc _ _
  rw [rail_re]
  exact right_mem_Icc.mpr (by linarith)

/-- The Gaussian-regularized integral after shifting. -/
lemma regularized (d : Slice) (h : Factors V B Q)
    (hc : c - 1/2 < min B 1) (hc' : 1 < c) (p : 0 < η) :
    (∫ y : ℝ, gauss η (rail c y) * (V (rail c y) * series d.b (rail c y))) =
      2 * π * (gauss η d.s * V d.s) := by
  have hs : d.s.re ∈ Ioo (1-c) c := ⟨by linarith [d.pos], d.lt.trans hc'⟩
  let f := fun w => gauss η w * (Q w * d.rod w)
  have af : AnalyticOnNhd ℂ f (box c) :=
    fun w hw => (gauss_an η w).mul ((h.analytic hc w hw).mul (d.rod_an w))
  have bd := decay ((h.growth hc hc').mul (rod_growth d)) p
  rw [h.eq hc d.s (show d.s.re ∈ Icc _ _ from Ioo_subset_Icc_self hs), ← d.rod_s,
    ← shift hs af bd]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [f, h.reflect]
  have cl : 1/2 ≤ c := by linarith
  rw [h.eq hc _ (rail_mem cl y), mul_assoc (Q _), d.identify (by simpa : 1 < (rail c y).re)]
  have ge (w : ℂ) : gauss η (1-w) = gauss η w := by
    unfold gauss
    rw [show (1-w-1/2)^2 = (w-1/2)^2 by ring]
  rw [ge]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
