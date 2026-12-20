module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Pure
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PosSum
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Shear limits for probe degrees and band scores

Scale by `(nD)⁻²`; recover the original probe in the limit.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open C11EC Energy Filter MeasureTheory
open scoped Topology

def slideScale (D : ℤ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * (D : ℝ)⁻¹

variable {D : ℤ}

theorem slideScale_sq_pos (hD : D ≠ 0) :
    ∀ᶠ n in atTop, 0 < slideScale D n ^ 2 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold slideScale
  exact sq_pos_of_ne_zero (mul_ne_zero (by positivity) (inv_ne_zero (by exact_mod_cast hD)))

lemma tendsto_slideScale : Tendsto (slideScale D) atTop (𝓝 0) := by
  simpa only [zero_mul] using!
    tendsto_natCast_atTop_atTop (R := ℝ) |>.inv_tendsto_atTop |>.mul_const (D : ℝ)⁻¹

variable {I : Type} (B : BiDir)

lemma probeVec_limit (hD : D ≠ 0) (x : QCol I) :
    Tendsto (fun n => slideScale D n • probeVec x (B.slide (n * D)).z) atTop
      (𝓝 (probeVec x B.w)) := by
  have t := ((tendsto_slideScale (D := D)).smul_const (probeVec x B.z)).add_const (probeVec x B.w)
  rw [zero_smul, zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  funext ij
  simp [probeVec, slideScale]
  field_simp

section

variable [Fintype I] [DecidableEq I] [Nonempty I]
  {C : Sheet} [C.Tensor] {W : C.Ob} {β : Beta} (w : Plane β W)

lemma degree_slide_limit (hD : D ≠ 0) (x : QCol I)
    (A : (W.word I).columnShell.Free) (U : C.Cut) :
    let d := fun z => ((w.words.chart (colProbe x z)).free.D A).deg U
    Tendsto (fun n => slideScale D n ^ 2 * d (B.slide (n * D)).z) atTop (𝓝 (d B.w)) := by
  let g := (w.phase (probePhase x)).free.deg A U
  have e (z) : ((w.words.chart (colProbe x z)).free.D A).deg U =
      Form.ev () g (probeVec x z) (probeVec x z) := by
    change ((w.probe (probePhase x) (probeVec x z)).free.D A).deg U = _
    rw [Plane.free_probe]
    rfl
  simp only [e]
  have c : Continuous (fun v : I × Fin 2 → ℝ => Form.ev () g v v) :=
    Form.continuous_ev continuous_const continuous_id continuous_id
  refine ((c.tendsto _).comp (probeVec_limit B hD x)).congr ?_
  intro n
  simp [pow_two, mul_assoc]

end

lemma l1_slide_limit {α : Type*} [MeasurableSpace α] (μ : Measure α) (D : ℤ)
    (a b : α → ℝ) :
    Tendsto (fun n => ∫ r, |slideScale D n ^ 2 * (n * b r + (n : ℝ)^2 * a r)
        - (D : ℝ)⁻¹^2 * a r| ∂μ) atTop (𝓝 0) := by
  have t := (((tendsto_slideScale (D := D)).mul_const (D : ℝ)⁻¹).abs).mul_const (∫ r, |b r| ∂μ)
  rw [zero_mul, abs_zero, zero_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  dsimp only
  rw [← abs_mul, slideScale]
  congr 1
  field_simp
  ring

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
