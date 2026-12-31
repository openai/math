module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Integral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Probe a form by positive densities. Equal total masses for all probes
determine its integrability and integral. Patch law for probe measures;
the tool for global change-of-variables.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Set _root_.MeasureTheory
open scoped ENNReal

namespace Form

structure Probe where
  eval : ℂ → ℝ≥0∞
  cont : Continuous eval
  scale {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : eval (c * z) = ENNReal.ofReal c * eval z

namespace Probe

lemma zero (p : Probe) : p.eval 0 = 0 := by simpa using p.scale le_rfl 0

def norm : Probe where
  eval z := ‖z‖ₑ
  cont := continuous_enorm
  scale hc z := by rw [enorm_mul, ← ofReal_norm, Complex.norm_of_nonneg hc]

def part (L : ℂ →L[ℝ] ℝ) : Probe where
  eval z := ENNReal.ofReal (L z)
  cont := ENNReal.continuous_ofReal.comp L.continuous
  scale hc z := by rw [← Complex.real_smul, map_smul, smul_eq_mul, ENNReal.ofReal_mul hc]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α → ℂ} {g : β → ℂ}

lemma transfer (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (h : ∀ p : Probe, ∫⁻ x, p.eval (f x) ∂μ = ∫⁻ y, p.eval (g y) ∂ν) :
    (Integrable f μ ↔ Integrable g ν) ∧ ∫ x, f x ∂μ = ∫ y, g y ∂ν := by
  have hm : HasFiniteIntegral f μ ↔ HasFiniteIntegral g ν :=
    (congrArg (· < ⊤) (h norm)).to_iff
  have hi : Integrable f μ ↔ Integrable g ν :=
    ⟨fun hi => ⟨hg, hm.mp hi.hasFiniteIntegral⟩, fun hi => ⟨hf, hm.mpr hi.hasFiniteIntegral⟩⟩
  refine ⟨hi, ?_⟩
  by_cases hj : Integrable f μ
  · have he (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x ∂μ) = L (∫ y, g y ∂ν) := by
      rw [← L.integral_comp_comm hj, ← L.integral_comp_comm (hi.mp hj),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp hj),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (L.integrable_comp (hi.mp hj))]
      exact congrArg₂ (· - ·) (congrArg ENNReal.toReal (h (part L)))
        (congrArg ENNReal.toReal (h (part (-L))))
    exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)
  · rw [integral_undef hj, integral_undef (hi.not.mp hj)]

end Probe
variable {X : Type} [TopologicalSpace X] [PlotSpace X] [MeasurableSpace X] [BorelSpace X]
  [Nice X] (n : ℕ) [PureDim X n]

def mass (p : Probe) (a : Form X) : Measure X :=
  (measure X n).withDensity fun x => p.eval (ratio n a x)

lemma mass_univ (p : Probe) (a : Form X) :
    mass n p a univ = ∫⁻ x, p.eval (ratio n a x) ∂measure X n := by
  rw [mass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

lemma lOne_iff_mass (a : Form X) : LOne n a ↔ mass n Probe.norm a univ < ⊤ := by
  rw [mass_univ]
  exact ⟨fun h => h.int.hasFiniteIntegral, fun h =>
    ⟨(ratio_cont n a).aestronglyMeasurable, h⟩⟩

lemma transfer {Y : Type} [TopologicalSpace Y] [PlotSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nice Y] [PureDim Y n] {a : Form X} {b : Form Y}
    (h : ∀ p, mass n p a univ = mass n p b univ) :
    (LOne n a ↔ LOne n b) ∧ total n a = total n b :=
  Probe.transfer (ratio_cont n a).aestronglyMeasurable (ratio_cont n b).aestronglyMeasurable
    (by simpa only [mass_univ] using h)

variable (p : Probe) (a : Form X)

lemma mass_null {s : Set X} (hs : MeasurableSet s) (h : PatchNull n s) :
    mass n p a s = 0 :=
  withDensity_absolutelyContinuous _ _ (patchNull_zero hs h)

lemma mass_zero {s : Set X} (hs : MeasurableSet s) (h : ∀ x ∈ s, ratio n a x = 0) :
    mass n p a s = 0 := by
  rw [mass, withDensity_apply _ hs,
    setLIntegral_congr_fun (g := fun _ => 0) hs, lintegral_zero]
  intro x hx
  exact (congrArg p.eval (h x hx)).trans p.zero

lemma mass_full {s : Set X} (hs : MeasurableSet s) (h : ∀ x, x ∉ s → ratio n a x = 0) :
    mass n p a s = mass n p a univ := by
  rw [← measure_add_measure_compl hs, mass_zero n p a hs.compl h, add_zero]

variable {n}

lemma mass_image (e : Patch X n) {s : Set (V n)}
    (hs : MeasurableSet s) (hs' : s ⊆ e.source) :
    mass n p a (e '' s) = ∫⁻ z in s, p.eval (a.read e z) := by
  have hm : Measurable (fun x => p.eval (ratio n a x)) :=
    (p.cont.comp (ratio_cont n a)).measurable
  rw [mass, withDensity_apply _ (e.mimg hs hs'), lintegral_image e hs hs' hm]
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [← p.scale (weight_pos (hs' hz)).le, weight_mul_ratio a (hs' hz)]

lemma patch_integral (e : Patch X n) {s : Set (V n)}
    (hs : MeasurableSet s) (hs' : s ⊆ e.source)
    (ha : a.supp ⊆ e '' s) :
    (LOne n a ↔ IntegrableOn (a.read e) s) ∧
    total n a = ∫ z in s, a.read e z := by
  have hc : ContinuousOn (a.read e) s :=
    fun _ hz => (a.read_cont e (hs' hz)).continuousWithinAt
  refine Probe.transfer (ratio_cont n a).aestronglyMeasurable
    (hc.aestronglyMeasurable hs) fun p => ?_
  rw [← mass_univ, ← mass_image p a e hs hs']
  exact (mass_full n p a (e.mimg hs hs') fun _ hx =>
    ratio_zero_off n fun h => hx (ha h)).symm

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
