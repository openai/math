module

public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Probe
public import OAI.AlgebraicGeometry.Langlands.Betti.Window.Match
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Flat integral and Stokes with compact support.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Set _root_.MeasureTheory
open scoped ContDiff

variable {n : ℕ}

section Flat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V n → E}

lemma integrable_pd (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : V n) :
    Integrable (pd v f) := by
  have h : Continuous (pd v f) := continuous_iff_continuousAt.mpr
    fun _ => (pd_cd v hf.contDiffAt).continuousAt
  exact h.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)

lemma integral_pd (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : V n) :
    ∫ z, pd v f z = 0 := by
  simpa [pd] using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := v) (by simp)
    (by simp only [one_smul]; exact integrable_pd hf hc v)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => hf.differentiable (by simp) _)

lemma integral_delta {f : V n → Blade n} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (t : Cot n →ₗ[ℂ] Cot n) (L : Blade n →L[ℝ] ℂ) :
    ∫ z, L (Blade.δ t f z) = 0 := by
  simp only [Blade.δ, map_sum]
  let M i := L.comp (Blade.mulL (Blade.cov (t (dual i))))
  change ∫ z, ∑ i, M i (pd (vec i) f z) = 0
  rw [integral_finsetSum _ (fun i _ => (M i).integrable_comp (integrable_pd hf hc _))]
  apply Finset.sum_eq_zero
  intro i _
  rw [(M i).integral_comp_comm (integrable_pd hf hc _), integral_pd hf hc, map_zero]

end Flat

namespace Form

lemma total_flat_on (a : Form (V n)) {s : Set (V n)} (hs : MeasurableSet s) (ha : a.supp ⊆ s) :
    total n a = ∫ z in s, Blade.top (a.ev id z) :=
  (a.patch_integral (Window.refl _) hs (subset_univ _)
    (ha.trans (image_id _).symm.subset)).2

lemma total_flat (a : Form (V n)) : total n a = ∫ z, Blade.top (a.ev id z) := by
  rw [total_flat_on a MeasurableSet.univ (subset_univ _), Measure.restrict_univ]

lemma stokes_flat {a : Form (V n)} (ha : a.Compactly) :
    total n (d a) = 0 := by
  have hc : HasCompactSupport (a.ev id) :=
    show IsCompact (tsupport (a.ev id)) from (supp_coord a) ▸ (show IsCompact a.supp from ha)
  rw [total_flat]
  simp_rw [ev_d a (plot_id _)]
  exact integral_delta (contDiff_iff_contDiffAt.mpr fun _ => a.cd (plot_id _))
    hc .id (Blade.top.toContinuousLinearMap.restrictScalars ℝ)

variable {X : Type} [TopologicalSpace X] [PlotSpace X] [MeasurableSpace X] [BorelSpace X]
  [Nice X] [PureDim X n]

lemma patch_total (e : Patch X n) (a : Form X) (ha : a.supp ⊆ e.target) :
    total n a = ∫ z in e.source, a.read e z :=
  (a.patch_integral e e.ms Subset.rfl (by rwa [e.image_source_eq_target])).2

lemma total_match {e : Patch X n} {a : Form (V n)} {b : Form X}
    (h : e.Match a b) (ha : a.supp ⊆ e.source) (hb : b.supp ⊆ e.target) :
    total n a = total n b := by
  rw [patch_total e b hb, total_flat_on a e.ms ha]
  exact setIntegral_congr_fun e.ms fun _ hz =>
    congrArg Blade.top (Window.match_patch.mp h _ hz)

lemma stokes_patch (e : Patch X n) {a : Form X} (ha : a.Compactly)
    (hs : a.supp ⊆ e.target) : total n (d a) = 0 := by
  obtain ⟨b,h,hb,hbs⟩ := e.transport ha hs
  rw [← total_match h.d ((supp_d _).trans hbs) ((supp_d _).trans hs)]
  exact stokes_flat hb

variable (n)

lemma stokes {a : Form X} (ha : a.Compactly) : total n (d a) = 0 := by
  obtain ⟨f,hf,h⟩ := patch_partition (X := X) n
  obtain ⟨r,hr⟩ := hf.piece_decomposition ha
  rw [← hr, map_sum, total_sum (fun _ _ => (ha.mul_left _).d.lOne n)]
  apply Finset.sum_eq_zero
  intro e _
  exact stokes_patch e (ha.mul_left _)
    ((supp_mul_left _ _).trans (by rw [hf.piece_supp]; exact h e))

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
