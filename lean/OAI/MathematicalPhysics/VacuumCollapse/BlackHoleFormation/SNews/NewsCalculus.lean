module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsPlots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Ends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Evaluating news, memory and energy

The evaluation and angular measurement kernels give jointly smooth families
when applied to smooth plots in Schwartz news. Use the compactified waveform
to write the memory and flux as integrals on a compact interval,
substituting `t = tan r`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open Ends

open SmoothBranching.News _root_.Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

namespace Measurements

open MeasureTheory Real

local notation "b" => (π/2 : ℝ)

lemma compactify {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F}
    (h : ∀ r, 0 < cos r → (cos r)⁻¹ ^ 2 • f (sin r / cos r) = g r) :
    ∫ t, f t = ∫ r in -b..b, g r := by
  have d (r) (hr : r ∈ Ioo (-b) b) : HasDerivWithinAt tan ((cos r)⁻¹ ^ 2) (Ioo (-b) b) r := by
    rw [inv_pow, ← one_div]
    exact (hasDerivAt_tan (cos_pos_of_mem_Ioo hr).ne').hasDerivWithinAt
  have le : -b ≤ b := by linarith [pi_pos]
  rw [← setIntegral_univ, ← image_tan_Ioo,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo d
      strictMonoOn_tan.monotoneOn,
    intervalIntegral.integral_of_le le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [tan_eq_sin_div_cos]
  exact h r (cos_pos_of_mem_Ioo hr)

/-- The news kernel on the compact interval. -/
def wave (k : ℕ) (f : SNews) (n : V 3) (r : ℝ) :=
  value f.val k (cos r, sin r, n)

lemma mem (f : SNews) :
    memory f.val = fun n => ∫ r in -b..b, wave 2 f n r := by
  funext n
  refine compactify fun r hr => ?_
  rw [wave, value, ite_eq_left hr, f.schwartz.toSmooth.axis_dir]

lemma br (f g : SNews) :
    bracket f.val g.val = fun n =>
      ∫ r in -b..b, fluxPair (wave 2 f n r) (wave 0 g n r) := by
  funext n
  refine compactify fun r hr => ?_
  simp [wave, value, hr, f.schwartz.toSmooth.axis_dir, g.schwartz.toSmooth.axis_dir, pair_smul_left]

def D : Set X := {p | p.2.2 ≠ 0} ∩ ({p | p.1 ≠ 0} ∪ {p | p.2.1 ≠ 0})

lemma openD : IsOpen D :=
  (isOpen_ne_fun continuous_snd.snd continuous_const).inter
    ((isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_ne_fun continuous_snd.fst continuous_const))

lemma arc (r : ℝ) {n : V 3} (hn : n ≠ 0) : (cos r, sin r, n) ∈ D := by
  refine ⟨hn, ?_⟩
  change cos r ≠ 0 ∨ sin r ≠ 0
  by_contra! h
  simpa [h] using sin_sq_add_cos_sq r

lemma kernel (k : ℕ) : Kernel D (fun f => value f.val k) where
  add _ _ p _ := by by_cases h : 0 < p.1 <;> simp [value, h, smul_add]
  smul _ _ p _ := by by_cases h : 0 < p.1 <;> simp [value, h]; exact smul_comm ..
  varies f p hp := by
    have h : p.1 = 0 → p.2.1 ≠ 0 := fun e => hp.2.resolve_left (fun h => h e)
    refine (((value_tends (p := p) k hp.1 h).reindex
      (tendsto_iff.mp (tendsto_id (x := 𝓝 f)))).add
        (value_cd f.schwartz k hp.1 h).tendsCAt).congr ?_ ?_
    · exact .of_forall fun z => by
        by_cases hz : 0 < z.2.1 <;> simp [value, hz, smul_sub]
    · exact .of_forall fun _ => zero_add _

lemma pair_cd : ContDiff ℝ ∞ (Function.uncurry fluxPair) := by
  unfold Function.uncurry fluxPair
  fun_prop

end Measurements
open Measurements

/-! ### Convergence -/

section
variable {ι : Type*} {l : Filter ι} {f g : ι → SNews} {f₀ g₀ : SNews} {n : V 3}

open Real in
lemma tendsto_wave (hf : Tendsto f l (𝓝 f₀)) (hn : n ≠ 0) (k : ℕ) (r : ℝ) :
    TendsCAt ∞ l (fun i p => wave k (f i) p.1 p.2)
      (fun p => wave k f₀ p.1 p.2) (n, r) := by
  have h : ContDiffAt ℝ ∞ (fun p => (cos p.2, sin p.2, p.1)) (n, r) := by fun_prop
  exact h.tendsCAt.andThen (((kernel k).varies _ _ (arc r hn)).reindex hf)

public lemma tendsto_memory (hf : Tendsto f l (𝓝 f₀)) (hn : n ≠ 0) :
    TendsCAt ∞ l (fun i => memory (f i).val) (memory f₀.val) n := by
  simp only [mem]
  exact TendsCAt.integral (tendsCAt_const tendsto_const_nhds) (tendsCAt_const tendsto_const_nhds)
    (fun r _ => tendsto_wave hf hn 2 r) (by simp)

public lemma tendsto_bracket (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) (hn : n ≠ 0) :
    TendsCAt ∞ l (fun i => bracket (f i).val (g i).val) (bracket f₀.val g₀.val) n := by
  simp only [br]
  exact TendsCAt.integral (tendsCAt_const tendsto_const_nhds) (tendsCAt_const tendsto_const_nhds)
    (fun r _ => ((tendsto_wave hf hn 2 r).prodMk (tendsto_wave hg hn 0 r)).andThen
      pair_cd.contDiffAt.tendsCAt) (by simp)

public lemma tendsto_energy (hf : Tendsto f l (𝓝 f₀)) (hn : n ≠ 0) :
    TendsCAt ∞ l (fun i => energy (f i).val) (energy f₀.val) n :=
  tendsto_bracket hf hf hn

end

public lemma continuous_memory : Continuous (fun f : SNews => memory f.val) := by
  refine continuous_pi fun n => ?_
  by_cases hn : n = 0
  · simp only [hn, (schwartz _).toSmooth.memory_zero]
    exact continuous_const
  exact continuous_iff_continuousAt.mpr fun f =>
    (tendsto_memory (tendsto_id (x := 𝓝 f)) hn).tendsto.comp
      (tendsto_id.prodMk tendsto_const_nhds)

/-! ### Plots -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {f g : E → SNews} {x : E} {n : V 3}

lemma val_cd (hf : PlotOn f U) (hu : IsOpen U) (hx : x ∈ U)
    (k : ℕ) {y} (hy : y ∈ D) :
    ContDiffAt ℝ ∞ (fun z => value (f z.1).val k z.2) (x, y) :=
  ((kernel k).eval openD hf hu).contDiffAt ((hu.prod openD).mem_nhds ⟨hx, hy⟩)

public lemma PlotOn.cd (hf : PlotOn f U) (hu : IsOpen U) (hx : x ∈ U) {p : V 4}
    (hp : sp p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (f z.1).val z.2) (x, p) := by
  have h : ContDiffAt ℝ ∞ (fun z => (z.1, (1 : ℝ), z.2 0, sp z.2)) (x, p) := by
    change ContDiffAt ℝ ∞ (fun z => (z.1, (1 : ℝ), z.2 0, fun i : Fin 3 => z.2 i.succ)) (x, p)
    fun_prop
  have hd : (1, p 0, sp p) ∈ D := ⟨hp, Or.inl one_ne_zero⟩
  refine ((val_cd hf hu hx 0 hd).comp (x, p) h).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simpa [value] using (f z.1).schwartz.degree z.2

open Real in
lemma wave_cd (hf : PlotOn f U) (hu : IsOpen U) (hx : x ∈ U) (hn : n ≠ 0) (k : ℕ) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun z => wave k (f z.1.1) z.1.2 z.2) ((x, n), r) := by
  have h : ContDiffAt ℝ ∞ (fun z => (z.1.1, cos z.2, sin z.2, z.1.2)) ((x, n), r) := by fun_prop
  exact (val_cd hf hu hx k (arc r hn)).comp ((x, n), r) h

public lemma PlotOn.memory (hf : PlotOn f U) (hu : IsOpen U) (hx : x ∈ U) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => memory (f z.1).val z.2) (x, n) := by
  simp only [mem]
  exact contDiffAt_const.integral contDiffAt_const (fun r _ => wave_cd hf hu hx hn 2 r) (by simp)

public lemma PlotOn.bracket (hf : PlotOn f U) (hg : PlotOn g U) (hu : IsOpen U)
    (hx : x ∈ U) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => bracket (f z.1).val (g z.1).val z.2) (x, n) := by
  simp only [br]
  exact contDiffAt_const.integral contDiffAt_const (fun r _ => pair_cd.contDiffAt.comp _
    ((wave_cd hf hu hx hn 2 r).prodMk (wave_cd hg hu hx hn 0 r))) (by simp)

public lemma PlotOn.energy (hf : PlotOn f U) (hu : IsOpen U) (hx : x ∈ U) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => energy (f z.1).val z.2) (x, n) :=
  hf.bracket hf hu hx hn

end

/-! ### Density, with fixed memory
-/

public lemma approx (f : SNews) :
    ∃ u : ℕ → SNews, Tendsto u atTop (𝓝 f) ∧
      ∀ i, (u i).val.CompactTime ∧ memory (u i).val = memory f.val := by
  obtain ⟨g, h, t⟩ := NP.G.Flux.chop f.schwartz
  refine ⟨fun i => ⟨_, (h i).1⟩, tendsto_iff.mpr (tendsto_newsSmall.mpr
    ⟨.of_forall (fun i => (h i).1.sub f.schwartz), t⟩), fun i => ⟨(h i).2.1, ?_⟩⟩
  funext n
  have a := (h i).1.toSmooth
  have b := f.schwartz.toSmooth
  change memory (g i) n = _
  by_cases hn : n = 0
  · rw [hn, a.memory_zero, b.memory_zero]
  · rw [← a.memory_dir, ← b.memory_dir, (h i).2.2 _ (rad_dir hn)]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews
