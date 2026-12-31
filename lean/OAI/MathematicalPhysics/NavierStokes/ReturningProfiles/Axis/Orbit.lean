module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ScaleSmoothing
public import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis.Liouville
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical

/-!
# Axis exclusion on compact scale orbits

Verify the Liouville theorem hypotheses. At each observation scale
represent the velocity locally by restarting a bounded mild solution,
already launched in the units of the current scale (`F_present`).
Thus when transferring the PDE the scale factor itself is simply
one at the instant of observation.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.HeatKernel
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
open _root_.MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Real (exp)

variable {u : ℝ → R3 → R3} {t b : ℝ}

-- Local reparameterization between scale time and restart time.
def ratio (t r : ℝ) := exp (-(r - t))
def time (b t r : ℝ) := b + elapsed (r - t)

@[simp] lemma ratio_now (t) : ratio t t = 1 := by simp [ratio]
@[simp] lemma time_now (b t) : time b t t = b := by simp [time]

lemma ratio_rate : HasDerivAt (ratio t) (-1) t := by
  exact (((hasDerivAt_id' t).sub_const t).neg.exp).congr_deriv (by simp)

lemma time_rate : HasDerivAt (time b t) 1 t := by
  have e := ((((ratio_rate (t := t)).fun_pow 2).div_const 2).const_sub (1 / 2)).const_add b
  exact e.congr_deriv (by norm_num)

-- The chain rule at the current scale.
lemma zoom_rate {v : ℝ → R3 → R3} {x d : R3}
    (sm : ContDiffAt ℝ ∞ (uncurry v) (b, x))
    (hd : HasDerivAt (v · x) d b) :
    HasDerivAt (fun r => v (time b t r) (ratio t r • x)) (d - advect id (v b) x) t := by
  have hf := sm.differentiableAt (by decide)
  have e := hf.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((time_rate (t := t) (b := b)).prodMk (ratio_rate.smul_const x)) (by simp)
  rw [fderiv_uncurry_add hf, show fderiv ℝ (v · x) b 1 = d from hd.deriv,
    neg_one_smul, map_neg, ← sub_eq_add_neg] at e
  rw [advect_eq_fderiv]
  exact e

structure Local (u : ℝ → R3 → R3) (t b : ℝ) (g : Leb ⊤ R3) : Prop where
  solenoidal : Solenoidal g
  prev : b ∈ BoundedMild.positiveTimes 1 g
  eqn : u =ᶠ[𝓝 t] fun r x =>
    ratio t r • BoundedMild.velocity 1 g (time b t r) (ratio t r • x)

namespace Local

variable {g : Leb ⊤ R3} (h : Local u t b g)
include h

lemma now : u t = BoundedMild.velocity 1 g b := by simpa using h.eqn.self_of_nhds

lemma flow : BoundedMild.SmoothFlowAt 1 (BoundedMild.velocity 1 g) b :=
  BoundedMild.smoothFlowAt one_pos h.solenoidal h.prev

lemma smooth (x : R3) : ContDiffAt ℝ ∞ (uncurry u) (t, x) := by
  let φ (p : ℝ × R3) := (time b t p.1, ratio t p.1 • p.2)
  have e : φ (t, x) = (b, x) := by simp [φ]
  have hp : ContDiff ℝ ∞ φ := by unfold φ time elapsed ratio; fun_prop
  have hw : ContDiffAt ℝ ∞ (uncurry (BoundedMild.velocity 1 g)) (φ (t, x)) := e.symm ▸ h.flow.smooth _
  have hr : ContDiff ℝ ∞ (fun p : ℝ × R3 => ratio t p.1) := by unfold ratio; fun_prop
  refine (hr.contDiffAt.smul (hw.comp _ hp.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (t, x))).eventually h.eqn] with p ep
  exact congrFun ep p.2

lemma free : coordDivergence (u t) = 0 := by rw [h.now]; exact funext h.flow.free

lemma pde : ∃ p, Differentiable ℝ p ∧ ∀ x, HasDerivAt (u · x)
    (coordLaplacian (u t) x - advect (drift (u t)) (u t) x - u t x - grad p x) t := by
  refine ⟨BoundedMild.recoveredPressure 1 (BoundedMild.velocity 1 g) b, fun x =>
    ((h.flow.pressure x).differentiableAt (by decide)).comp x
      ((differentiableAt_const b).prodMk differentiableAt_id), fun x => ?_⟩
  have d := ratio_rate.smul (zoom_rate (t := t) (h.flow.smooth x) (h.flow.pde x))
  rw [h.now]
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (h.eqn.mono fun _ e => congrFun e x)
  simp only [time_now, ratio_now, one_smul, neg_one_smul]
  simp only [advect_eq_fderiv, drift, id, map_add]
  abel

lemma vorticity (x : R3) : HasDerivAt (fun s => curl (u s) x)
    (coordLaplacian (curl (u t)) x - advect (drift (u t)) (curl (u t)) x -
      (2 : ℝ) • curl (u t) x + advect (curl (u t)) (u t) x) t := by
  have sm := curl_op.uncurry (h.flow.smooth x) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by decide)
  have d := zoom_rate (t := t) sm (BoundedMild.curl_pde one_pos h.solenoidal h.prev x)
  rw [h.now]
  refine ((ratio_rate.smul (ratio_rate.fun_smul d)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [time_now, ratio_now, one_smul, neg_one_smul, two_smul ℝ]
    simp only [advect_eq_fderiv, drift, id, map_add]
    abel
  · filter_upwards [h.eqn] with r e
    rw [e, curl_op.const_smul, curl_op.comp_smul]
    rfl

end Local

/-! ## Compact scale orbits -/

open FlowTheory

variable [SpaceTheory] [FlowTheory] {K : Set E} {y : ℝ → E}
  (reg : ∀ z ∈ K, Regular 1 z)
  (mem : ∀ t, y t ∈ K)
  (step : ∀ t h, 0 ≤ h → F h (y t) = y (t + h))

include step in
omit [SpaceTheory] [FlowTheory] in
lemma step_one (t : ℝ) : F 1 (y (t - 1)) = y t := by
  simpa using step (t - 1) 1 zero_le_one

include reg mem step

omit [SpaceTheory] in
lemma rep (t : ℝ) : GoodRep (y t) := by
  rw [← step_one step t]
  exact (reg _ (mem _)).goodRep zero_lt_one

def field (y : ℝ → E) (t : ℝ) : R3 → R3 := (y t).bcf

lemma chart (t : ℝ) : ∃ b g, Local (field y) t b g := by
  let b := -elapsed (-1)
  let f := dilate (exp (-1)) (y (t - 1))
  have hb : 0 < b := past_elapsed_pos one_pos
  have hl : ↑b < life f := (reg _ (mem _)).present
  have hf : GoodRep f := (rep reg mem step _).dilate _
  obtain ⟨g, he⟩ : ∃ g : Leb ⊤ R3, f.val =ᵐ[volume] g :=
    ⟨_, hf.ae.trans f.bcf.memLp_top.coeFn_toLp.symm⟩
  refine ⟨b, g, f.solenoidal.congr he, ⟨hb, by rwa [← life_mild he]⟩, ?_⟩
  have ti : Tendsto (time b t) (𝓝 t) (𝓝 b) := by
    simpa using (time_rate (b := b) (t := t)).continuousAt.tendsto
  filter_upwards [Ici_mem_nhds (sub_one_lt t), ti.eventually (Ioi_mem_nhds hb),
    (continuous_coe_real_ereal.continuousAt.tendsto.comp ti).eventually (Iio_mem_nhds hl)]
    with r hr hr' hr''
  have hz : 0 ≤ 1 + (r - t) := by linarith only [show t - 1 ≤ r from hr]
  have eq : y r = dilate (ratio t r) (S (time b t r) f) := calc
    _ = F (1 + (r - t)) (y (t - 1)) := by
      rw [step _ _ hz, show t - 1 + (1 + (r - t)) = r by ring]
    _ = _ := F_present_add hz _
  funext x
  rw [field, eq, bcf_dilate, bcf_mild he hr' hr'']

lemma bounded (hc : IsCompact K) (j : ℕ) :
    ∃ B, ∀ t x, ‖iteratedFDeriv ℝ j (field y t) x‖ ≤ B := by
  have ct : ContinuousOn (fun z => spatialJet j (F 1 z)) K :=
    fun z hz => (((reg z hz).continuousAt_spatialJet one_pos j).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn (f := fun z => spatialJet j (F 1 z)) ct
  refine ⟨B, fun t x => ?_⟩
  suffices jetEval x (spatialJet j (F 1 (y (t - 1)))) = iteratedFDeriv ℝ j (field y t) x by
    rw [← this]
    exact (norm_jetEval_le ..).trans (hb _ (mem _))
  rw [field, ← step_one step t, F_present zero_le_one]
  exact spatialJet_apply (past_elapsed_pos one_pos) (reg _ (mem _)).present _ _

lemma solution (hc : IsCompact K) : ∃ C, Solution (field y) C := by
  choose b g h using chart reg mem step
  have sm : ContDiff ℝ ∞ (uncurry (field y)) :=
    contDiff_iff_contDiffAt.mpr fun _ => (h _).smooth _
  choose B bd using bounded reg mem step hc
  obtain ⟨C, jet⟩ : ∃ C, ∀ t x, JetBoundAt 2 1 1 (field y t) x C := by
    refine ⟨_, fun t x => jetAt_of_terms
      ((sm.of_le (by decide)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
      (fun i => jetWeight 1 1 i * B i)
      (fun i _ => mul_le_mul_of_nonneg_left (bd i t x) (jetWeight_nonneg ..))⟩
  refine ⟨max (max 1 C) (3 * pdCost 1 1 1 * C), by positivity, ?_, ?_, ?_,
    sm, fun t => (h t).free, fun t => (h t).pde, fun t => (h t).vorticity⟩
  · exact fun t x => le_max_of_le_left (le_max_of_le_right (jet t x).norm_le)
  · intro t x
    apply le_max_of_le_left; apply le_max_of_le_right
    simpa using (jet t x).fderiv_le one_pos (by decide)
  · intro t x
    apply le_max_of_le_right
    simpa using ((jet t x).curl one_pos).fderiv_le one_pos le_rfl

/-- An entire scale orbit in a compact set of states regular through
one scale time unit can't be both axisymmetric and nonzero. -/
public theorem zero [HarmTheory] (hc : IsCompact K) {a : R3} (ha : ‖a‖ = 1)
    (inv : ∀ t θ, rotate (ISynth.turnIso ha θ) (y t) = y t) (t : ℝ) :
    y t = 0 := by
  obtain ⟨_, h⟩ := solution reg mem step hc
  have sym : Symmetric (field y) a := by
    refine ⟨ha, fun t θ x => ?_⟩
    let Q := ISynth.turnIso ha θ
    have e := bcf_rotate Q (y t) (Q x)
    rw [inv, show Q⁻¹ (Q x) = x from Q.left_inv x] at e
    exact e
  have decay : Tendsto (field y t) (cocompact _) (𝓝 0) := by
    rw [field, ← step_one step t]
    exact (reg _ (mem _)).decay one_pos
  refine E.ext ((rep reg mem step t).ae.trans ?_)
  change field y t =ᵐ[volume] _
  rw [show field y t = 0 from funext (h.liouville sym t decay)]
  exact (Lp.coeFn_zero ..).symm

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Axis
