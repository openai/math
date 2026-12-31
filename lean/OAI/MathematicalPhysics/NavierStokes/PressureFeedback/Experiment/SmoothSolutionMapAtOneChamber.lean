module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CriterionAtFixedViscosity
public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import Mathlib.Analysis.Calculus.ImplicitContDiff
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.IncompressibleFlow.Vorticity.Statements

/-!
# The smooth solution map at one chamber

A `Device` is a solution map to (a space presenting) vorticity histories,
letting parameters range over perturbations of the whole reference and
also noise and launch coordinates. This is our setting for qualitative
openness and exact control.

We construct it here from chamber theory (`IncompressibleFlow.Vorticity.Chamber.Families`).
Then we put PDE theory aside. We need only ask:

* how a first variation from noise or a launch coordinate fares under
  the scorecard of the criterion,
* what happens under linear combinations and small errors,
* whether test readings are transverse to the launch coordinates.

First, tools of local analysis we'll use for the last two tasks.

## Local estimates and inversion

The exact-control theorem and Known Disturbance corollary use
local inversion of test results with respect to launch coordinates
(keeping disturbance fixed). Here:

* Vertical derivative and strict differentiability estimates at
  nearby base points (also for transmission).
* Quantitative implicit function lemma.
* To deduce `ExactControl` it suffices to show launch property,
  smoothness and a derivative estimate.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff

namespace PressureFeedback.Experiment
open scoped FastNormed FastVector FastRealJet FastVorticity

@[expose] public section

variable {P E X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : P × E → X} {x : P × E}

/-- Vertical derivative (in the second variable). -/
def vertical (f : P × E → X) (x : P × E) : E →L[ℝ] X :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inr ..)

namespace vertical

lemma continuous (hf : ContDiffAt ℝ ∞ f x) : ContinuousAt (vertical f) x :=
  (hf.continuousAt_fderiv (by simp)).clm_comp continuousAt_const

lemma has (hf : ContDiffAt ℝ ∞ f x) :
    HasFDerivAt (fun z => f (x.1, z)) (vertical f x) x.2 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp x.2
    (hasFDerivAt_prodMk_right x.1 x.2)

private lemma estimate (hf : ContDiffAt ℝ ∞ f 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 0, ‖f x - f (x.1, 0) - vertical f 0 x.2‖ ≤ ε * ‖x.2‖ := by
  have ht : Tendsto (fun x : P × E => (x, (x.1, (0 : E)))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds ((continuous_fst.tendsto 0).prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually ((hf.hasStrictFDerivAt (by simp)).isLittleO.bound he)]
    with ⟨p, z⟩ hz
  have h : ‖((p, z) : P × E) - (p, 0)‖ = ‖z‖ := by simp [Prod.norm_def]
  change ‖f (p, z) - f (p, 0) - _‖ ≤ _ at hz
  rw [h, Prod.mk_sub_mk, sub_self, sub_zero] at hz
  exact hz

variable {q : P × E → E}

private lemma bound (hf : ContDiffAt ℝ ∞ q 0) (h : ‖vertical q 0 - 1‖ < 1 / 2) :
    ∀ᶠ x in 𝓝 0, ‖x.2‖ ≤ 2 * ‖q x - q (x.1, 0)‖ := by
  filter_upwards [estimate hf (sub_pos.mpr h)] with x hx
  -- Replace the derivative by the identity in the first-order estimate.
  have err : ‖q x - q (x.1, 0) - x.2‖ ≤ 1 / 2 * ‖x.2‖ := by
    have b := (vertical q 0 - 1).le_opNorm x.2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (vertical q 0 x.2) _).trans ?_
    exact (add_le_add hx b).trans_eq (by ring)
  have le := norm_le_norm_add_norm_sub (q x - q (x.1, 0)) x.2
  linarith only [le, err]

variable [CompleteSpace E]

private lemma invertible (h : ‖vertical q x - 1‖ < 1 / 2) :
    (vertical q x).IsInvertible := by
  rw [norm_sub_rev] at h
  have hu := isUnit_one_sub_of_norm_lt_one (h.trans (by norm_num))
  rw [sub_sub_cancel] at hu
  exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, rfl⟩

variable [CompleteSpace P]

-- If y gives the locally unique solution then y is smooth.
private lemma smooth {y : P → E} {p : P} (hq : ContDiffAt ℝ ∞ q (p, y p))
    (h : ‖vertical q (p, y p) - 1‖ < 1 / 2)
    (hu : ∀ᶠ x in 𝓝 (p, y p), q x = q (p, y p) ↔ y x.1 = x.2) :
    ContDiffAt ℝ ∞ y p := by
  have hi := invertible h
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine (hq.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  have ht := (hq.contDiffAt_implicitFunction hn hi).continuousAt.tendsto
  erw [hq.implicitFunction_apply_self] at ht
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually hu,
    hq.eventually_apply_implicitFunction hn hi] with p iff eq
  exact iff.mp eq

/-- Solve locally and uniquely for the second coordinate. Also
restrict to any neighborhood of valid parameters. -/
private lemma solve (hq : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (h : ‖fderiv ℝ (fun z => q (0, z)) 0 - 1‖ < 1 / 2)
    {valid : P × E → Prop} (hv : ∀ᶠ x in 𝓝 0, valid x) :
    ∃ r > 0, ∃ y : P → E, y 0 = 0 ∧ ∀ᶠ p in 𝓝 0,
      ContDiffAt ℝ ∞ y p ∧
      ‖y p‖ < r ∧ ‖y p‖ ≤ 2 * ‖q 0 - q (p, 0)‖ ∧
      ∀ z, ‖z‖ < r → valid (p, z) ∧ (z = y p ↔ q (p, z) = q 0) := by
  have hs := hq.self_of_nhds
  have der : fderiv ℝ (fun z => q (0, z)) 0 = vertical q 0 := (has hs).fderiv
  rw [der] at h
  have hi := invertible h
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let y := hs.implicitFunction hn hi
  have hy : y 0 = 0 := hs.implicitFunction_apply_self hn hi
  have ht := (hs.contDiffAt_implicitFunction hn hi).continuousAt.tendsto
  erw [hs.implicitFunction_apply_self] at ht
  have tend : Tendsto (fun p => (p, y p)) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds ht
  -- Local graph property and persistent hypotheses.
  have iff : ∀ᶠ x in 𝓝 0, q x = q 0 ↔ y x.1 = x.2 :=
    hs.eventually_apply_eq_iff_implicitFunction hn hi
  have close := ((continuous hs).sub continuousAt_const).norm.eventually (gt_mem_nhds h)
  obtain ⟨r, hr, useBall⟩ := Metric.mem_nhds_iff.mp (hv.and iff)
  refine ⟨r, hr, y, hy, ?_⟩
  filter_upwards [tend.eventually hq, tend.eventually close, tend.eventually (bound hs h),
    tend.eventually iff.eventually_nhds, tend (Metric.ball_mem_nhds _ hr)]
    with p smooth_q close_p bound_p iff_p ball
  have eq : q (p, y p) = q 0 := iff_p.self_of_nhds.mpr rfl
  -- Need smoothness not just at the origin. So reapply IFT at this solution.
  obtain ⟨hp, hyp⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp ball)
  refine ⟨smooth smooth_q close_p (by rw [eq]; exact iff_p),
    hyp, by rw [← eq]; exact bound_p, fun z hz => ?_⟩
  obtain ⟨v, k⟩ := useBall (a := (p, z)) (mem_ball_zero_iff.mpr (max_lt hp hz))
  exact ⟨v, eq_comm.trans k.symm⟩

/-- Solve locally for a target change. -/
lemma hit (hq : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ q x)
    (h : ‖fderiv ℝ (fun z => q (0, z)) 0 - 1‖ < 1 / 2)
    {valid : P × E → Prop} (hv : ∀ᶠ x in 𝓝 0, valid x) :
    ∃ r > 0, ∃ y : P × E → E, y 0 = 0 ∧ ∀ᶠ x in 𝓝 0,
      ContDiffAt ℝ ∞ y x ∧
      ‖y x‖ < r ∧ ‖y x‖ ≤ 2 * (‖x.2‖ + ‖q (x.1, 0) - q 0‖) ∧
      ∀ z, ‖z‖ < r → valid (x.1, z) ∧ (z = y x ↔ q (x.1, z) = q 0 + x.2) := by
  let f (t : (P × E) × E) := q (t.1.1, t.2) - t.1.2
  have ht : Tendsto (fun t : (P × E) × E => (t.1.1, t.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  have hf : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t :=
    (ht.eventually hq).mono fun t hs =>
      (hs.comp t (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨r, hr, y, hy, near⟩ := solve hf (by simpa [f] using h) (ht.eventually hv)
  refine ⟨r, hr, y, hy, ?_⟩
  have zero : f 0 = q 0 := sub_zero _
  filter_upwards [near] with x ⟨hs, small, b, iff⟩
  rw [zero] at b iff
  refine ⟨hs, small, b.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two), fun z hz => ?_⟩
  · change ‖q 0 - (q _ - _)‖ ≤ _
    have eq : q 0 - (q (x.1, 0) - x.2) = x.2 - (q (x.1, 0) - q 0) := by abel
    rw [eq]
    exact norm_sub_le ..
  · exact ⟨(iff z hz).1, (iff z hz).2.trans sub_eq_iff_eq_add⟩

end vertical

/-! ### Exact control -/

variable {d m : ℕ} {B : Bench d} {f : Values m →ₗ[ℝ] VF}
  {μ : Fin m → Test d}

lemma ExactControl.of_transverse
    (hf : ∀ z, B.Seed (f z))
    (hs : ∀ c, ∀ᶠ p in 𝓝 0,
      ContDiffAt ℝ ∞ (B.probe μ f c) p ∧ B.Success (B.omega + f p.2) p.1)
    (h : ∀ c, ‖fderiv ℝ (fun z => B.probe μ f c (0, z)) 0 - 1‖ < 1 / 2) :
    ExactControl B μ f := by
  have inv c := vertical.hit ((hs c).mono fun _ h => h.1) (h c)
    ((hs c).mono fun _ h => h.2)
  refine ⟨?_, hf, ?_, hs, h⟩
  · -- Injectivity: any vector in the kernel would violate local
    -- uniqueness even with no change in target.
    obtain ⟨r, hr, y, hy, near⟩ := inv false
    refine (injective_iff_map_eq_zero f).mpr fun z hz => ?_
    have ht : Tendsto (fun t : ℝ => t • z) (𝓝[≠] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := z))
    obtain ⟨t, tn, ts⟩ := (eventually_mem_nhdsWithin.and
      (eventually_mem_set.mpr (ht (Metric.ball_mem_nhds _ hr)))).exists
    have iff := (near.self_of_nhds.2.2.2 _ (mem_ball_zero_iff.mp ts)).2
    have eq : t • z = y 0 := iff.mpr (by funext; simp [Bench.probe, hz])
    rw [hy] at eq
    exact (smul_eq_zero.mp eq).resolve_left tn
  · intro c
    obtain ⟨r, _, y, hy, near⟩ := inv c
    have ht : Tendsto (fun a : Values m => ((0 : Noise d), a)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine ⟨fun a => y (0, a), hy, ?_⟩
    filter_upwards [ht.eventually near] with a ⟨sm, small, _, localEq⟩
    obtain ⟨ok, iff⟩ := localEq _ small
    refine ⟨sm.comp a (contDiffAt_const.prodMk contDiffAt_id), ok, fun i => ?_⟩
    simpa only [Pi.add_apply, Bench.probe, Prod.snd_zero, Prod.fst_zero, map_zero, add_zero]
      using! congrFun (iff.mp rfl) i

end

/-! ## Qualitative model -/

namespace Bench

variable {d : ℕ} {B : Bench d}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {N : ℝ}

/-- Qualitative model.

* `P`: offset space for perturbing the reference.
* `X`: history space with linear observations.
* `G`: launch coordinates to be used in the experiments.
* `rep`: the offset parameter represents the indicated perturbation,
  so the solution read out at those parameters is genuine.
-/
public structure Device (B : Bench d) (f : G →ₗ[ℝ] VF)
    (P X : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  lens : Lens B X
  rep : P → VF → (ℝ → VF) → Prop
  zero : rep 0 B.omega B.H
  localize {δ v W} : 0 ≤ δ → B.Local δ v W → ∃ p, ‖p‖ ≤ δ ∧ rep p v W
  sol : P × Noise d × G → X
  region : Set (P × Noise d × G)
  origin : 0 ∈ region
  neighborhood : ∀ x ∈ region, region ∈ 𝓝 x
  smooth : ∀ x ∈ region, ContDiffAt ℝ ∞ sol x
  correct {p g z v W} : (p, g, z) ∈ region → rep p v W →
    (B.around v W).Success (v + f z) g ∧
    EqOn (lens.raw (sol (p, g, z))) ((B.around v W).run (v + f z) g) B.times

open Chamber Knobs

/-! ### Seeds and success -/

lemma Seed.per {f} (hf : B.Seed f) : SpatiallyPeriodic 2 B.L f :=
  hf.1.of_le (by decide)

lemma Seed.plus {f v} (hf : B.Seed f) (hv : SpatiallyPeriodic 2 B.L v) (dv : coordDivergence v = 0) :
    coordDivergence (v + f) = 0 := by
  funext x
  rw [coordDivergence_op.add_pi (hv.smooth.differentiable (by norm_num) x)
    (hf.per.smooth.differentiable (by norm_num) x), dv, hf.2.1]
  exact add_zero _

-- Explicit noncomputable: avoid an explicit-boxing compiler issue.
noncomputable def seeds (B : Bench d) : Submodule ℝ VF where
  carrier := {v | B.Seed v}
  zero_mem' := ⟨SpatiallyPeriodic.zero, coordDivergence_op.zero, perAvg_zero B.L⟩
  add_mem' {f g} (hf : B.Seed f) (hg : B.Seed g) := by
    refine ⟨hf.1.add hg.1, hg.plus hf.per hf.2.1, (perAvg_add
      (continuous_integrableOn_perBox (hf := hf.1.continuous) B.L)
        (continuous_integrableOn_perBox (hf := hg.1.continuous) B.L)).trans ?_⟩
    rw [hf.2.2, hg.2.2, add_zero]
  smul_mem' c f hf := by
    refine ⟨hf.1.smul c, ?_, (perAvg_smul B.L c f).trans ?_⟩
    · rw [coordDivergence_op.const_smul_pi, hf.2.1, smul_zero]
    · rw [hf.2.2, smul_zero]

/-- Form a launch map from the given finitely many launches. -/
public lemma Passes.chart {count : ℕ} {κ : ℝ → ℝ} {ε M H : ℝ}
    {β : G →ₗ[ℝ] ℝ → VJet d}
    (b : Module.Basis (Fin count) ℝ G)
    (p : B.Passes κ (fun i => β (b i)) ε M H) :
    ∃ f : G →ₗ[ℝ] VF, (∀ z, B.Seed (f z)) ∧
      ∀ i, B.Tracks κ (B.response (f (b i)) 0) (-β (b i)) ε M H True := by
  choose v hv sc using p.signal
  refine ⟨b.constr ℝ v, fun z => ?_, fun i => ?_⟩
  · rw [← b.sum_repr z, map_sum]
    refine B.seeds.sum_mem (fun i _ => ?_)
    rw [map_smul, b.constr_basis]
    exact B.seeds.smul_mem _ (hv i)
  · rw [b.constr_basis]
    exact (sc i).toTracks

/-- Once there's a regular solution, we get preservation, uniqueness
and upgrade. -/
lemma success [KernelTheory] [ViscousTheory] (h : B.Size N) {f g}
    (hf : coordDivergence f = 0) (hg : MeasPer 2 B.L (B.incoming g) B.times)
    (m : MildRegular 2 B.L (fun _ => B.ν) (B.incoming g) 0 B.t₀ f B.E)
    (four : SpatiallyPeriodic 4 B.L B.omega → MeasPer 4 B.L B.H B.times →
      SpatiallyPeriodic 4 B.L f ∧ MeasPer 4 B.L (B.incoming g) B.times) :
    B.Success f g := by
  have visc := visc_real (I := B.times) h.visc
  have mw := m.cx.measPer (k := 2) h.L isCompact_Icc
  obtain ⟨dv, avg⟩ := preserve_mild h.L h.span visc
    (v := induced B.L (B.incoming g) (B.run f g)) (F := 0)
    (hg.induced mw h.L measurableSet_Icc) MeasPer.zero m.cx m.eqn
    (by rw [chamber_initial]; exact hf)
    (fun _ _ => coordDivergence_op.zero)
  refine ⟨⟨chamber_initial, m.cx, dv, m.eqn⟩, hg, ?_, ?_, ?_⟩
  · intro t ht
    refine (avg (fun _ _ => perAvg_zero _) t ht).trans ?_
    rw [chamber_initial]
  · intro t ht H' w' he s
    have sub : Icc B.t₀ t ⊆ B.times := Icc_subset_Icc_right ht.2
    refine (eq_chamber_mild h.L ht.1 (visc.mono sub) (hg.mono sub) (F := 0)
      MeasPer.zero s.cx ?_ s.initial).symm
    refine s.mild.congr_ae ordConnected_Icc .rfl ?_ .rfl (eqOn_refl ..)
    filter_upwards [he] with t ht
    funext x
    rw [induced, induced, ht]
  · intro v k
    obtain ⟨fixed, new⟩ := four v k
    obtain ⟨C, hc⟩ := mw.bdd
    refine ⟨new, (mild_regular_of_bound (by decide : 2 ≤ 4) h.L h.span visc new
      (F := 0) MeasPer.zero fixed C ?_).cx⟩
    intro t ht _ x
    have ht := Ico_subset_Icc_self ht
    exact ((mw.slice t ht).norm_le h.L x).trans (hc t ht)

/-!
### The linear maps into data space

We need two simple helpers to interact with `Knobs` (which vary all
chamber data, including viscosity). One to vary just noise and launch
coordinates, one to represent changes of reference. Both will put
effects of noise or changes to the incident into actual histories (in
the sup norm, not modulo null sets).
-/

abbrev InitialSpace (B : Bench d) := InitField ℝ 2 B.L

lemma field_ext {a b : InitialSpace B} (h : ⇑a.val = ⇑b.val) : a = b :=
  Subtype.ext (DFunLike.coe_injective h)

lemma field_norm (a : InitialSpace B) : ‖a‖ = bcNorm 2 a.val :=
  BUC.norm_eq _

-- To handle time-varying input: multiply a history by varying coordinates.
lemma gate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : MeasHist V) (a : G →L[ℝ] ℝ) :
    ∃ L : MeasHist G →L[ℝ] MeasHist V, ∀ g t, L g t = a (g t) • w t :=
  ⟨(MeasHist.bil ((ContinuousLinearMap.lsmul ℝ ℝ).comp a)).flip w, fun _ _ => rfl⟩

lemma noise_map {k : ℕ} (h : B.Setup N) (hk : k ≤ 4) :
    ∃ L : Noise d →L[ℝ] MeasHist (InitField ℝ k B.L),
      ∀ g t, t ∈ B.times → ⇑(L g t).val = B.extend t (g t) := by
  -- Lift extension of basis vectors to global histories.
  let b := Module.finBasis ℝ (Input d)
  choose w eq _ using fun i =>
    exists_ambient ((h.ext (b i)).of_le h.L hk) h.L measurableSet_Icc
  choose L diag using fun i => gate (w i) (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, L i, fun g t ht => ?_⟩
  let raw : MeasHist (InitField ℝ k B.L) →ₗ[ℝ] VF := ⟨⟨fun v => ⇑(v t).val, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩
  change raw _ = _
  rw [← b.sum_repr (g t), sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⇑(L i g t).val = _
  rw [diag, map_smul]
  exact congrArg (b.repr (g t) i • ·) (eq i ht)

lemma noise_meas (h : B.Setup N) (g : Noise d) :
    MeasPer 4 B.L (fun t => B.extend t (g t)) B.times := by
  obtain ⟨L, eq⟩ := noise_map h le_rfl
  exact (meas_ambient (L g)).congr measurableSet_Icc fun t ht => (eq g t ht).symm

abbrev Data (B : Bench d) := Knobs ℝ 2 B.L

variable {f : G →ₗ[ℝ] VF}

lemma input_map [FiniteDimensional ℝ G]
    (h : B.Setup N) (hf : ∀ z, B.Seed (f z)) :
    ∃ A : Noise d × G →L[ℝ] Data B,
      ∀ g z, Represents B.t₀ B.E (A (g, z)) 0 0 (fun t => B.extend t (g t)) (f z) := by
  obtain ⟨L, hL⟩ := noise_map h (by decide : 2 ≤ 4)
  let seed : G →ₗ[ℝ] InitialSpace B := {
    toFun z := ⟨(hf z).per.buc h.L, (hf z).per.per⟩
    map_add' z y := field_ext (f.map_add z y)
    map_smul' a z := field_ext (f.map_smul a z) }
  refine ⟨(seed.toContinuousLinearMap.comp (ContinuousLinearMap.snd ..)).prod
    (ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0
      (L.comp (ContinuousLinearMap.fst ..))), fun g z => ⟨rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ ht => hL _ _ ht⟩⟩

/-! ### Offsets -/

def Stores (q : Data B) (v : VF) (W : ℝ → VF) : Prop :=
  Represents B.t₀ B.E q (fun _ => B.ν) 1 W v ∧ SpatiallyPeriodic 2 B.L v ∧ coordDivergence v = 0

lemma start (h : B.Setup N) : ∃ q : Data B, Stores q B.omega B.H := by
  obtain ⟨q, r⟩ := exists_knobs h.L (.const B.ν) (.const (1 : ℝ))
    (h.field.of_le h.L (by decide : 2 ≤ 4)) h.seed.per
  exact ⟨q, r, h.seed.per, h.seed.2.1⟩

variable {q : Data B}

lemma offset (h : B.Setup N) (s : Stores q B.omega B.H)
    {δ v W} (nn : 0 ≤ δ) (k : B.Local δ v W) :
    ∃ p, ‖p‖ ≤ δ ∧ Stores (q + p) v W := by
  obtain ⟨w, on, off⟩ := exists_ambient
    (k.valid_field.sub (h.field.of_le h.L (by decide)) h.L) h.L measurableSet_Icc
  have val {t} (ht : t ∈ B.times) : ⇑(w t).val = W t - B.H t := on ht
  have wb : ‖w‖ ≤ δ := by
    refine MeasHist.norm_le fun t => ?_
    by_cases ht : t ∈ B.times
    · rw [field_norm, val ht]
      exact k.field t ht
    · rw [off t ht, norm_zero]
      exact nn
  have hi := k.valid.sub h.seed.per
  let i : InitialSpace B := ⟨hi.buc h.L, hi.per⟩
  let p : Data B := (i, 0, 0, w)
  have r : Represents B.t₀ B.E p 0 0 (W - B.H) (v - B.omega) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, on⟩
  refine ⟨p, max_le k.initial (max_le (norm_zero.trans_le nn)
    (max_le (norm_zero.trans_le nn) wb)), ?_, k.valid, k.sol⟩
  simpa only [add_zero, add_sub_cancel] using s.1.add r

/-! ### Correctness and smoothness -/

lemma active (h : B.Size N) (hr : B.Reference) (s : Stores q B.omega B.H) :
    Works B.t₀ B.E q := by
  rw [s.1.works_iff, mildSpeedRegular_one]
  exact ⟨hr, B.ν, h.visc, fun _ _ => le_rfl⟩

lemma Size.around (h : B.Size N) (v W) :
    (B.around v W).Size N := { h with }

section
variable [KernelTheory] [ViscousTheory] [HarmFrame]

lemma correct (h : B.Setup N) (w : Works B.t₀ B.E q)
    {v W u} {g : Noise d}
    (s : Represents B.t₀ B.E q (fun _ => B.ν) 1 ((B.around v W).incoming g) u)
    (du : coordDivergence u = 0) (four : SpatiallyPeriodic 4 B.L v → SpatiallyPeriodic 4 B.L u) :
    (B.around v W).Success u g ∧
    EqOn ((lens h.toSize).raw (motion B.t₀ B.E q)) ((B.around v W).run u g) B.times := by
  refine ⟨success (h.around v W) du
    ((meas_ambient _).congr measurableSet_Icc s.field.symm)
    (mildSpeedRegular_one.mp (s.works_iff.mp w).1)
    (fun hv hW => ⟨four hv, hW.add (noise_meas h g) h.L⟩),
    fun t ht => (project_eq h.toSize _ ht).trans ?_⟩
  have e := s.raw w h.L ⟨t, ht⟩
  rw [chamberSpeed_one] at e
  exact e

/-- The qualitative model is available whenever we have a reference
solution and valid launch map. We can now forget the details of the
data and history spaces. -/
public lemma device [Families] [FiniteDimensional ℝ G]
    (h : B.Setup N) (hr : B.Reference) (hf : ∀ z, B.Seed (f z)) :
    ∃ (P X : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      Nonempty (Device B f P X) := by
  obtain ⟨q, st⟩ := start h
  obtain ⟨A, hA⟩ := input_map h hf
  let k (x : Data B × Noise d × G) := q + x.1 + A x.2
  have hk : ContDiff ℝ ∞ k :=
    (contDiff_const.add contDiff_fst).add (A.contDiff.comp contDiff_snd)
  have fam := @Families.smooth _ 2 B.L B.t₀ B.E (by decide) h.L h.span
  refine ⟨_, _, _, _, _, _, ⟨{
    lens := lens h.toSize
    rep := fun p => Stores (q + p)
    zero := by simpa using st
    localize := offset h st
    sol := motion B.t₀ B.E ∘ k
    region := {x | Works B.t₀ B.E (k x)}
    origin := show Works _ _ (q + 0 + A 0) by simpa using active h.toSize hr st
    neighborhood x hx := hk.continuous.continuousAt.eventually (fam hx).2
    smooth x hx := (fam hx).1.comp x hk.contDiffAt
    correct {p g z v W} w s := correct h w ?_ ((hf z).plus s.2.1 s.2.2)
      (fun hv => hv.add ((hf z).1.of_le (by decide)))
  }⟩⟩
  simpa only [add_zero] using! s.1.add (hA g z)

end

/-! ## Linearization -/

@[expose] public section

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def Lens.eval (L : Lens B X) {t} (ht : t ∈ B.times) (y : R3) : X →L[ℝ] R3 :=
  ((LinearMap.proj y).comp ((LinearMap.proj t).comp L.raw)).mkContinuous 1
    fun x => by rw [one_mul]; exact L.bound x t ht y

namespace Device

variable (D : Device B f P X)

/-- First variation of vorticity, at the original reference, varying
noise and launch coordinates. -/
def dot := vertical D.sol 0

lemma nhds : D.region ∈ 𝓝 0 := D.neighborhood 0 D.origin

lemma dot_response (g : Noise d) (z) :
    EqOn (D.lens.raw (D.dot (g, z))) (B.response (f z) g) B.times := by
  intro t ht
  funext y
  -- Variation along the quadratic path used by persistence.
  let path (r : ℝ) := (r • g, r • z + (r ^ 2 / 2) • z)
  have zero : path 0 = 0 := by simp [path]
  have dp : HasDerivAt path (g, z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const g).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const z).add
        ((((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 2).smul_const z))
  have ds : HasFDerivAt (fun u => D.sol (0, u)) D.dot (path 0) := by
    rw [zero]
    exact vertical.has (D.smooth 0 D.origin)
  have tend : Tendsto (fun r => ((0 : P), path r)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (zero ▸ dp.continuousAt)
  symm
  refine HasDerivAt.deriv (((D.lens.eval ht y).hasFDerivAt.comp_hasDerivAt _
    (ds.comp_hasDerivAt _ dp)).congr_of_eventuallyEq ?_)
  filter_upwards [tend D.nhds] with r hr
  have eq := (D.correct (g := r • g) (z := _) hr D.zero).2 ht
  change _ = (B.around _ _).run (_ + f (r • z + _)) _ _ at eq
  rw [map_add, map_smul, map_smul, ← add_assoc] at eq
  exact congrFun eq.symm y

/-- Increment measured around a perturbed reference. -/
def change (p : P) (u : Noise d × G) := D.sol (p, u) - D.sol (p, 0)

/-- The same derivative predicts all increments with small error,
around all sufficiently small offsets. -/
lemma first_order {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ p in 𝓝 0, (p, 0) ∈ D.region ∧
      ∀ u, ‖u‖ ≤ 1 → ∀ α : ℝ, |α| ≤ r →
        (p, α • u) ∈ D.region ∧
        ‖D.change p (α • u) - α • D.dot u‖ ≤ |α| * ε := by
  obtain ⟨r, hr, ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr D.nhds).and (vertical.estimate (D.smooth 0 D.origin) he))
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hr] with p hp
  have small {v : Noise d × G} (hv : ‖v‖ ≤ r) : (p, v) ∈ Metric.closedBall 0 r :=
    mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp hp) hv)
  refine ⟨(ok (small (by simpa using hr.le))).1, fun u hu α ha => ?_⟩
  have b : ‖α • u‖ ≤ |α| := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  obtain ⟨good, est⟩ := ok (small (b.trans ha))
  refine ⟨good, ?_⟩
  rw [← map_smul, mul_comm _ ε]
  exact est.trans (mul_le_mul_of_nonneg_left b he.le)

end Device

end

end Bench
end PressureFeedback.Experiment

end

end OAI.MathematicalPhysics.NavierStokes
