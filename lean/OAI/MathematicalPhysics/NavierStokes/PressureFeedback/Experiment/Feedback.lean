module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.SmoothSolutionMapAtOneChamber
import OAI.Analysis.BoundedVariation.OperatorPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Correcting for a known disturbance

Take the exact-control probe plus the direct transfer.
This only adds a continuous linear functional of noise;
transversality is unchanged. Use local inversion with
parameters as before.

The increments now give increments of total readings.
For admissible disturbances, the size estimate follows
by applying the BV bound to transmission with signal zero.

Order: BV estimate; splitting total velocity; lifting from L∞;
solution of the feedback equation.
-/

open OAI.Analysis.BoundedVariation OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff

namespace PressureFeedback.Experiment
open scoped FastNormed FastVector FastRealJet FastVorticity

/-!
## Applying BV tests

Basic integration-by-parts bound: the BV norm times
the primitive norm dominates the integral.

See `BoundedVariation.OperatorPairing` for the direct argument by freezing on subintervals.
-/

namespace BV

local notation "J" => Icc (0 : ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {η : ℝ → E →L[ℝ] ℝ} {f : ℝ → E}

/-- Sufficient cost of the test. -/
def cost (η : ℝ → E →L[ℝ] ℝ) :=
  ‖η 1‖ + (eVariationOn η J).toReal

lemma test (hη : BoundedVariationOn η J) :
    VarTest 0 1 (variationOnFromTo η J 0) η := by
  intro a ha b hb e
  rw [variationOnFromTo.sub_right hη.locallyBoundedVariationOn
      (left_mem_Icc.mpr zero_le_one) hb ha, variationOnFromTo.eq_of_le _ _ e]
  exact (hη.mono inter_subset_left).dist_le ⟨ha, le_rfl, e⟩ ⟨hb, e, le_rfl⟩

lemma integrable (hη : BoundedVariationOn η J) (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t => η t (f t)) volume 0 1 := by
  exact (test hη).integrable zero_le_one hf

lemma estimate [CompleteSpace E] (hη : BoundedVariationOn η J)
    (hf : IntervalIntegrable f volume 0 1)
    {P : ℝ} (hP : ∀ x ∈ J, ‖∫ t in (0 : ℝ)..x, f t‖ ≤ P) :
    ‖∫ t in (0 : ℝ)..1, η t (f t)‖ ≤ cost η * P := by
  have h := (test hη).bound zero_le_one hf hP
  rwa [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ zero_le_one,
    inter_self] at h

end BV

/-!
## Readings of total velocity

Split the total-velocity readings in three:
* the baseline incident (same before and after disturbance),
* the transferred regular coefficients of the disturbance,
* the readings of the self-induced velocity.

Indeed, the extension is regular on the aperture.
Each term is integrable.
-/

namespace Bench

variable {d : ℕ} {M : ℝ} {B : Bench d}

local notation "J" => Icc (0 : ℝ) 1

def transferOp (B : Bench d) (t : ℝ) : Input d →L[ℝ] VJet d :=
  (B.n⁻¹ • VJet.scale B.n⁻¹).comp
    ((VJet.translate (B.R⁻¹ • B.o t)).comp (ContinuousLinearMap.fst ..))

lemma direct_smul (B : Bench d) (a : ℝ) (g) :
    B.direct (a • g) = a • B.direct g :=
  funext fun _ => map_smul (B.transferOp _) a _

/-- Contribution from the fixed incident field. -/
def incident (B : Bench d) (c : Bool) (s : ℝ) :=
  B.innerRead c (B.down s) (B.incoming 0 (B.down s))

structure ApertureData (B : Bench d) (M : ℝ) : Prop extends B.Size M where
  meas : MeasPer 2 B.L (B.incoming 0) B.times
  ball : ∀ t ∈ B.obs, ∀ g, ∀ x ∈ Metric.closedBall (B.o t) B.aperture,
    B.extend t g x = B.regular g.1 x

private lemma down_int (h : B.Size M) {f : ℝ → VJet d} (hf : HistOn f B.obs) :
    IntervalIntegrable (f ∘ B.down) volume 0 1 := by
  refine Age.Clock.integrable_dn ((hf.intervalIntegrable h.E).mono_set ?_) h.clock.pos.ne'
  rw [uIcc_of_le h.E]
  exact uIcc_subset_Icc (h.maps (h.unit ⟨le_rfl, zero_le_one⟩))
    (h.maps (h.unit ⟨zero_le_one, le_rfl⟩))

namespace Size

variable [HarmTheory]

private lemma hist_transferOp (h : B.Size M) :
    HistOn B.transferOp B.obs := by
  apply HistOn.of_continuousOn _ isCompact_Icc
  unfold transferOp
  apply continuousOn_const.clm_comp
  apply ContinuousOn.clm_comp _ continuousOn_const
  exact (VJet.contDiff_translate d).continuous.comp_continuousOn (h.o_cont.const_smul B.R⁻¹)

lemma direct_int (h : B.Size M) (g : Noise d) :
    IntervalIntegrable (B.direct g) volume 0 1 :=
  down_int h (h.hist_transferOp.bilin g.histOn (.id ..))

lemma direct_bound (h : B.Size M) :
    ∃ C, ∀ (g : Noise d), ∀ s ∈ J, ‖B.direct g s‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC⟩ := h.hist_transferOp.bdd
  refine ⟨C, fun g s hs => ?_⟩
  exact ((B.transferOp (B.down s)).le_opNorm _).trans
    (mul_le_mul_of_nonneg (hC _ (h.maps (h.unit hs))) (g.bound _) (norm_nonneg _) (norm_nonneg _))

end Size

namespace ApertureData

variable [HarmFrame]

lemma fixed_int (h : B.ApertureData M) (c) :
    IntervalIntegrable (B.incident c) volume 0 1 := by
  have hs := h.toSize
  obtain ⟨w, hw, e⟩ := h.meas.exists_buc hs.L measurableSet_Icc
  have hw := hw.mono hs.observe
  have hist : HistOn (fun t => (w t).shift (B.o t)) B.obs := by
    obtain ⟨C, hb⟩ := hw.bdd
    exact ⟨BUC.continuous_shift_joint.comp_aestronglyMeasurable
      (hw.meas.prodMk (hs.o_cont.aestronglyMeasurable measurableSet_Icc)),
      C, fun t ht => ((w t).norm_shift _).trans_le (hb t ht)⟩
  change IntervalIntegrable ((fun t => B.innerRead c t (B.incoming 0 t)) ∘ B.down) _ 0 1
  refine down_int hs ((hist.map (innerOp B c)).congr measurableSet_Icc fun t ht => ?_)
  dsimp only
  rw [innerOp_eq, e t (hs.observe ht)]

variable [HarmTheory]

lemma inner_regular (h : B.Size M) (c t j) :
    B.innerRead c t (B.regular j) = B.transfer t j := by
  let k := VJet.translate (B.R⁻¹ • B.o t) j
  have eq : (fun x => B.regular j (B.o t + B.aperture • x)) =
      (VJet.scale (B.r * B.n⁻¹) k).eval := by
    have scale : B.R⁻¹ * B.aperture = B.r * B.n⁻¹ := by
      simp only [aperture, div_eq_mul_inv]
      rw [← mul_assoc, mul_comm B.r, inv_mul_cancel_left₀ h.radius.ne']
    funext x
    dsimp only [regular, k]
    rw [smul_add, smul_smul, scale, VJet.eval_scale, VJet.eval_translate]
  rw [innerRead_eq, eq, VJet.read_eval, VJet.cut_self, VJet.scale_scale,
    mul_comm B.r, mul_assoc, mul_inv_cancel₀ h.r.ne', mul_one]
  rfl

variable [KernelTheory]

lemma split (h : B.ApertureData M) {g : Noise d} {v} (ok : B.Success v g) (c) :
    EqOn (B.total c v g) (B.incident c + (B.direct g + B.inside c (B.run v g))) J := by
  intro s hs
  let t := B.down s
  have z := h.toSize
  have ho : t ∈ B.obs := z.maps (z.unit hs)
  have ht := z.observe ho
  have dn := (ok.input.slice t ht).smooth.differentiable (by norm_num)
  have d0 := (h.meas.slice t ht).smooth.differentiable (by norm_num)
  have dv := ((ok.cx.slice t ht).biotSavart z.L).smooth.differentiable (by norm_num)
  have eq : B.innerRead c t (B.incoming g t - B.incoming 0 t) = B.transfer t (g t).1 := by
    rw [← inner_regular z c]
    have ap := div_pos (mul_pos z.r z.radius) z.clock.pos
    apply innerRead_congr
    rw [abs_of_pos (show 0 < B.aperture from ap)]
    intro x hx
    simp [incoming, h.ball t ho (g t) x hx]
  rw [innerRead_sub B c t dn d0] at eq
  change B.innerRead c t (B.incoming g t + biotSavart B.L (B.run v g t)) =
    B.innerRead c t (B.incoming 0 t) +
      (B.transfer t (g t).1 + B.innerRead c t (biotSavart B.L (B.run v g t)))
  rw [innerRead_add B c t dn dv, ← eq]
  abel

end ApertureData
end Bench

/-! ## A bounded linear choice of representatives

Recover values at a point as an ultralimit of averages
(on intervals with one endpoint at the point). Almost
everywhere there's a genuine limit by Lebesgue differentiation.
The averaging quotients cost at most the essential sup.
-/

namespace Lifting

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Linfty (E : Type) [NormedAddCommGroup E] : Type := Lp E ⊤ (volume : Measure ℝ)

def avg (t : ℝ) (f : Linfty E) (s : ℝ) : E :=
  (s - t)⁻¹ • ∫ x in t..s, f x

omit [NormedSpace ℝ E] in
lemma int (f : Linfty E) (t s : ℝ) : IntervalIntegrable f volume t s :=
  intervalIntegrable_iff.mpr
    (((Lp.memLp f).locallyIntegrable le_top).integrableOn_isCompact
      isCompact_uIcc |>.mono_set uIoc_subset_uIcc)

lemma add (t s) (f g : Linfty E) :
    avg t (f + g) s = avg t f s + avg t g s := by
  rw [avg, avg, avg, ← smul_add, ← intervalIntegral.integral_add (int f ..) (int g ..)]
  exact congrArg _ (intervalIntegral.integral_congr_ae
    ((Lp.coeFn_add f g).mono fun _ h _ => h))

lemma smul (t s) (f : Linfty E) (c : ℝ) :
    avg t (c • f) s = c • avg t f s := by
  rw [avg, avg, smul_comm c, ← intervalIntegral.integral_smul c]
  exact congrArg _ (intervalIntegral.integral_congr_ae
    ((Lp.coeFn_smul c f).mono fun _ h _ => h))

lemma cost (t s) (f : Linfty E) : ‖avg t f s‖ ≤ ‖f‖ := by
  by_cases hs : s - t = 0
  · simp [avg, hs]
  rw [avg, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hs), mul_comm]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx _
  rw [Lp.norm_def, ← toReal_enorm]
  apply ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
  rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]

variable [FiniteDimensional ℝ E]

lemma exists_linear :
    ∃ L : Linfty E →L[ℝ] MeasHist E, ∀ f : Linfty E,
      f =ᵐ[volume] L f ∧ ‖L f‖ ≤ ‖f‖ := by
  let u (t : ℝ) := Ultrafilter.of (𝓝[≠] t)
  have p (f : Linfty E) (t : ℝ) :
      ∃ y, ‖y‖ ≤ ‖f‖ ∧ Tendsto (avg t f) (u t) (𝓝 y) := by
    obtain ⟨y, hy, tend⟩ := (isCompact_closedBall (0 : E) ‖f‖).ultrafilter_le_nhds'
      ((u t).map (avg t f))
      (show ∀ᶠ s in (u t : Filter ℝ), avg t f s ∈ Metric.closedBall 0 ‖f‖ from
        .of_forall fun _ => mem_closedBall_zero_iff.mpr (cost ..))
    exact ⟨y, mem_closedBall_zero_iff.mp hy, tend⟩
  choose y b lim using p
  have lift (f : Linfty E) : f =ᵐ[volume] y f := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      ((Lp.memLp f).locallyIntegrable le_top)] with t h
    have tend : Tendsto (avg t f) (𝓝[≠] t) (𝓝 (f t)) := by
      refine (h t).tendsto_slope.congr (fun s => ?_)
      simp [slope, avg]
    exact tendsto_nhds_unique (tend.mono_left (Ultrafilter.of_le _)) (lim f t)
  let l : Linfty E →ₗ[ℝ] MeasHist E :=
    { toFun := fun f => .ofBound ((Lp.aestronglyMeasurable f).congr (lift f)) (b f)
      map_add' := fun f g => MeasHist.ext fun t =>
        tendsto_nhds_unique (lim _ t)
          (((lim f t).add (lim g t)).congr fun s => (add t s f g).symm)
      map_smul' := fun c f => MeasHist.ext fun t =>
        tendsto_nhds_unique (lim _ t)
          (((lim f t).const_smul c).congr fun s => (smul t s f c).symm) }
  have bd (f) : ‖l f‖ ≤ ‖f‖ := MeasHist.norm_le (b f)
  exact ⟨l.mkContinuous 1 (by simpa only [one_mul] using bd), fun f => ⟨lift f, bd f⟩⟩

end Lifting

lemma NoiseClass.linear_lift (d : ℕ) :
    ∃ L : NoiseClass d →L[ℝ] Noise d, ∀ c : NoiseClass d, c.Lift (L c) :=
  Lifting.exists_linear

/-! ## The correction -/

variable {d m : ℕ} {B : Bench d} {M : ℝ}

/-! ### Windowed direct transfer is linear and smooth -/

namespace Weight

variable {η : Weight d} {f g : ℝ → VJet d}

private abbrev CurveInt (f : ℝ → VJet d) := IntervalIntegrable f volume 0 1

lemma window_add (h : η.BV) (hf : CurveInt f) (hg : CurveInt g) :
    window η (f + g) = window η f + window η g := by
  simp only [window, Pi.add_apply, map_add]
  exact intervalIntegral.integral_add (BV.integrable h hf) (BV.integrable h hg)

lemma window_sub (h : η.BV) (hf : CurveInt f) (hg : CurveInt g) :
    window η (f - g) = window η f - window η g := by
  rw [eq_sub_iff_add_eq, ← window_add (f := f - g) h (hf.sub hg) hg, sub_add_cancel]

lemma window_smul (a : ℝ) (f : ℝ → VJet d) :
    window η (a • f) = a • window η f := by
  simp only [window, Pi.smul_apply, map_smul]
  exact intervalIntegral.integral_smul _ _

variable [HarmTheory]

lemma smooth_direct (h : η.BV) (size : B.Size M) :
    ContDiff ℝ ∞ (fun g : Noise d => window η (B.direct g)) := by
  let test : Noise d →ₗ[ℝ] ℝ :=
    { toFun := fun g => window η (B.direct g)
      map_add' := fun g j => by
        have add : B.direct (g + j : Noise d) = B.direct g + B.direct j :=
          funext fun s => map_add (B.transferOp (B.down s)) _ _
        rw [add, window_add h (size.direct_int g) (size.direct_int j)]
      map_smul' := fun a g => by
        change window η (B.direct (a • ⇑g)) = a • _
        rw [Bench.direct_smul, window_smul] }
  obtain ⟨C, hC⟩ := size.direct_bound
  refine (test.mkContinuous (BV.cost η * C) ?_).contDiff
  intro g
  rw [mul_assoc]
  refine BV.estimate h (size.direct_int g) fun x hx => ?_
  simpa only [one_mul] using
    (Primitive.bdd (size.direct_int g) (hC g)).2 0 ⟨le_rfl, zero_le_one⟩ _ hx

end Weight

namespace Bench

/-! ### Window estimates from transmission -/

lemma Admissible.normalise {g : Noise d} (hg : B.Admissible g) :
    ∃ u, B.Admissible u ∧ ‖g‖ • u = ⇑g := by
  by_cases hz : g = 0
  · subst g
    exact ⟨_, hg, by rw [norm_zero, zero_smul]; rfl⟩
  have hp := norm_pos_iff.mpr hz
  let u := ‖g‖⁻¹ • g
  refine ⟨u, ⟨u.meas, ?_, ?_, ?_⟩, smul_inv_smul₀ hp.ne' ⇑g⟩
  · intro t
    refine (u.bound _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  · intro t ht
    change ‖g‖⁻¹ • (g t) = _
    rw [hg.zero t ht, smul_zero]
  · intro t ht
    have eq : B.regular (u t).1 (B.p t) = ‖g‖⁻¹ • B.regular (g t).1 (B.p t) :=
      map_smul (VJet.evalL _) _ _
    rw [eq, hg.gauge t ht, smul_zero]

lemma direct_zero (B : Bench d) : B.direct 0 = 0 :=
  funext fun _ => map_zero (B.transferOp _)

variable {ε r : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {β : F →ₗ[ℝ] ℝ → VJet d} {f : F →ₗ[ℝ] VF}

/-- We only use transmission with no signal. -/
lemma no_signal (ht : Transmits B M ε β f r) {g : Noise d} (hg : B.Admissible g)
    (hr : ‖g‖ ≤ r) (c) :
    Primitive B.E (B.direct g + (B.inside c (B.run B.omega g) - B.inside c B.baseline))
      (ε * ‖g‖) := by
  obtain ⟨u, hu, eq⟩ := hg.normalise
  obtain ⟨_, _, _, send⟩ := ht.send
  have ha : |‖g‖| = ‖g‖ := abs_of_nonneg (norm_nonneg _)
  have h := ((send 0 (by simp) u hu ‖g‖ (ha.trans_le hr)).2.2.1 c).2
  simpa only [ha, ← direct_smul, eq, map_zero, smul_zero, add_zero, sub_zero] using h

variable [KernelTheory] [HarmTheory] [HarmFrame]
  {η : Weight d} {μ : Test d}

lemma total_window (h : B.ApertureData M)
    (bv : η.BV) (rep : η.Represents μ) {v} {g : Noise d} (ok : B.Success v g) (c) :
    IntervalIntegrable (fun s => η s (B.total c v g s)) volume 0 1 ∧
    window η (B.total c v g) = window η (B.incident c) +
      (window η (B.direct g) + reading μ (B.inside c (B.run v g))) := by
  have z := h.toSize
  have cont := (continuousOn_inside z ok.cx c).mono z.unit
  have hi := cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hd := z.direct_int g
  have hf := h.fixed_int c
  have eq := h.split ok c
  rw [← uIcc_of_le zero_le_one] at eq
  refine ⟨BV.integrable bv ((hf.add (hd.add hi)).congr ?_), ?_⟩
  · exact eq.symm.mono Ioc_subset_Icc_self
  rw [rep _ cont, ← Weight.window_add bv hd hi]
  erw [← Weight.window_add bv hf (hd.add hi)]
  exact intervalIntegral.integral_congr (fun s hs => congrArg (η s) (eq hs))

lemma estimate (z : B.Size M)
    (ht : Transmits B M ε β f r)
    (bv : η.BV) (rep : η.Represents μ)
    {g : Noise d} (hg : B.Admissible g) (hr : ‖g‖ ≤ r) (ok : B.Success B.omega g) (c) :
    ‖window η (B.direct g) + reading μ (B.inside c (B.run B.omega g)) -
      reading μ (B.inside c B.baseline)‖ ≤ BV.cost η * (ε * ‖g‖) := by
  have cont := (continuousOn_inside z ok.cx c).mono z.unit
  have cont₀ := (continuousOn_inside z ht.start.cx c).mono z.unit
  have hi := cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi₀ := cont₀.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [baseline, rep _ cont, rep _ cont₀, add_sub_assoc, ← Weight.window_sub bv hi hi₀]
  erw [← Weight.window_add bv (z.direct_int g) (hi.sub hi₀)]
  refine BV.estimate bv ((z.direct_int g).add (hi.sub hi₀)) fun x hx => ?_
  exact (no_signal ht hg hr c).2 0 ⟨le_rfl, z.E₀⟩ x (z.unit hx)

end Bench

namespace Bench

/-! ### Suffices to solve with sup norm noise -/

lemma total_congr (h : B.Size M) {v} {g k : Noise d} (eq : g =ᵐ[volume] k)
    (ok : B.Success v g) (ok' : B.Success v k) (c) (η : Weight d) :
    window η (B.total c v g) = window η (B.total c v k) := by
  have in_eq : B.incoming g =ᵐ[volume] B.incoming k := by
    filter_upwards [eq] with t ht
    simp only [incoming, ht]
  have run := ok.unique _ (right_mem_Icc.mpr h.span) _ _
    (ae_restrict_of_ae in_eq) ok'.toSolves
  have down : Measure.QuasiMeasurePreserving B.down volume volume := by
    have e : B.down = (1 + ·) ∘ ((B.n ^ 2)⁻¹ • ·) :=
      funext fun s => congrArg (1 + ·) (div_eq_inv_mul ..)
    rw [e]
    exact (measurePreserving_add_left volume (1 : ℝ)).quasiMeasurePreserving.comp
      (volume.quasiMeasurePreserving_smul
        (inv_ne_zero (pow_ne_zero _ h.clock.pos.ne')))
  apply intervalIntegral.integral_congr_ae
  filter_upwards [down.ae_eq_comp in_eq] with s es hs
  rw [uIoc_of_le zero_le_one] at hs
  have ht := h.observe (h.maps (h.unit (Ioc_subset_Icc_self hs)))
  change B.incoming g (B.down s) = _ at es
  unfold total induced
  dsimp only
  rw [run ht, es]
  rfl

lemma descend {C ε : ℝ} {η : Fin m → Weight d} {e : Values m →ₗ[ℝ] VF}
    (h : B.Size M) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (solve : ∀ c, ∃ R > 0, ∃ y : Noise d × Values m → Values m, y 0 = 0 ∧
      ∀ᶠ p : Noise d × Values m in 𝓝 0,
        let g := p.1
        ContDiffAt ℝ ∞ y p ∧ ‖y p‖ < R ∧
        (B.Admissible g → ‖y p‖ ≤ C * (‖p.2‖ + ε * ‖g‖)) ∧
        ∀ z, ‖z‖ < R →
          let v := B.omega + e z
          let new := B.total c v g
          let old := B.total c B.omega 0
          B.Success v g ∧
          (∀ i, IntervalIntegrable (fun s => η i s (new s)) volume 0 1) ∧
          (z = y p ↔ ∀ i, window (η i) new = window (η i) old + p.2 i)) :
    B.Correction C ε η e := by
  obtain ⟨L, rep⟩ := NoiseClass.linear_lift d
  intro c
  obtain ⟨R, hR, y, hy, spec⟩ := solve c
  let p (u : NoiseClass d × Values m) := (L u.1, u.2)
  refine ⟨R, hR, y ∘ p, by simpa [p] using! hy, ?_⟩
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp spec
  filter_upwards [Metric.ball_mem_nhds _ hr] with ⟨w, a⟩ hw
  have small {g} (hg : w.Lift g) : (g, a) ∈ Metric.ball 0 r :=
    mem_ball_zero_iff.mpr
      ((max_le_max hg.2 (le_refl ‖a‖)).trans_lt (mem_ball_zero_iff.mp hw))
  obtain ⟨sm, lo, -, good⟩ := near (small (rep w))
  have cp : ContDiff ℝ ∞ p := (L.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨sm.comp (w, a) cp.contDiffAt, lo, ⟨_, rep w⟩, fun g hg => ?_⟩
  obtain ⟨-, -, cost, verified⟩ := near (small hg)
  -- The two corrections agree by uniqueness.
  have eq : (y ∘ p) (w, a) = y (g, a) := by
    refine (verified _ lo).2.2.mpr fun i => ?_
    exact (total_congr h (hg.1.symm.trans (rep w).1)
      (verified _ lo).1 (good _ lo).1 c _).trans ((good _ lo).2.2.mp rfl i)
  rw [eq]
  exact ⟨fun adm => (cost adm).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg.2 he)) hC), verified⟩

end Bench

/-! ### Inversion and conclusion -/

public theorem known [KernelTheory] [HarmTheory] [HarmFrame] :
    KnownDisturbance := by
  intro d m η bv
  obtain ⟨K, one, cost⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ i, BV.cost (η i) ≤ K := by
    obtain ⟨k, hk⟩ := (finite_range fun i => BV.cost (η i)).bddAbove
    exact ⟨max 1 k, le_max_left .., fun i => le_max_of_le_right (hk (mem_range_self _))⟩
  have Kp := one_pos.trans_le one
  refine ⟨2 * K, by positivity, ?_⟩
  intro B M ε he size ball F _ _ β f r transmit μ e exactData rep
  apply Bench.descend size (by positivity) he
  intro c
  let probe := B.probe μ e c
  let q (p : Noise d × Values m) : Values m :=
    (fun i => window (η i) (B.direct p.1)) + probe p
  have vert z : q (0, z) = probe (0, z) := by
    funext i
    change window (η i) (B.direct 0) + _ = _
    rw [B.direct_zero]
    simp [window]
  have hs := exactData.smooth c
  have smooth : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ q p := by
    filter_upwards [hs] with p hp
    exact (contDiffAt_pi.mpr fun i =>
      ((Weight.smooth_direct (bv i) size).comp contDiff_fst).contDiffAt).add hp.1
  obtain ⟨R, hR, y, hy, near⟩ := vertical.hit smooth
    (by rw [funext vert]; exact exactData.transverse c)
    (hs.mono fun _ h => h.2)
  refine ⟨R, hR, y, hy, ?_⟩
  -- `q` is precisely total readings minus fixed term.
  have data : B.ApertureData M := ⟨size, transmit.start.input, ball⟩
  let total (p : Noise d × Values m) := B.total c (B.omega + e p.2) p.1
  have result (p : Noise d × Values m) (ok : B.Success (B.omega + e p.2) p.1) i :
      IntervalIntegrable (fun s => η i s (total p s)) volume 0 1 ∧
      window (η i) (total p) = window (η i) (B.incident c) + q p i :=
    Bench.total_window data (bv i) (rep i) ok c
  have start := result 0 hs.self_of_nhds.2
  have old : B.total c B.omega 0 = total 0 := by simp [total]
  filter_upwards [near, (continuous_fst.tendsto 0) (Metric.ball_mem_nhds _ transmit.pos)]
    with ⟨g, a⟩ ⟨smooth, small, bound, iff⟩ hr
  have hr : ‖g‖ ≤ r := (mem_ball_zero_iff.mp hr).le
  change ∀ z, ‖z‖ < R → B.Success (B.omega + e z) g ∧
    (z = y (g, a) ↔ q (g, z) = q 0 + a) at iff
  refine ⟨smooth, small, ?_, ?_⟩
  · intro adm
    -- Size of change due to disturbance alone
    have ok : B.Success B.omega g := by simpa using (iff 0 (by simpa using hR)).1
    have pos := mul_nonneg he (norm_nonneg g)
    have shift : ‖q (g, 0) - q 0‖ ≤ K * (ε * ‖g‖) := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg Kp.le pos)).mpr
      intro i
      have le := Bench.estimate size transmit (bv i) (rep i) adm hr ok c
      rw [show q 0 = _ from vert 0]
      change ‖window _ _ + probe (g, 0) i - probe (0, 0) i‖ ≤ _
      simp only [probe, Bench.probe, map_zero, add_zero]
      exact le.trans (mul_le_mul_of_nonneg_right (cost i) pos)
    rw [mul_assoc, mul_add K]
    exact bound.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left (norm_nonneg a) one) shift) zero_le_two)
  · intro z hz
    obtain ⟨ok, eq⟩ := iff z hz
    refine ⟨ok, fun i => (result (g, z) ok i).1, eq.trans (funext_iff.trans ?_)⟩
    refine forall_congr' fun i => ?_
    change q (g, z) i = q 0 i + a i ↔ window (η i) (total (g, z)) = _
    rw [(result (g, z) ok i).2, old, (start i).2, add_assoc, add_right_inj]

end PressureFeedback.Experiment

end

end OAI.MathematicalPhysics.NavierStokes
