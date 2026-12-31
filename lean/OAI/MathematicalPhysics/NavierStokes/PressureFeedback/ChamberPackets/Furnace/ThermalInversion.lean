module

public import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.VectorCalculus.SmoothIntegrand.Integral
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.BasicCalculusOfQCBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Probe
public import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
public import OAI.Analysis.Calculus.JetBounds.HolderComposition
public import OAI.Analysis.PotentialTheory.BiotSavart.Ball
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves

/-!
# Thermal inversion with spatially constant diffusivity

We first give the corresponding Duhamel operator and its qualitative
properties, then prove a Schauder estimate.

## Duhamel operator

Qualitative Duhamel operator for smooth sources (`Coal`, e.g., cyclic in
angle and compact in space); later we give quantitative estimates. `Bath` stores the
spatially constant, time-varying elliptic tensor. `wave` is the Duhamel
integrand; its integral `Bath.run` solves exactly with zero launch
(`Coal.trail`), preserving the basic qualitative smoothness
(`Coal.run_good`). Everything commutes with joint spatial/angle derivatives
and preserves angle symmetries.

First we isolate differentiation with right-continuity in time
(`dt_triangle`). Then we prove regularity of the Duhamel integrand by
viewing each Gaussian smoothing as an integral in the joint spatial+angle
smoothness class. Finally we integrate in time and check the identities.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector

section Duhamel

open KernelOperators
open scoped FastMatOrder

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

omit [CompleteSpace E] in
private lemma dt_integral {K L : ℝ → ℝ → E} {A B : ℝ}
    (hi : ∀ t, IntegrableOn (K t) (Ioc a b))
    (hc : ∀ s, Continuous fun t => K t s)
    (hd : ∀ t s, HasDerivWithinAt (fun r => K r s) (L t s) (Ici t) t)
    (ha : ∀ t s, ‖K t s‖ ≤ A) (hb : ∀ t s, ‖L t s‖ ≤ B) :
    HasDerivR (fun t => ∫ s in Ioc a b, K t s) (fun t => ∫ s in Ioc a b, L t s) (Icc a b) := by
  refine .of_right (continuous_of_dominated (fun t => (hi t).aestronglyMeasurable)
    (fun t => .of_forall (ha t)) (integrable_const _) (.of_forall hc)).continuousOn ?_
  intro t _
  have he : slope (fun r => ∫ s in Ioc a b, K r s) t =
      fun r => ∫ s in Ioc a b, slope (fun u => K u s) t r :=
    funext fun r => by simp_rw [slope_def_module, integral_smul, integral_sub (hi r) (hi t)]
  rw [hasDerivWithinAt_iff_tendsto_slope, he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall fun r => ?_)
    ?_ (integrable_const _) (.of_forall fun s => hasDerivWithinAt_iff_tendsto_slope.mp (hd t s))
  · simp_rw [slope_def_module]
    exact ((hi r).aestronglyMeasurable.sub (hi t).aestronglyMeasurable).const_smul _
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    refine .of_forall fun s => ?_

    have htr := sub_pos.mpr (lt_of_le_of_ne hr.1 (Ne.symm hr.2))
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_of_nonneg htr.le,
      inv_mul_le_iff₀ htr, mul_comm]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (hc s).continuousOn
      (f' := fun x => L x s) (fun x _ => hd x s) (fun x _ => hb x s) r ⟨hr.1, le_rfl⟩

private lemma dt_triangle {K L : ℝ → ℝ → E} {A B : ℝ} {g : ℝ → E}
    (hab : a ≤ b)
    (hi : ∀ t x y, IntervalIntegrable (K t) volume x y)
    (hc : ∀ s, Continuous fun t => K t s)
    (hd : ∀ t s, s ≤ t → HasDerivWithinAt (fun r => K r s) (L t s) (Ici t) t)
    (hg : ∀ t s, t ≤ s → K t s = g s) (hr : ContinuousOnR g (Icc a b))
    (ha : ∀ t s, ‖K t s‖ ≤ A) (hb : ∀ t s, ‖L t s‖ ≤ B) :
    HasDerivR (fun t => ∫ s in a..t, K t s)
      (fun t => (∫ s in a..t, L t s) + g t) (Icc a b) := by
  -- Rectangularize: K constant on the complementary triangle
  let L' t := (Iic t).indicator (L t)
  have hd' (t s) : HasDerivWithinAt (fun r => K r s) (L' t s) (Ici t) t := by
    unfold L'
    rcases le_or_gt s t with h | h
    · rw [indicator_of_mem (mem_Iic.mpr h)]
      exact hd t s h
    · rw [indicator_of_notMem (show s ∉ Iic t from h.not_ge)]
      refine (hasDerivWithinAt_const t _ (g s)).congr_of_eventuallyEq ?_ (hg t s h.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)] with r hr using hg _ _ hr
  have hK := dt_integral (fun t => (hi t a b).1) hc hd' ha
    (fun t s => (norm_indicator_le_norm_self _ _).trans (hb t s))

  have ig {x y} (hxy : x ≤ y) : IntervalIntegrable g volume x y := by
    refine (hi x x y).congr ?_
    rw [uIoc_of_le hxy]
    exact fun _ hs => hg _ _ hs.1.le
  refine ((hK.add (hr.hasDerivR_integral (ig hab))).sub
    (HasDerivR.const (∫ s in a..b, g s) _)).congr (fun t ht => ?_) (fun t ht => ?_)
  · have he : ∫ s in t..b, K t s = ∫ s in t..b, g s :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le ht.2]; exact fun _ hs => hg _ _ hs.1)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_add_adjacent_intervals (ig ht.1) (ig ht.2),
      ← intervalIntegral.integral_add_adjacent_intervals (hi t a t) (hi t t b), he]
    abel
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero, L']
    rw [intervalIntegral.integral_of_le ht.1, setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, min_eq_right ht.2]

end Calculus

variable {p : CostBounds}

structure Bath (p : CostBounds) where
  c : ℝ → ℝ
  A : ℝ → Mat 3 3
  pos t : 0 < c t
  lower t : (p.a 894)⁻¹ ≤ c t
  upper t : c t ≤ p.a 894
  bound t : ‖A t‖ ≤ p.a 894
  elliptic t : c t • 1 ≤ A t
  rc : ContinuousOnR c univ
  right : ContinuousOnR A univ

namespace Bath

variable (d : Bath p)

def cov (t s : ℝ) := p.ν • ∫ r in s..max s t, d.A r

section
variable {E : Type} [NormedAddCommGroup E] {g : ℝ → E} {B : ℝ}

private lemma int (h : ContinuousOnR g univ) (hb : ∀ t, ‖g t‖ ≤ B) (s t : ℝ) :
    IntervalIntegrable g volume s t :=
  (le_total s t).elim (fun hst => (h.mono (subset_univ _)).intervalIntegrable hst fun _ _ => hb _)
    fun hts => ((h.mono (subset_univ _)).intervalIntegrable hts fun _ _ => hb _).symm

lemma dt [NormedSpace ℝ E] [CompleteSpace E] (h : ContinuousOnR g univ)
    {s t} (hi : IntervalIntegrable g volume s t) :
    HasDerivWithinAt (fun u => ∫ r in s..u, g r) (g t) (Ici t) t :=
  intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t) hi
    h.stronglyMeasurable.stronglyMeasurableAtFilter
    ((h t trivial).mono fun _ hx => ⟨trivial, Ioi_subset_Ici_self hx⟩)

end

lemma int_c : ∀ s t, IntervalIntegrable d.c volume s t :=
  int d.rc (fun t => (Real.norm_of_nonneg (d.pos t).le).trans_le (d.upper t))

lemma int_A : ∀ s t, IntervalIntegrable d.A volume s t := int d.right d.bound

lemma cont_cov : Continuous (Function.uncurry d.cov) := by
  have h := intervalIntegral.continuous_primitive d.int_A 0
  refine ((h.comp (continuous_snd.max continuous_fst)).sub
    (h.comp continuous_snd)).const_smul p.ν |>.congr ?_
  rintro ⟨t, s⟩
  exact congrArg (p.ν • ·)
    (intervalIntegral.integral_interval_sub_left (d.int_A 0 (max s t)) (d.int_A 0 s))

lemma dt_cov {s t} (h : s ≤ t) :
    HasDerivWithinAt (fun r => d.cov r s) (p.ν • d.A t) (Ici t) t :=
  ((dt d.right (d.int_A s t)).const_smul p.ν).congr_of_mem
    (fun _ hr => by rw [cov, max_eq_right (h.trans hr)]; rfl) self_mem_Ici

lemma cov_eq_zero {s t} (h : t ≤ s) : d.cov t s = 0 := by
  rw [cov, max_eq_left h]
  simp

lemma lower_cov {s t} (h : s ≤ t) :
    (p.ν * (∫ r in s..t, d.c r)) • 1 ≤ d.cov t s := by
  rw [cov, max_eq_right h, mul_smul, ← intervalIntegral.integral_smul_const]
  simp_rw [intervalIntegral.integral_of_le h]
  exact smul_le_smul_of_nonneg_left (integral_mono ((d.int_c ..).1.smul_const _)
    (d.int_A ..).1 d.elliptic) (sq_nonneg _)

lemma cov_psd (t s) : 0 ≤ d.cov t s :=
  psd_smul (psd_integral (le_max_left s t) (fun r _ =>
    (psd_smul psd_one (d.pos r).le).trans (d.elliptic r))) (sq_nonneg _)

end Bath

open scoped FastPacket

abbrev Gas := ℝ → World → R3

/-- Smooth source with global jet bounds. -/
structure Coal (f : Gas) : Prop where
  jet (k : ℕ) : ∃ M, ∀ t, JetBoundOn k 1 1 (f t) univ M
  rc (z) : ContinuousOnR (fun t => f t z) univ

variable {f : Gas}

lemma Coal.good (hf : Coal f) : Good f :=
  .of_cxROn (CxROn.of_pointwise isOpen_univ
    (fun _ _ _ k => (hf.jet k).imp fun _ h t _ => (h t).subset (subset_univ _))
    (fun z _ => hf.rc z))

lemma Coal.of_compact (hf : Good f) (cyclic : ∀ t, Cyclic (f t))
    (compact : ∃ K, IsCompact K ∧ ∀ t, Lives (f t) K) : Coal f := by
  refine ⟨fun k => ?_, fun z => hf.continuousOnR z _⟩
  obtain ⟨K, hc, hk⟩ := compact
  obtain ⟨M, h⟩ := hf.jet k 1 1 (hc.prod (isCompact_Icc (a := (0 : Ang)) (b := 1)))
  refine ⟨max M 0, fun t ⟨x, b⟩ _ => ?_⟩
  by_cases hx : x ∈ K
  · let z : World := (0, fun i => - (⌊b i⌋ : ℝ))
    have e (i) : (z + (x, b)).2 i = Int.fract (b i) := neg_add_eq_sub ..
    refine ((h t (z + (x, b)) ⟨by simpa [z], fun i => ?_, fun i => ?_⟩).weaken
      (le_max_left ..)).shift.congr (.of_forall fun w => ?_)

    · rw [e]; exact Int.fract_nonneg _
    · rw [e]; exact (Int.fract_lt_one _).le
    · rcases w with ⟨y, c⟩
      change _ = f t (0 + y, _)
      rw [zero_add]
      exact cyclic t y c _ fun i => ⟨⌊b i⌋, by simp [z, neg_add_eq_sub]⟩
  · refine (JetBoundAt.zero.weaken (le_max_right ..)).congr ?_
    exact ((continuous_fst.continuousAt (x := (x, b))).eventually
      (hc.isClosed.isOpen_compl.eventually_mem hx)).mono fun _ hy => hk t _ hy _

lemma Coal.dir (hf : Coal f) (v) : Coal (fun t => gdir v (f t)) where
  jet k := by
    obtain ⟨M, h⟩ := hf.jet (k + 1)
    exact ⟨_, fun t x hx => (h t x hx).dir one_pos v⟩
  rc z := (hf.good.fderiv.clm (Good.const v)).continuousOnR z _

lemma Coal.dirs {ι : Type*} (hf : Coal f) (g : ι → World) (l) :
    Coal (fun t => gdirs g l (f t)) := by
  induction l with
  | nil => exact hf
  | cons i _ ih => exact ih.dir (g i)

open ContinuousLinearMap in
lemma slice_jet {u : World → R3} {k M} (h : JetBoundOn k 1 1 u univ M) (b) :
    JetBoundOn k 1 1 (slice u b) univ M := by
  unfold slice; simpa using h.pull (inl ℝ R3 Ang) (a := (0, b)) (r := 1)
    (by rw [mul_one]; exact norm_inl_le_one ..) (fun _ (_ : _ ∈ univ) => trivial)

lemma Coal.bc (hf : Coal f) (k t b) : BoundedContDiff k (slice (f t) b) :=
  (hf.jet k).imp fun _ h => slice_jet (h t) b

namespace Bath

variable (d : Bath p)

def wave (f : Gas) (t s : ℝ) (z : World) :=
  anisoHeat (d.cov t s) (slice (f s) z.2) z.1

def run (a b : ℝ) (f : Gas) (r : ℝ) (z : World) :=
  let t := clip a b r
  ∫ s in a..t, d.wave f t s z

end Bath

namespace Coal

private def ink (S : Mat 3 3) (y : R3) : World := (-factor S y, 0)

private lemma ink_continuous (S) : Continuous (ink S) :=
  (factor S).continuous.neg.prodMk continuous_const

variable (d : Bath p)

private lemma wave_eq (f : Gas) (t s) :
    d.wave f t s = fun z => ∫ y, f s (ink (d.cov t s) y + z) ∂law 1 := by
  funext ⟨x, b⟩
  simp [Bath.wave, aniso_shift, slice, ink]

private lemma mix_smooth (hf : Coal f) (k : ℕ) (S s) :
    SmoothIntegrand k (fun y z => f s (ink S y + z)) (law 1) univ :=
  smooth_shift ((hf.jet k).imp fun _ h => h s) (ink_continuous S)

lemma wave_jet (hf : Coal f) (k : ℕ) :
    ∃ M, ∀ t s, JetBoundOn k 1 1 (d.wave f t s) univ M := by
  obtain ⟨M, h⟩ := hf.jet k
  refine ⟨M, fun t s => ?_⟩
  rw [wave_eq]
  exact jetOn_shift_integral ⟨M, h s⟩ (ink_continuous _) (h s)

private lemma wave_dir (hf : Coal f) (t s v) :
    gdir v (d.wave f t s) = d.wave (fun r => gdir v (f r)) t s := by
  funext z
  have h := hf.mix_smooth 1 (d.cov t s) s
  rw [wave_eq, wave_eq]
  unfold gdir
  rw [← iteratedFDeriv_one_apply (fun _ => v), h.iter_integral trivial le_rfl,
    ContinuousMultilinearMap.integral_apply (h.iter_integrable trivial le_rfl)]
  simp only [iteratedFDeriv_one_apply, fderiv_comp_add_left]

private lemma wave_both (hf : Coal f) (z : World) :
    Continuous (fun p : ℝ × TimeR => d.wave f p.1 p.2.time z) := by
  have hc : Continuous (fun p : TimeR × World => f p.1.time p.2) := by
    simpa using hf.good.cxROn.cx.continuousOn
  obtain ⟨M, h⟩ := hf.jet 0
  exact (continuousOn_aniso_param (f := fun s : TimeR => slice (f s.time) z.2)
    (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    (continuous_const (y := z.1)) (fun _ _ => (h _ _ trivial).norm_le)).comp_continuous
      ((d.cont_cov.comp (continuous_fst.prodMk
        (TimeR.continuous_time.comp continuous_snd))).prodMk continuous_snd)
      (fun _ => ⟨d.cov_psd .., trivial⟩)

lemma wave_good (hf : Coal f) (t) : Good (d.wave f t) :=
  Coal.good ⟨fun k => (hf.wave_jet d k).imp fun _ h => h t, fun z =>
    TimeR.continuousOn_time_iff.mp
      (((hf.wave_both d z).comp (continuous_const.prodMk continuous_id)).continuousOn)⟩

variable {a b : ℝ}

lemma slice_wave (hf : Coal f) (t β) : Good (fun s => slice (d.wave f t s) β) :=
  (hf.wave_good d t).comp (Good.id.prodMk (Good.const β))

lemma dd_run (hf : Coal f) (a b t β i j) :
    partialDeriv i (partialDeriv j (slice (d.run a b f t) β)) = fun x =>
    ∫ s in Ioc a (clip a b t), partialDeriv i
      (partialDeriv j (slice (d.wave f (clip a b t) s) β)) x := by
  unfold slice Bath.run; simp only [intervalIntegral.integral_of_le left_le_clip]
  exact funext fun x => SmoothIntegrand.iteratedPartialDeriv_integral
    ((hf.slice_wave d _ β).smoothIntegrand_Ioc ..)
    (mem_univ x) [i, j] (nat_le_infty _)

private lemma lap_run (hf : Coal f) {t} (ht : t ∈ Icc a b) (β S x) :
    matrixLap S (slice (d.run a b f t) β) x =
      ∫ s in a..t, matrixLap S (slice (d.wave f t s) β) x := by
  let u s := slice (d.wave f t s) β
  have h : SmoothIntegrand ∞ u (volume.restrict (Ioc a t)) univ :=
    (hf.slice_wave d t β).smoothIntegrand_Ioc ..
  have hi i j : IntegrableOn
    (fun s => mentry S i j • partialDeriv i (partialDeriv j (u s)) x) (Ioc a t) :=
    ((SmoothIntegrand.dom_iteratedPartialDeriv h [i, j] (nat_le_infty _)).integrable
      (mem_univ x)).smul (mentry S i j)
  rw [intervalIntegral.integral_of_le ht.1]
  unfold matrixLap
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf.dd_run, clip_eq ht, integral_smul]

private lemma lap_bdd (hf : Coal f) (β x) :
    ∃ M, ∀ t s, ‖matrixLap (p.ν • d.A t) (slice (d.wave f t s) β) x‖ ≤ M := by
  obtain ⟨C, h⟩ := hf.wave_jet d 2
  refine ⟨∑ _ : Fin 3, ∑ _ : Fin 3, (‖p.ν‖ * p.a 894) * (2 * C), fun t s =>
    norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_⟩
  rw [norm_smul, mentry_smul, norm_mul]
  have he := (norm_mentry_le (d.A t) i j).trans (d.bound t)
  refine mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) ?_
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans he))
  unfold partialDeriv
  simpa [← one_add_one_eq_two] using
    (((slice_jet (h t s) β x trivial).dir one_pos (unitVec j)).dir one_pos (unitVec i)).norm_le

end Coal

/-- Pointwise forced equation with zero launch and constant extensions. -/
structure Trail (a b : ℝ) (u f : ℝ → R3) : Prop where
  start : u a = 0
  hold (t) : u (clip a b t) = u t
  dt : HasDerivR u f (Icc a b)

namespace Coal

variable (d : Bath p) {a b : ℝ}

lemma trail (hf : Coal f) (hab : a ≤ b) (z) :
    Trail a b (d.run a b f · z)
      (fun t => matrixLap (p.ν • d.A t) (slice (d.run a b f t) z.2) z.1 + f t z) where
  start := by simp [Bath.run, clip]
  hold t := by simp only [Bath.run, clip_eq (clip_mem hab t)]
  dt := by
    let K t s := d.wave f t s z
    let L t s := matrixLap (p.ν • d.A t) (slice (d.wave f t s) z.2) z.1
    have hc (s) : Continuous fun t => K t s :=
      have h := (hf.wave_both d z).comp (continuous_id.prodMk (continuous_const (y := TimeR.mk s)))
      h
    have hd t s (h : s ≤ t) : HasDerivWithinAt (fun r => K r s) (L t s) (Ici t) t :=
      hasDeriv_anisoHeat (hf.bc _ s z.2) self_mem_Ici (d.dt_cov h) (fun _ _ => d.cov_psd ..) z.1
    have he t s (h : t ≤ s) : K t s = f s z := by
      unfold K Bath.wave
      rw [d.cov_eq_zero h, anisoHeat_zero]; rfl
    obtain ⟨M, h⟩ := hf.wave_jet d 0
    obtain ⟨N, hN⟩ := hf.lap_bdd d z.2 z.1

    refine (dt_triangle (K := K) (g := fun s => f s z) hab
      (fun t => (hf.wave_good d t).intervalIntegrable z) hc hd he (hf.good.continuousOnR z _)
      (fun t s => (h t s z trivial).norm_le) hN).congr
      (fun t ht => by simp [Bath.run, clip_eq ht, K]) ?_
    intro t ht
    simp only [hf.lap_run d ht, L]

lemma run_good (hf : Coal f) (hab : a ≤ b) : Good (d.run a b f) := by
  refine Coal.good ⟨?_, ?_⟩
  · intro n
    obtain ⟨C, h⟩ := hf.wave_jet d n
    refine ⟨(b - a) * C, fun t => ?_⟩
    let τ := clip a b t
    unfold Bath.run
    simp_rw [intervalIntegral.integral_of_le left_le_clip]
    refine (jetOn_integral isOpen_univ one_pos (integrable_const C) (.of_forall (h τ))
      (fun x _ => (((hf.wave_good d τ).smoothIntegrand_Ioc ..).integrable
        (mem_univ x)).aestronglyMeasurable)).weaken ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le left_le_clip, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (clip_mem hab t).2 _)
      ((h τ τ).nonneg univ_nonempty)
  · intro z
    have h := hf.trail d hab z
    have hc := h.dt.cont.comp_continuous continuous_clip (clip_mem hab)
    exact continuousOnR_of_continuousOn (hc.congr h.hold).continuousOn

lemma run_dir (hf : Coal f) (v t) :
    gdir v (d.run a b f t) = d.run a b (fun s => gdir v (f s)) t := by
  let τ := clip a b t
  let ev := ContinuousLinearMap.apply ℝ R3 v
  have h := hf.wave_good d τ
  funext z
  change ev (fderiv ℝ (prim a b (d.wave f τ) t) z) = _
  rw [h.fderiv_prim, ← h.fderiv.prim_map]
  change prim a b (fun s => gdir v (d.wave f τ s)) t z = _
  simp only [hf.wave_dir]; rfl

lemma run_dirs {ι : Type*} (hf : Coal f) (g : ι → World) (l t) :
    gdirs g l (d.run a b f t) = d.run a b (fun s => gdirs g l (f s)) t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gdirs_cons, ih]
    exact (hf.dirs g l).run_dir d _ _

end Coal

lemma Bath.same_slice (d : Bath p) {a b β γ}
    (h : ∀ s, slice (f s) β = slice (f s) γ) (t) :
    slice (d.run a b f t) β = slice (d.run a b f t) γ := by
  funext x
  unfold slice run wave
  simp only [h]

lemma Bath.run_cyclic (hf : ∀ s, Cyclic (f s)) (d : Bath p) (a b t) : Cyclic (d.run a b f t) :=
  fun x β γ h => congrFun (d.same_slice (fun s => funext fun y => hf s y β γ h) t) x

private lemma integrate_wave {X : Type} [MeasurableSpace X] {μ : Measure X} {m}
    {u : X → World → R3} (hi : ∀ z, Integrable (u · z) μ)
    (hw : ∀ x, Waveform m (u x)) :
    Waveform m (fun z => ∫ x, u x z ∂μ) := by
  intro s z
  rw [← integral_smul, ← integral_smul, ← integral_add]
  · exact integral_congr_ae (.of_forall fun x => hw x s z)
  · exact (hi z).smul (cosine m s)
  · exact (hi (probeShift (quarter m) z)).smul (sine m s)

lemma Coal.run_waveform (hf : Coal f) {m} (hw : ∀ t, Waveform m (f t))
    (d : Bath p) (a b t) : Waveform m (d.run a b f t) := by
  unfold Bath.run
  simp only [intervalIntegral.integral_of_le left_le_clip]
  refine integrate_wave (fun z => ((hf.wave_good d _).intervalIntegrable z ..).1) fun s => ?_
  rw [wave_eq]
  refine integrate_wave (fun z => (hf.mix_smooth 0 _ _).integrable trivial) fun y r z => ?_
  have e (w q) : w + probeShift q z = probeShift q (w + z) := by simp [probeShift, add_assoc]; rfl
  rw [e, e, hw s r]

end Duhamel

/-!
## Two-derivative gain in the scaled Hölder jet norm

Here we prove
`Coal.run_sharp` and `Coal.dd_sharp`, estimating the solution. The latter
estimate is crucial for the contraction step: it costs [700.1] despite
a much larger cost allowed in diffusivity itself. Input norm is relative
to the lower ellipticity rate.

* Factor off isotropic heat, cancel Gaussian kernel derivatives
  (`kernel_bound`). At thermal depth $r$, estimate the second derivative
  in Jet norm using either input value or input Hölder modulus. This costs
  $r^{-3/4}/(1+r^{1/4})$. Integrate using a log barrier.
* For the difference of jets at scaled distance $δ^2$ we use only the
  Hölder-input estimate, charging the second derivative twice for small r,
  or the third derivative for large r. This costs
  $r^{-3/4} (δ/(δ+r^{1/4}))^2$. Its integral costs $δ$.
* Use a comparison lemma for both barriers.
* Throw in the zeroth derivative value and reconstruct full Hölder jets.
-/

open scoped FastPacket

variable {p : CostBounds} {k : ℕ} {B : ℝ} {u : R3 → R3}

def Moment (p : CostBounds) (l : List (Fin 3)) (s : ℝ) :=
  ∀ t : ℝ, 0 < t →
    Integrable (fun y : R3 => ‖y‖^s * ‖iteratedPartialDeriv l (gaussianKernel t) y‖) ∧
    (∫ y : R3, ‖y‖^s * ‖iteratedPartialDeriv l (gaussianKernel t) y‖) ≤ p.S * t ^ ((s - l.length) / 2)

class Moments (p : CostBounds) : Prop where
  bound (l : List (Fin 3)) (hl : l.length ≤ 3) (s) (hs : s ∈ ({0, 1 / 2} : Set ℝ)) : Moment p l s

lemma provided_moments : Provided Moments := by
  have hf : Set.Finite {l : List (Fin 3) | l.length ≤ 3} := by
    refine (Set.finite_range (fun v : Σ n : Fin 4, Fin n.val → Fin 3 => List.ofFn v.2)).subset ?_
    exact fun l hl => ⟨⟨⟨_, Nat.lt_succ_of_le hl⟩, l.get⟩, List.ofFn_get _⟩
  have h : Provided fun p => ∀ l : List (Fin 3), l.length ≤ 3 →
      ∀ s ∈ ({0, 1 / 2} : Set ℝ), Moment p l s := by
    refine Provided.finite hf fun l _ =>
      Provided.finite (by simp) fun s hs => ?_
    obtain ⟨C, _, h⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := ℝ) l (s := s)
      (by simp at hs; rcases hs with rfl | rfl <;> norm_num) 1
    filter_upwards with e scale
    filter_upwards [(Note.tendsto_cost (m := .a 700) (by decide)).eventually
      (eventually_ge_atTop C)] with i hi
    intro t ht
    obtain ⟨hint, hC⟩ := h (z := t) ht ⟨ht.le, by simp [abs_of_pos ht]⟩
    rw [RCLike.re_to_real] at hC
    exact ⟨hint, hC.trans (mul_le_mul_of_nonneg_right hi (by positivity))⟩
  exact Provided.mono h fun _ h => ⟨h⟩

section Smoothing
open KernelOperators
open scoped FastMatOrder

private lemma kernel_cancel {l : List (Fin 3)} (hl : l ≠ []) {t : ℝ} (ht : 0 < t) (v : R3) :
    ∫ y, iteratedPartialDeriv l (gaussianKernel t) y • v = 0 := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have h := iteratedPartialDeriv_heat (d := 3) (z := t) ht le_top (memLp_top_const v)
    refine (h (i :: l) 0).symm.trans ?_
    rw [iteratedPartialDeriv_cons, show iteratedPartialDeriv l (heat t (fun _ : R3 => v)) =
      fun _ => ∫ y, iteratedPartialDeriv l (gaussianKernel t) y • v
      from funext (h l)]
    exact partialDeriv_const ..

variable [p.Ready]

private lemma shift_jet (hu : Sharp p k u B) (hbc : BoundedContDiff k u)
    {s} (hs : s ∈ ({0, 1 / 2} : Set ℝ)) (S y) :
    JetBoundOn k 1 p.V⁻¹ (fun x => anisoHeat S u (-y + x) - anisoHeat S u x) univ
      (‖y‖ ^ s * (2 * B * p.V ^ s)) := by
  have e :
      (fun x => anisoHeat S u (-y + x) - anisoHeat S u x) =
      anisoHeat S (fun x => u (-y + x) - u x) := by
    funext x
    simp only [aniso_shift, add_left_comm (-y)]
    exact (integral_sub ((smooth_aniso hbc S).integrable trivial)
      ((smooth_aniso hbc S).integrable trivial)).symm
  rw [e]
  refine anisoHeat_jetOn ((hbc.shift _).sub hbc) ?_ S
  simp at hs
  rcases hs with rfl | rfl
  · simpa [two_mul] using (hu.jetOn.shift (-y)).sub hu.jetOn
  · intro x _
    have h := hu.shift_sub (inv_pos.mpr p.V_pos) (mem_univ (-y + x)) (mem_univ (0 + x))
    simp only [zero_add, dist_zero_right, norm_neg] at h
    exact h.weaken (by spend [hu.nonneg univ_nonempty, norm_nonneg y])

private lemma kernel_bound [Moments p]
    (hu : Sharp p k u B) (hbc : BoundedContDiff k u) {l : List (Fin 3)}
    (hne : l ≠ []) (hlen : l.length ≤ 3) {s} (hs : s ∈ ({0, 1 / 2} : Set ℝ))
    {S t} (ht : 0 < t) (hS : t • 1 ≤ S) :
    JetBoundOn k 1 p.V⁻¹ (iteratedPartialDeriv l (anisoHeat S u)) univ
      (p.S * t ^ ((s - l.length) / 2) * (2 * B * p.V ^ s)) := by
  classical
  let T := S - t • 1
  let v := anisoHeat T u
  have hv := anisoHeat_jetOn hbc hu.jetOn T
  have hc : Continuous v := hv.contDiff.continuous
  have hm : MemLp v ⊤ volume := memLp_top_of_bound hc.aestronglyMeasurable B
    (.of_forall fun _ => (hv _ trivial).norm_le)
  have hb := hbc.order (Nat.zero_le _)
  have hz : 0 < RCLike.re t := ht
  let L y x := iteratedPartialDeriv l (gaussianKernel t) y • (v (-y + x) - v x)
  have e : iteratedPartialDeriv l (anisoHeat S u) = fun x => ∫ y, L y x := by
    funext x
    rw [show S = t • 1 + T from (add_sub_cancel ..).symm,
      anisoHeat_add hb (psd_smul psd_one ht.le) (sub_nonneg.mpr hS),
      anisoHeat_scalar (bc_anisoHeat hb T) ht.le, iteratedPartialDeriv_heat hz le_top hm]
    simp only [L, neg_add_eq_sub, smul_sub]
    rw [integral_sub (integrable_heat hz le_top hm l x)
          (integrable_heat hz le_top (memLp_top_const (v x)) l x),
      kernel_cancel hne ht (v x), sub_zero]
  obtain ⟨hi, hval⟩ := Moments.bound (p := p) l hlen s hs t ht
  rw [e]
  refine (jetOn_integral isOpen_univ (inv_pos.mpr p.V_pos)
    (hi.mul_const (2 * B * p.V ^ s)) (.of_forall fun y => ?_) (fun x _ => ?_)).weaken ?_
  · exact ((shift_jet hu hbc hs T y).const_smul _).weaken (by ring_nf; exact le_rfl)
  · have hg := (contDiff_iteratedPartialDeriv (contDiff_gaussianKernel (d := 3) t) (m := 0) l
      (by rw [zero_add]; exact nat_le_infty _)).continuous
    exact (hg.smul ((hc.comp (continuous_neg.add continuous_const)).sub
      continuous_const)).aestronglyMeasurable
  · rw [integral_mul_const]
    have := hu.nonneg univ_nonempty
    have := p.V_pos
    exact mul_le_mul_of_nonneg_right hval (by positivity)

end Smoothing

namespace Bath
variable (d : Bath p) {a t s : ℝ}

def depth (t s : ℝ) := ∫ r in s..t, d.c r

lemma depth_nonneg (h : s ≤ t) : 0 ≤ d.depth t s :=
  intervalIntegral.integral_nonneg h (fun r _ => (d.pos r).le)

variable [p.Ready]

lemma depth_pos (h : s < t) : 0 < d.depth t s := by
  refine lt_of_lt_of_le ?_ (intervalIntegral.integral_mono_on h.le intervalIntegrable_const
    (d.int_c ..) (fun r _ => d.lower r))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  spend [sub_pos.mpr h]

lemma log_depth (h : a ≤ t) (ht : t - a ≤ 2) :
    Real.log (1 + d.depth t a ^ (1 / 4 : ℝ)) ≤ p.L := by
  have hi := intervalIntegral.integral_mono_on h (d.int_c ..)
    intervalIntegrable_const (fun r _ => d.upper r)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hr := d.depth_nonneg h
  rw [← CostBounds.Ready.log_V]
  exact Real.log_le_log (by positivity)
    (by spend [show d.depth t a ≤ _ from hi, ht, sub_nonneg.mpr h, hr])

/-- Integrate a singular cost by a derivative barrier in the quarter-power
of thermal depth. Avoids integrability assumptions on that singularity. -/
private lemma barrier {φ φ' : ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hat : a ≤ t) (hi : IntegrableOn g (Ioc a t)) (hg : ContinuousOnR g (Icc a t))
    (h0 : φ 0 = 0) (hc : ContinuousOn φ (Ici 0))
    (hd : ∀ q : ℝ, 0 < q → HasDerivAt φ (φ' q) q)
    (hb : ∀ s ∈ Ico a t, g s ≤ C * d.c s * d.depth t s ^ (1 / 4 - 1 : ℝ) *
      φ' (d.depth t s ^ (1 / 4 : ℝ))) :
    ∫ s in Ioc a t, g s ≤ 4 * C * φ (d.depth t a ^ (1 / 4 : ℝ)) := by
  rw [← intervalIntegral.integral_of_le hat]
  let q s := d.depth t s ^ (1 / 4 : ℝ)
  let H s := 4 * C * (φ (q a) - φ (q s))
  have hq : Continuous q := by
    have h : Continuous (d.depth t) :=
      (intervalIntegral.continuous_primitive d.int_c t).neg.congr fun s =>
        (intervalIntegral.integral_symm ..).symm
    exact h.rpow_const fun _ => .inr (by norm_num)
  have hH : ContinuousOn H (Icc a t) := continuousOn_const.mul
    (continuousOn_const.sub (hc.comp hq.continuousOn fun _ hs =>
      Real.rpow_nonneg (d.depth_nonneg hs.2) _))
  have hs := hg.hasDerivR_integral ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr hi)
  have e : H t = 4 * C * φ (q a) := by simp [H, q, depth, h0]
  let L s := C * d.c s * d.depth t s ^ (1 / 4 - 1 : ℝ) * φ' (q s)
  refine le_trans (image_le_of_deriv_right_le_deriv_boundary hs.cont (fun _ => hs.right)
    (by simp [H]) hH (B' := L) ?_ hb (right_mem_Icc.mpr hat)) e.le
  intro s hs
  have hr := d.depth_pos hs.2
  have hd' : HasDerivWithinAt (d.depth t) (-d.c s) (Ici s) s :=
    (dt d.rc (d.int_c t s)).neg.congr_of_mem (fun r _ => intervalIntegral.integral_symm ..)
      self_mem_Ici
  have hq' := hd'.rpow_const (p := (1 / 4 : ℝ)) (.inl hr.ne')
  convert! (((hd (q s) (Real.rpow_pos_of_pos hr _)).comp_hasDerivWithinAt s hq').const_sub
    (φ (q a))).const_mul (4 * C) using 1
  unfold L; ring

end Bath

variable [p.Ready] [Moments p]

private abbrev fee (p : CostBounds) (B) := p.S ^ 2 * B * p.V ^ 2

section

variable {r c : ℝ} {S : Mat 3 3}

/-- Second derivatives. Bound compatible with the log barrier. -/
private lemma jet_cost (hu : Sharp p k u (c * B)) (hbc : BoundedContDiff k u)
    (hb : 0 ≤ B) (hc : 0 < c) (hr : 0 < r) (hS : (p.ν * r) • 1 ≤ S) (i j x) :
    jetNorm k 1 p.V⁻¹ (partialDeriv i (partialDeriv j (anisoHeat S u))) x ≤
      fee p B * c * r ^ (1 / 4 - 1 : ℝ) * (1 + r ^ (1 / 4 : ℝ))⁻¹ := by
  have h s hs := (kernel_bound hu hbc (l := [i, j]) (by simp) (by simp)
    (s := s) hs (mul_pos p.ν_pos hr) hS x trivial).le
  simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    iteratedPartialDeriv_cons, iteratedPartialDeriv_nil] at h
  rcases le_total r 1 with hl | hl
  · exact (h _ (Or.inr rfl)).trans (by spend [hb, hc, hr, hl])
  · exact (h _ (Or.inl rfl)).trans (by spend [hb, hc, hr, hl])

/-- Second derivatives. Difference bound compatible with the fractional barrier. -/
private lemma djet_cost (hu : Sharp p k u (c * B)) (hbc : BoundedContDiff k u)
    (hb : 0 ≤ B) (hc : 0 < c) (hr : 0 < r) (hS : (p.ν * r) • 1 ≤ S) (i j)
    {x y} (hxy : x ≠ y) :
    let w := partialDeriv i (partialDeriv j (anisoHeat S u))
    let δ := (dist x y / p.V⁻¹) ^ (1 / 2 : ℝ)
    djet k 1 p.V⁻¹ w x w y ≤
      fee p B * c * r ^ (1 / 4 - 1 : ℝ) * (δ ^ 2 / (δ + r ^ (1 / 4 : ℝ)) ^ 2) := by
  intro w δ
  have hν := mul_pos p.ν_pos hr
  have hd := dist_pos.mpr hxy
  rcases le_total (r ^ (1 / 4 : ℝ)) δ with hl | hl
  · have h := kernel_bound hu hbc (l := [i, j]) (by simp) (by simp) (.inr rfl) hν hS
    refine djet_le_add.trans ((add_le_add (h x trivial).le (h y trivial).le).trans ?_)
    simp only [List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    unfold δ at hl ⊢
    spend [hb, hc, hr, hl, hd]
  · have h m := kernel_bound hu hbc (l := [m, i, j]) (by simp) (by simp) (.inr rfl) hν hS
    have hs : ContDiff ℝ ∞ w :=
      contDiff_partialDeriv (contDiff_partialDeriv
        (contDiff_anisoHeat (hbc.order (Nat.zero_le _)) hν hS) j (m := ∞) (by simp))
        i (by simp)
    simp only [iteratedPartialDeriv_cons, iteratedPartialDeriv_nil, List.length_cons, List.length_nil,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
    have deriv : JetBoundOn k 1 p.V⁻¹ (fderiv ℝ w) univ _ :=
      fun _ _ => .d_of_partialDeriv fun m => h m _ trivial
    refine (djet_mean_of_deriv (fun _ _ => (hs.of_le (nat_le_infty _)).contDiffAt)
      (deriv.subset (subset_univ _)) (inv_pos.mpr p.V_pos).le).trans ?_
    unfold δ at hl ⊢
    spend [hb, hc, hr, hl, hd]

end

private lemma rc_djet {f g : ℝ → R3 → R3} (hf : Good f) (hg : Good g) (r x y I) :
    ContinuousOnR (fun s => djet k 1 r (f s) x (g s) y) I := by
  intro t ht
  unfold ContinuousWithinAt djet
  exact tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul
    (((hf.iter i).continuousOnR x I t ht).dist ((hg.iter i).continuousOnR y I t ht)))

namespace Coal

variable (d : Bath p) {f : Gas} {a b r : ℝ} {β : Ang}

lemma dd_sharp (hf : Coal f) (ht : clip a b r - a ≤ 2)
    (hb : 0 ≤ B) (hs : ∀ s ∈ Ico a (clip a b r), Sharp p k (slice (f s) β) (d.c s * B))
    (i j) :
    Sharp p k (partialDeriv i (partialDeriv j (slice (d.run a b f r) β)))
      (p.V ^ 2 * p.a 700.1 * B) := by
  let t := clip a b r
  have hat : a ≤ t := left_le_clip
  let w s := partialDeriv i (partialDeriv j (slice (d.wave f t s) β))
  have hw : Good w := ((hf.slice_wave d t β).pd j).pd i
  rw [hf.dd_run]
  have hd := hw.smoothIntegrand_Ioc a t
  have hi x : IntegralJetAt k _ w (fun z => ∫ s in Ioc a t, w s z) x :=
    SmoothIntegrand.integralJetAt (hd.of_le (nat_le_infty k)) (mem_univ x)
  have hc : 0 ≤ fee p B := by spend [hb]
  have hr := d.depth_nonneg hat
  refine HolderJetOn.of_djet (fun x _ => (hi x).jetAt.weaken ?_) ?_
  · have hrc : ContinuousOnR
      (fun s => jetNorm k 1 p.V⁻¹ (w s) x) (Icc a t) := by
      simp_rw [← djet_zero (y := x)]
      exact rc_djet (g := fun _ _ => 0) hw Good.zero p.V⁻¹ x x (Icc a t)
    refine (d.barrier (C := fee p B) (φ := fun q => Real.log (1 + q)) (φ' := fun q => (1 + q)⁻¹)
      hat (hi x).int_jetNorm hrc (by simp) ?_ ?_ ?_).trans ?_
    · exact (continuousOn_const.add continuousOn_id).log (fun _ h => (add_pos_of_pos_of_nonneg
        one_pos h).ne')
    · intro q h
      simpa using ((hasDerivAt_id' q).const_add 1).log (by dsimp; positivity)
    · exact fun s h => jet_cost (hs s h) (hf.bc ..) hb (d.pos s)
        (d.depth_pos h.2) (d.lower_cov h.2.le) i j x
    · exact (mul_le_mul_of_nonneg_left (d.log_depth hat ht)
        (mul_nonneg (by norm_num) hc)).trans (by spend [hb])
  · intro hv x _ y _
    by_cases hxy : x = y
    · subst y; simp
    let δ := (dist x y / p.V⁻¹) ^ (1 / 2 : ℝ)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos (dist_pos.mpr hxy) hv) _
    apply ((hi x).djet_le (hi y)).trans
    refine (d.barrier (C := fee p B) (φ := fun q => δ * q / (δ + q))
      (φ' := fun q => δ ^ 2 / (δ + q) ^ 2)
      hat ((hi x).int_djet (hi y)) (rc_djet hw hw p.V⁻¹ x y _) (by simp) ?_ ?_ ?_).trans ?_
    · exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
        fun _ h => (add_pos_of_pos_of_nonneg hδ h).ne'
    · intro q h
      convert! ((hasDerivAt_id' q).const_mul δ).div ((hasDerivAt_id' q).const_add δ)
        (by dsimp; positivity) using 1
      ring
    · exact fun s h => djet_cost (hs s h) (hf.bc ..) hb (d.pos s)
        (d.depth_pos h.2) (d.lower_cov h.2.le) i j hxy
    · change _ ≤ _ * δ
      spend [hb, hδ, hr]

lemma run_sharp (hf : Coal f) (hab : a ≤ b) (ht : clip a b r - a ≤ 2)
    (hb : 0 ≤ B) (hs : ∀ s ∈ Ico a (clip a b r), Sharp p k (slice (f s) β) (d.c s * B)) :
    Sharp p (k + 2) (slice (d.run a b f r) β) (p.a 894.1 * B) := by
  let v := slice (d.run a b f r) β
  have hv : ContDiff ℝ ∞ v := smooth_slice ((hf.run_good d hab).smooth r) β
  have h := hf.dd_sharp d ht hb hs
  have h0 x : ‖v x‖ ≤ p.a 894 * B * 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := p.a 894 * B) ?_).trans ?_
    · rw [uIoc_of_le left_le_clip]
      filter_upwards [show ∀ᵐ s, s ≠ clip a b r by simp [ae_iff]] with s hne hs'
      exact norm_anisoHeat_le (fun y =>
        ((hs s ⟨hs'.1.le, hs'.2.lt_of_ne hne⟩).norm_le (mem_univ y)).trans
          (mul_le_mul_of_nonneg_right (d.upper s) hb)) _ x
    · rw [abs_of_nonneg (sub_nonneg.mpr left_le_clip)]
      exact mul_le_mul_of_nonneg_left ht (by spend [hb])
  -- Consolidate the D² estimate and recover the full norm.
  have h2 : Sharp p k (fderiv ℝ (fderiv ℝ v)) (3 * (3 * (p.V ^ 2 * p.a 700.1 * B))) := by
    refine HolderJetOn.d_of_partialDeriv fun j => ?_
    rw [partialDeriv_fderiv j (hv.of_le (by decide))]
    exact HolderJetOn.d_of_partialDeriv fun i => h i j
  have hr := inv_pos.mpr p.V_pos
  have h1 x : ‖fderiv ℝ v x‖ ≤ 4 ^ 2 * (p.a 894 * B * 2) / p.V⁻¹ := by
    simpa using iterated_interp (x := x) hr
      (fun _ _ => (hv.of_le (nat_le_infty _)).contDiffAt)
      (fun y _ => h0 y)
      (fun y _ z _ _ => by
        apply (dist_le_norm_add_norm ..).trans
        simp only [← norm_iteratedFDeriv_fderiv]
        simp
        spend [hb, h2.norm_le (mem_univ y), h2.norm_le (mem_univ z)])
      (by decide : 1 ≤ 2)
  have ha : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  exact ((h2.of_fderiv_value (fun x _ => h1 x) (hv.fderiv_right (by simp))
    convex_univ ha hr).of_fderiv_value (fun x _ => h0 x) hv convex_univ ha hr).weaken
    (by spend [hb])

end Coal

end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
