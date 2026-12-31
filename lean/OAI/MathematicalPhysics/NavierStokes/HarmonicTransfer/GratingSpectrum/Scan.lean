module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeeleyExtensionForShortSlab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrum.ChangingFourierFrequencyToSpeed

/-!
# Grating spectrum

Extend the data in time, then take spatial Fourier transforms to obtain profiles
on a plane of time and speed, with sizes (including the variations needed for weighted
and local bounds), sharp spectral support and an exact inversion statement.
See `Profile` for the Fourier part abstractly; here specialize and check all the
parameters and bounds, using the precise `GrateShape` hypotheses.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.GratingSpectrum

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {w : Width} {b : Skt} {i : Label}

/-! ## Scales and support -/

open Classical in
/-- Time rate for the grating envelope. For the plate this is always the narrow one. -/
def tr (w : Width) (i : Label) : ℝ :=
  if Label.isK i then w.tRate else ‖sig‖

private theorem tr_lb : ‖sig‖ ≤ tr w i := by
  unfold tr
  split
  · exact w.sig_le_tRate
  · exact le_rfl

theorem tr_le : tr w i ≤ w.tRate := by
  unfold tr
  split
  · exact le_rfl
  · exact w.sig_le_tRate

private theorem tr_lb' : ‖emissionTimescale‖⁻¹ ≤ tr w i := Time.le_sig.trans tr_lb

theorem tr_pos : 0 < tr w i := lt_of_lt_of_le (by tfast) tr_lb

private theorem tr_collar : Time.radius < (tr w i)⁻¹ :=
  lt_of_lt_of_le (by tfast) (inv_anti₀ tr_pos (tr_le.trans w.tRate_le))

private theorem tr_rise : (tr w i)⁻¹ < ‖Time.rise‖ :=
  lt_of_le_of_lt (inv_anti₀ (by tfast) tr_lb) (by tfast)

private theorem tr_rate (hb : GrateShape w b) (i) :
    TrigonometricField.Rate Frame.et (fun _ => tr w i) (TrigonometricField.tenv i (b i)) := by
  by_cases hi : b i = 0
  · simp only [hi, map_zero]
    exact .zero
  unfold tr
  rcases hb.k_or_d hi with hk | hd
  · rw [ite_eq_left hk]; exact hb.macro.t i
  · rw [ite_eq_right hd.not_isK]; exact hb.timeD i hd

theorem radius_pos : 0 < radius i := by unfold radius; split <;> tfast
theorem radius_lb : ‖rho‖⁻¹ ≤ radius i := by unfold radius; split <;> tfast
theorem radius_lt : radius i < ‖emissionTimescale‖ := by unfold radius; split <;> tfast

omit [Scale] in
theorem gain_nonneg : 0 ≤ gain.eval i :=
  Cost.eval_nonneg (show 0 ≤ gain from ⟨le_rfl, (Real.exp_pos _).le, (Real.exp_pos _).le⟩) i

theorem radius_mul (hi : Label.isK i ∨ Label.isD i) :
    tr w i * radius i ≤ gain.eval i := by
  rcases hi with h | h
  · rw [radius_k h, Cost.eval_k _ h]
    exact (mul_le_mul_of_nonneg_right (tr_le.trans w.tRate_le) (Real.exp_pos _).le).trans
      (by tfast)
  · rw [radius_d h, Cost.eval_d _ h, tr, ite_eq_right h.not_isK]
    tfast

/-- Core support fits strictly inside the frozen-model window. -/
theorem core_sub {z : 𝓡} (hi : Label.isK i ∨ Label.isD i)
    (h : ‖z‖ * ‖w.κ i‖ ≤ ‖B‖) : ‖z‖ < radius i := by
  rcases hi with k | d
  · rw [w.norm_κ_eq k.not_low, k.norm_k] at h
    rw [radius_k k]
    exact lt_of_le_of_lt ((le_div_iff₀ (by tfast)).mpr h) (by tfast)
  · rw [w.norm_κ_eq d.not_low, d.norm_k] at h
    rw [radius_d d]
    exact lt_of_le_of_lt ((le_div_iff₀ (by tfast)).mpr h) (by tfast)

variable {t z : 𝓡}

private theorem entry_ne {f : TrigonometricField slab} {p : 𝓡 × 𝓡} (h : f p ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact h rfl

theorem radius_contains (hb : GrateShape w b) (ht : t ∈ timeTile.dom)
    (hn : b i (t, z) ≠ 0) : ‖z‖ < radius i :=
  core_sub (hb.k_or_d (entry_ne hn)) (hb.macro.core _ (t, z) ⟨ht, trivial⟩ hn)

/-- Spatial width corresponding to speed-rate allowance `r`. -/
private def fwidth (r : ℝ) (i : Label) : ℝ :=
  r / max ‖Label.ω i‖ 1

private theorem width_ok {r : ℝ} (hr : 0 ≤ r) (i) :
    0 ≤ fwidth r i ∧ ‖Label.ω i‖ * fwidth r i ≤ r := by
  unfold fwidth
  constructor <;> trop

/-- Refined support bound: a radius available for differentiating in speeds. -/
def Thin (b : Skt) (r : ℝ) : Prop :=
  ∀ i t z, t ∈ timeTile.dom → b i (t, z) ≠ 0 → ‖z‖ ≤ fwidth r i

theorem thin (hb : GrateShape w b) : Thin b ‖B‖ := by
  intro i t z ht hn
  have h1 : 1 ≤ ‖Label.ω i‖ :=
    Label.le_norm_ω ((hb.k_or_d (entry_ne hn)).elim (·.not_low) (·.not_low))
  rw [fwidth, max_eq_left h1]
  exact (le_div_iff₀ (zero_lt_one.trans_le h1)).mpr ((mul_le_mul_of_nonneg_left
    (w.norm_ω_le_κ i) (norm_nonneg _)).trans (hb.macro.core i (t, z) ⟨ht, trivial⟩ hn))

theorem thinner (hb : GrateShape w b)
    (h : ∀ i, Label.isK i → ∀ x ∈ slab.dom, b i x ≠ 0 → ‖Frame.z x‖ ≤ ‖Bf‖ / ‖K‖) :
    Thin b ‖Bf‖ := by
  intro i t z ht hn
  rcases hb.k_or_d (entry_ne hn) with k | d
  · rw [fwidth, k.norm_ω, max_eq_left (by tfast)]
    exact h i k _ ⟨ht, trivial⟩ hn
  · rw [fwidth, d.norm_ω]
    exact (hb.widthD i d (t, z) ⟨ht, trivial⟩ hn).trans (by tfast)

/-! ## Cutoff, modulation, extension -/

private abbrev plane := fullTime.prod zTile

@[local simp] private theorem plane_dom : plane.dom = univ := by simp [plane]

/-- Time-modulated extension. To define the synthesis for arbitrary data in the packet
space we also include a spatial cutoff, irrelevant for well-shaped data. -/
private def wrap (i : Label) : TrigonometricField slab →L[𝓒] TrigonometricField plane :=
  Seeley.op.comp ((TrigonometricField.tenv i).comp
    (ContinuousLinearMap.mul 𝓒 _ (Rectification.cut emissionTimescale)))

private theorem wrap_def (f : TrigonometricField slab) : wrap i f = Seeley.op
    (TrigonometricField.tenv i (Rectification.cut emissionTimescale * f)) := rfl

private theorem tp : 0 < emissionTimescale := by tfast
private theorem capT : Rectification.Cuttable emissionTimescale := ⟨tp, by tfast⟩

private theorem wrap_eq (hb : GrateShape w b) :
    wrap i (b i) = Seeley.op (TrigonometricField.tenv i (b i)) := by
  have : Rectification.cut emissionTimescale * b i = b i := by
    apply TrigonometricField.ext
    rintro ⟨t, z⟩ hx
    by_cases hn : b i (t, z) = 0
    · rw [TrigonometricField.mul_apply, hn, mul_zero]
    · rw [TrigonometricField.mul_apply, capT.one hx
        ((radius_contains hb hx.1 hn).trans radius_lt), one_mul]
  rw [wrap_def, this]

variable {f g : TrigonometricField slab}

private theorem norm_wrap (i) (f) : ‖wrap i f‖ ≤ ‖f‖ := by
  rw [wrap_def]
  apply (Seeley.norm_op_le _).trans
  rw [TrigonometricField.norm_tenv]
  exact (norm_mul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) capT.size)

private theorem star_wrap (i) (f) : wrap (-i) (star f) = star (wrap i f) := by
  rw [wrap_def, wrap_def, ← Seeley.op_star]
  apply congrArg
  have e : Rectification.cut emissionTimescale * star f =
    star (Rectification.cut emissionTimescale * f) := by
    rw [star_mul', capT.real]
  rw [e, TrigonometricField.tenv_neg_star]

private theorem slice_zero
    (h : ∀ s ∈ timeTile.dom, f (s, z) = 0) : Seeley.op f (t, z) = 0 :=
  norm_le_zero_iff.mp (Seeley.bound_op f (show z ∈ zTile.dom from trivial)
    (fun s hs => norm_le_zero_iff.mpr (h s hs)) t)

private theorem wrap_far (hz : ‖emissionTimescale‖ < ‖z‖) : wrap i f (t, z) = 0 := by
  rw [wrap_def]
  refine slice_zero fun s hs => ?_
  have hx : (s, z) ∈ slab.dom := ⟨hs, trivial⟩
  rw [TrigonometricField.tenv_apply _ _ hx, TrigonometricField.mul_apply, capT.zero hx hz, zero_mul,
    mul_zero]

private theorem wrap_thin {r} (hs : Thin b r) (hz : fwidth r i < ‖z‖) :
    wrap i (b i) (t, z) = 0 := by
  rw [wrap_def]
  refine slice_zero fun s h => ?_
  rw [TrigonometricField.tenv_apply _ _
    (show (s, z) ∈ slab.dom from ⟨h, trivial⟩), TrigonometricField.mul_apply,
    show b i (s, z) = 0 from by_contra fun hn => hz.not_ge (hs i s z h hn),
    mul_zero, mul_zero]

private theorem wrap_agree (hb : GrateShape w b) (ht : t ∈ timeTile.dom) (z) :
    wrap i (b i) (t, z) = wave (Label.ω i * t) * b i (t, z) := by
  rw [wrap_eq hb, Seeley.op_agree _ tr_lb' tr_collar (tr_rate hb i) ht trivial]
  exact TrigonometricField.tenv_apply _ _ (show (t, z) ∈ slab.dom from ⟨ht, trivial⟩)

/-! ## Support and size of the extension -/

private theorem wrap_emissionTimescale_right
    (hn : wrap i f (t, z) ≠ 0) : t < 21 * emissionTimescale :=
  lt_of_not_ge fun h => hn (Seeley.op_zero_right _ h trivial)

private theorem wrap_time (hn : wrap i f (t, z) ≠ 0) : ‖t‖ ≤ ‖emissionTimescale‖ := by
  have h : Time.start - emissionTimescale < t := lt_of_not_ge fun he =>
    hn (Seeley.op_zero_left _ he trivial)
  have hh := col_step (Icc_subset_uIcc ⟨h.le, (wrap_emissionTimescale_right hn).le⟩)
  trop [hh, Time.norm_start]

private theorem wrap_early (ht : Early t)
    (h : ∀ s ∈ timeTile.dom, Early s → f (s, z) = 0) : wrap i f (t, z) = 0 := by
  rw [wrap_def]
  refine Seeley.op_early _ trivial (fun s hs he => ?_) ht
  rw [TrigonometricField.tenv_apply _ _
    (show (s, z) ∈ slab.dom from ⟨hs, trivial⟩), TrigonometricField.mul_apply,
    h s hs he, mul_zero, mul_zero]

private theorem deep22 (ht : Early t) : t < -(22 * emissionTimescale) := by
  apply lt_of_not_ge
  exact fun h => (show ¬Early
    (-(22 * emissionTimescale)) by exact_mod_cast Time.not_early_neg_nat 22) (ht.mono h)

private theorem left (h : t ≤ 0) : Early t ∨ t ∈ timeTile.dom :=
  (le_total t Time.start).imp early_start.mono (fun ht => Time.sub ⟨ht, h.trans Time.stop_pos.le⟩)

private theorem wrap_window (hb : GrateShape w b) (hw : GrateWindow b)
    (hn : wrap i (b i) (t, z) ≠ 0) : |t| ≤ 22 * emissionTimescale := by
  refine abs_le.mpr ⟨?_, (wrap_emissionTimescale_right hn).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) tp.le)⟩
  have zero s (hs : s ∈ timeTile.dom) (h : s < -(22 * emissionTimescale)) : b i (s, z) = 0 :=
    by_contra fun h' => h.not_ge (hw i (s, z) ⟨hs, trivial⟩ h')
  by_contra! h
  apply hn
  rcases left (h.le.trans (neg_nonpos.mpr (by tfast))) with he | ht
  · exact wrap_early he (fun s hs he' => zero s hs (deep22 he'))
  · rw [wrap_agree hb ht, zero t ht h, mul_zero]

private theorem wrap_era (hb : GrateShape .narrow b) (hi : Label.isK i) (he : Era t) :
    wrap i (b i) (t, z) = 0 := by
  have zero s (hs : s ∈ timeTile.dom) (h : Era s) : b i (s, z) = 0 :=
    hb.macro.zero_k_era hi ⟨hs, trivial⟩ h
  rcases left (he.upper.le.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) tp.le)) with h | h
  · refine wrap_early h (fun s hs he' => zero s hs (Era.of_le ((deep22 he').le.trans ?_)))
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) tp.le
  · rw [wrap_agree hb h, zero t h he, mul_zero]

variable {c : Cost}

theorem input_cost (hs : Packet.WOver b tWeight univ c) (i) : 0 ≤ c.eval i :=
  Cost.eval_nonneg (hs (0, 0) ⟨Time.zero_mem, trivial⟩ trivial).nonneg i

private theorem ramp_early (ht : Early t) : rampWeight t = 0 :=
  rampWeight_zero (by
    have h : Early (t + Time.rise) := ht.shift_le (by rw [add_sub_cancel_left]; tfast)
    exact le_sub_iff_add_le.mpr h.lt_neg.le)

private theorem wrap_size (hb : GrateShape w b) (hs : Packet.WOver b tWeight univ c) (i t z) :
    ‖wrap i (b i) (t, z)‖ ≤ (rampWeight t).eval i * c.eval i := by
  have plain : ‖wrap i (b i) (t, z)‖ ≤ c.eval i :=
    ((wrap i (b i)).norm_apply_le _).trans ((norm_wrap _ _).trans
      (TrigonometricField.norm_le fun x hx => (hs x hx trivial).plain i))
  by_cases hi : Label.charge i = 0
  · rw [Wt.neutral _ hi, one_mul]; exact plain
  rcases le_total 0 t with hp | hp
  · rw [rampWeight_one ((neg_nonpos.mpr tp.le).trans hp), Wt.one_eval, one_mul]; exact plain
  rcases left hp with he | ht
  · rw [wrap_early he, norm_zero]
    · exact mul_nonneg (Wt.nonneg_eval _ _) (input_cost hs i)
    · intro s h h'
      have hs' : ‖b i (s, z)‖ ≤ (rampWeight s).eval i * c.eval i :=
        hs _ ⟨h, trivial⟩ trivial i
      rw [Wt.charged _ hi, ramp_early h'] at hs'
      change _ ≤ 0 * _ at hs'
      exact norm_le_zero_iff.mp (hs'.trans_eq (zero_mul _))
  · rw [wrap_agree hb ht, norm_mul, norm_wave, one_mul]
    exact hs (t, z) ⟨ht, trivial⟩ trivial i

/-! ## Time rate -/

variable {r m : ℝ}

private theorem wrap_rate (hb : GrateShape w b) :
    TrigonometricField.Rate Frame.et (fun _ => tr w i) (wrap i (b i)) := by
  rw [wrap_eq hb]
  exact Seeley.rate_time_op _ tr_lb' tr_collar (tr_rate hb i)

private theorem wrap_jet (hb : GrateShape w b)
    (hm : ∀ t', ‖t' - t‖ < ‖Time.rise‖ → ∀ z, ‖wrap i (b i) (t', z)‖ ≤ m) (z) :
    JetBound {v | ‖v‖ ≤ (tr w i)⁻¹} (fun a => wrap i (b i) (a, z)) t m := by
  apply (TrigonometricField.rateAt_left_iff_cjet tr_pos (by simp)).mp
  have ok : fullTime.RateOK 1 (fun _ => tr w i) := by
    refine fullTime.rateOK_interval ordConnected_univ (x := 0)
      (y := emissionTimescale) trivial trivial tr_pos ?_
    rw [sub_zero, inv_le_comm₀ tr_pos (by tfast)]
    exact tr_lb'
  refine (wrap_rate hb).promote ok.left (by simp) fun s hs _ => ?_
  refine hm (t + s * 1) ?_ _
  simpa using hs.trans tr_rise

/-! ## Passing to speed -/

/-- Domain for speed profiles. First coordinate here is time;
use a full-line axis with the cap like space. -/
abbrev planeQ := zTile.prod qBand.tile

variable {a q : 𝓡}

theorem qmem (a) (hq : q ∈ qBand.dom) : (a, q) ∈ planeQ.dom := ⟨trivial, hq⟩

private def slice (i : Label) (f : TrigonometricField slab) (a z : 𝓡) := wrap i f (a, z)

private def raw (i : Label) (f : TrigonometricField slab) (p : 𝓡 × 𝓡) :=
  profile (Label.ω i) (slice i f p.1) p.2

private theorem regular_wrap (i f) : Regular (wrap i f) := by
  simpa only [plane_dom] using (wrap i f).reg

private theorem regular_slice (i f a) : Regular (slice i f a) :=
  (regular_wrap i f).after ((RegularOn.const a).prod RegularOn.id)

private theorem short (i f a) : Short (slice i f a) ‖emissionTimescale‖ := fun _ => wrap_far

private theorem whole_slice (i f a) : Whole (slice i f a) :=
  ⟨(regular_slice i f a).ni, _, short i f a⟩

private theorem raw_jet (i f) (hq : q ∈ qBand.dom) (a) :
    JetBound planeQ.cap (raw i f) (a, q) (‖K‖ * ‖emissionTimescale‖ * ‖f‖) := by
  refine (cjet_profile (ω := Label.ω i) (p := (a, q))
    (regular_wrap i f) (short i f) (norm_of_mem_qBand hq) (norm_nonneg _)
    Time.cap_pos.le qBand.radius_pos.le (by tfast) ?_ (M := ‖f‖) ?_).mono ?_
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Label.norm_ω_le i) (norm_nonneg _))
      qBand.radius_pos.le).trans (by tfast)
  · intro z
    have hz : 0 ∈ zTile.cap := mem_of_mem_nhds zTile.cap_mem
    exact (((wrap i f).jet (show (a, z) ∈ plane.dom by simp)).mono
      (norm_wrap _ _)).comp (f := fun y => (y, z))
      ((PositiveOrderJetBound.id hz le_rfl).prod (PositiveOrderJetBound.const z hz))
  · trop [Label.norm_ω_le i]

private theorem fits (i f) : planeQ.Fits (raw i f) :=
  ⟨(regular_profile (regular_wrap i f) (short i f)).mono (fun _ hp => qBand.ne hp.2),
    _, fun _ hp => raw_jet i f hp.2 _⟩

private def prismL (i : Label) : TrigonometricField slab →ₗ[𝓒] TrigonometricField planeQ where
  toFun f := TrigonometricField.of _ (fits i f)
  map_add' f g := by
    apply TrigonometricField.ext
    intro p hp
    rw [TrigonometricField.add_apply, TrigonometricField.of_apply _ _ hp,
      TrigonometricField.of_apply _ _ hp, TrigonometricField.of_apply _ _ hp]
    have e : slice i (f + g) p.1 = slice i f p.1 + slice i g p.1 := by
      unfold slice
      rw [map_add]
      rfl
    rw [raw, e, profile_add (whole_slice ..) (whole_slice ..)]
    rfl
  map_smul' d f := by
    apply TrigonometricField.ext
    intro p hp
    rw [TrigonometricField.smul_apply, TrigonometricField.of_apply _ _ hp,
      TrigonometricField.of_apply _ _ hp]
    have e : slice i (d • f) p.1 = d • slice i f p.1 := by
      unfold slice
      rw [map_smul]
      rfl
    rw [raw, e, profile_smul (whole_slice ..)]
    rfl

private theorem crude (i f) : ‖prismL i f‖ ≤ ‖K‖ * ‖emissionTimescale‖ * ‖f‖ := by
  refine TrigonometricField.norm_le ?_
  rintro ⟨a, q⟩ hp
  change ‖TrigonometricField.of _ (fits i f) _‖ ≤ _
  rw [TrigonometricField.of_apply _ _ hp]
  exact (raw_jet i f hp.2 a).norm

/-- Speed profile for this mode. -/
def prism (i : Label) : TrigonometricField slab →L[𝓒] TrigonometricField planeQ :=
  (prismL i).mkContinuous _ (crude i)

theorem prism_crude (i f) : ‖prism i f‖ ≤ ‖K‖ * ‖emissionTimescale‖ * ‖f‖ := crude i f

private theorem prism_raw (i f) {p} (hp : p ∈ planeQ.dom) :
    prism i f p = raw i f p := TrigonometricField.of_apply _ (fits i f) hp

private theorem prism_apply (i f) (hq : q ∈ qBand.dom) :
    prism i f (a, q) = profile (Label.ω i) (slice i f a) q :=
  prism_raw i f (qmem a hq)

theorem prism_star (i f) : prism (-i) (star f) = star (prism i f) := by
  apply TrigonometricField.ext
  rintro ⟨a, q⟩ hp
  have e : slice (-i) (star f) a = star (slice i f a) := by
    unfold slice
    rw [star_wrap]
    rfl
  rw [TrigonometricField.star_apply, prism_apply _ _ hp.2, prism_apply _ _ hp.2, map_neg, e,
    profile_star (whole_slice ..)]
  rfl

private theorem prism_witness (hq : q ∈ qBand.dom) (hn : prism i f (a, q) ≠ 0) :
    ∃ z, wrap i f (a, z) ≠ 0 := by
  by_contra! h
  exact hn (by rw [prism_apply _ _ hq, show slice i f a = 0 from funext h,
    profile_zero, Pi.zero_apply])

theorem prism_time (hq : q ∈ qBand.dom) (hn : prism i f (a, q) ≠ 0) :
    ‖a‖ ≤ ‖emissionTimescale‖ :=
  let ⟨_, h⟩ := prism_witness hq hn
  wrap_time h

theorem prism_early (hs : Packet.Silent b) (he : Early a) (hq : q ∈ qBand.dom) :
    prism i (b i) (a, q) = 0 := by
  by_contra hn
  obtain ⟨z, h⟩ := prism_witness hq hn
  exact h (wrap_early he (fun s hs' => hs i (s, z) ⟨hs', trivial⟩))

theorem prism_window (hb : GrateShape w b) (hw : GrateWindow b)
    (hq : q ∈ qBand.dom) (hn : prism i (b i) (a, q) ≠ 0) :
    |a| ≤ 22 * emissionTimescale :=
  let ⟨_, h⟩ := prism_witness hq hn
  wrap_window hb hw h

theorem prism_era (hb : GrateShape .narrow b) (hi : Label.isK i) (he : Era a)
    (hq : q ∈ qBand.dom) : prism i (b i) (a, q) = 0 := by
  by_contra hn
  obtain ⟨z, h⟩ := prism_witness hq hn
  exact h (wrap_era hb hi he)

/-! ## Bounds -/

theorem prism_local (hb : GrateShape w b) (ha : a ∈ timeTile.dom) (hq : q ∈ qBand.dom)
    (hm : ∀ z, ‖b i (a, z)‖ ≤ m) : ‖prism i (b i) (a, q)‖ ≤ ‖B‖ * m := by
  rw [prism_apply _ _ hq]
  obtain ⟨hw, hw'⟩ := width_ok (norm_nonneg B) i
  apply le_trans _ (mul_le_mul_of_nonneg_right hw' ((norm_nonneg _).trans (hm 0)))
  refine norm_profile_le (whole_slice ..) (fun _ => wrap_thin (thin hb)) hw ?_
    (norm_of_mem_qBand hq)
  intro z
  rw [slice, wrap_agree hb ha, norm_mul, norm_wave, one_mul]
  exact hm z

abbrev jetBox (w : Width) (i : Label) (r : ℝ) : Set (𝓡 × 𝓡) :=
  {v | ‖v‖ ≤ (tr w i)⁻¹} ×ˢ {v | ‖v‖ ≤ r⁻¹}

private theorem prism_jet_aux (hb : GrateShape w b)
    (hs : Thin b r) (hr : 1 ≤ r) (hr' : r ≤ ‖B‖)
    (hm : ∀ t', ‖t' - a‖ < ‖Time.rise‖ → ∀ z, ‖wrap i (b i) (t', z)‖ ≤ m)
    (hq : q ∈ qBand.dom) :
    JetBound (jetBox w i r) (prism i (b i)) (a, q) (‖B‖ * m) := by
  obtain ⟨hw, hw'⟩ := width_ok (zero_le_one.trans hr) i
  have hm0 := (wrap_jet hb hm 0).nonneg
  apply JetBound.congr (f := raw i (b i))
  · apply JetBound.mono _ (mul_le_mul_of_nonneg_right (hw'.trans hr') hm0)
    exact cjet_profile (regular_wrap i (b i)) (fun _ _ => wrap_thin hs)
      (norm_of_mem_qBand hq) hw (inv_nonneg.mpr tr_pos.le)
      (by trop [hr]) (by trop [hr]) (by trop [hr, hw']) (wrap_jet hb hm)
  · filter_upwards [planeQ.isOpen.mem_nhds (qmem a hq)] with p hp
    exact prism_raw _ _ hp

theorem prism_jet (hb : GrateShape w b) (i) (a) (hq : q ∈ qBand.dom) :
    JetBound (jetBox w i ‖B‖) (prism i (b i)) (a, q) (‖B‖ * ‖b i‖) :=
  prism_jet_aux hb (thin hb) (by tfast) le_rfl (fun _ _ _ =>
    ((wrap _ _).norm_apply_le _).trans (norm_wrap ..)) hq

theorem prism_norm (hb : GrateShape w b) (i) : ‖prism i (b i)‖ ≤ ‖B‖ * ‖b i‖ :=
  TrigonometricField.norm_le fun _ hp => (prism_jet hb i _ hp.2).norm

theorem prism_size (hb : GrateShape w b)
    (hs : Thin b r) (hr : 1 ≤ r) (hr' : r ≤ ‖B‖)
    {c} (hc : Packet.WOver b tWeight univ c) (i a) (hq : q ∈ qBand.dom) :
    JetBound (jetBox w i r) (prism i (b i)) (a, q) ((rampWeight a).eval i * (‖B‖ * c.eval i)) := by
  rw [mul_left_comm]
  refine prism_jet_aux hb hs hr hr' (fun t' ht z => ?_) hq
  rw [← rampWeight_eq ht]
  exact wrap_size hb hc i t' z

/-! ## Spectral localization -/

variable {w' : Width} {j : Label}

private theorem slice_smul (d : 𝓒)
    (h : ∀ s ∈ timeTile.dom, g (s, z) = d * f (s, z)) :
    Seeley.op g (t, z) = d * Seeley.op f (t, z) := by
  have e : Seeley.op (g - d • f) (t, z) = 0 := slice_zero fun s hs =>
    sub_eq_zero.mpr (h s hs)
  rw [map_sub, map_smul, TrigonometricField.sub_apply, sub_eq_zero] at e
  exact e

/-- A spectral bound in z (on demodulation about any of our carriers)
survives time extension. We only need qualitative rate here. -/
private theorem window_any (hb : GrateShape w b) (hr : 0 < r)
    (hz : TrigonometricField.Rate Frame.ez (fun _ => r) (TrigonometricField.zenv w' j (b i))) (a) :
    Window (slice i (b i) a) (w'.κ j) r where
  reg := regular_slice _ _ _
  exists_short := ⟨_, short ..⟩
  band := by
    have he : TrigonometricField.Rate Frame.ez (fun _ => r)
      (TrigonometricField.tenv i (TrigonometricField.zenv w' j (b i))) :=
      hz.modulate (.t i) (fun _ _ => by simpa using hr.le)
    obtain ⟨m', hm⟩ := Seeley.rate_op (ρ := fun _ => r) he
    refine ⟨m', fun z => ?_⟩
    have e : (fun s => wave (-w'.κ j * s) * wrap i (b i) (a, s)) =
        (fun s => Seeley.op (TrigonometricField.tenv i
          (TrigonometricField.zenv w' j (b i))) (a, s)) := by
      rw [wrap_eq hb, TrigonometricField.tenv_comm]
      funext s
      exact (slice_smul _ (fun a ha =>
        TrigonometricField.zenv_apply _ _ _ (show (a, s) ∈ slab.dom from ⟨ha, trivial⟩))).symm
    unfold slice
    rw [e]
    have h : (a, z) ∈ plane.dom := by simp
    apply JetBound.mono_set ((TrigonometricField.rateAt_right_iff_cjet hr h).mp (hm _ h))
    exact fun v hv => (le_div_iff₀ hr).mpr hv |>.trans_eq (one_div _)
  nonneg := hr.le

private theorem zmax (hb : GrateShape w b) (i) :
    TrigonometricField.Rate Frame.ez (fun _ => w.zMax) (TrigonometricField.zenv w i (b i)) :=
  TrigonometricField.Rate.mono (hb.macro.z i) (fun _ _ => (eRate_pos ..).le)
    (fun _ _ => (eRate_le_era ..).trans (eraRate_le ..))

theorem prism_detune (hb : GrateShape w b) (hr : 0 < r)
    (hz : TrigonometricField.Rate Frame.ez (fun _ => r) (TrigonometricField.zenv w' j (b i)))
    (hq : q ∈ qBand.dom) (hn : prism i (b i) (a, q) ≠ 0) :
    ‖w'.κ j * q - Label.ω i‖ ≤ r := by
  rw [prism_apply _ _ hq] at hn
  rw [← div_one ‖_‖, ← norm_of_mem_qBand hq, ← norm_div, sub_div,
    mul_div_cancel_right₀ _ (qBand.ne hq)]
  exact (window_any hb hr hz a).detune hn

private theorem plate (hb : GrateShape w b) (hd : Label.isD i) (hi : b i ≠ 0) :
    w.κ i = Label.k i ∧ Label.ω i = w.κ i * 2 := by
  have k : w.κ Label.plate = Label.k Label.plate := by
    cases w
    · rfl
    · exact (Width.k_clean TL.plate).symm
  rcases hb.modes i hi with h | rfl | rfl
  · exact (hd.not_isK h).elim
  · rw [k, Label.k_plate, Label.ω_plate, mul_comm 2]
    exact ⟨rfl, rfl⟩
  · rw [map_neg, map_neg, map_neg, k, Label.k_plate, Label.ω_plate, neg_mul, mul_comm 2]
    exact ⟨rfl, rfl⟩

theorem prism_ne (hn : prism i f (a, q) ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp at hn

/-- Detuning, including the strengthened era requirement. -/
theorem prism_pitch (hb : GrateShape w b) (hq : q ∈ qBand.dom)
    (hn : prism i (b i) (a, q) ≠ 0) :
    Detuning w i q ∧ ‖w.κ i * q - Label.ω i‖ ≤ eraRate w a := by
  have hi := prism_ne hn
  have hz := prism_detune hb w.zMax_pos (zmax hb i) hq hn
  rcases hb.k_or_d hi with k | d
  · refine ⟨⟨hz, fun _ => ?_, fun d => (k.not_isD d).elim⟩, ?_⟩
    · exact Width.closeK k (hz.trans (w.zMax_le.trans (by tfast)))
    · unfold eraRate
      split
      · next h =>
          obtain ⟨rfl, he⟩ := h
          exact (hn (prism_era hb k he hq)).elim
      · exact hz
  · obtain ⟨hκ, hω⟩ := plate hb d hi
    have hz' := prism_detune hb (by tfast) (hb.rateD i d) hq hn
    rw [Width.κ_narrow, ← hκ] at hz'
    refine ⟨⟨hz, fun k => (d.not_isK k).elim, fun _ => ?_⟩,
      hz'.trans (le_trans (by tfast) (eraRate_lower ..))⟩
    rw [hω, ← mul_sub, norm_mul, w.norm_κ_eq d.not_low, d.norm_k] at hz'
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by tfast)) hz'

private theorem cone (hb : GrateShape w b) (hi : b i ≠ 0) :
    w.zMax < ‖Label.ω i‖ ∧ ∃ c ∈ Icc (1 / 2) 1, ‖w.κ i - Label.ω i * c‖ < ‖Label.ω i‖ := by
  rcases hb.k_or_d hi with k | d
  · rw [k.norm_ω]
    refine ⟨w.zMax_le.trans_lt (by tfast), 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [mul_one]
    exact (w.norm_κ_sub_ω i).trans_lt (by tfast)
  · rw [d.norm_ω]
    refine ⟨w.zMax_le.trans_lt (by tfast), 1 / 2, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [(plate hb d hi).2, mul_assoc, show (2 : 𝓡) * (1 / 2) = 1 by norm_num,
      mul_one, sub_self, norm_zero]
    tfast

theorem prism_restore (hb : GrateShape w b) (hi : b i ≠ 0)
    (ha : a ∈ timeTile.dom) (z) :
    intervalIntegral (1 / 2) 4 (fun q => wave (Label.ω i / q * z) * prism i (b i) (a, q)) =
      wave (Label.ω i * a) * b i (a, z) := by
  obtain ⟨hz, c, hc, h⟩ := cone hb hi
  rw [← wrap_agree hb ha]
  refine Eq.trans ?_ ((window_any hb w.zMax_pos (zmax hb i) a).restore hz hc h z)
  apply intervalIntegral_congr
  rw [uIcc_of_le (by norm_num)]
  intro q hq
  dsimp only
  rw [prism_apply _ _ (qBand.Icc_dom hq)]

end HarmonicTransfer.GratingSpectrum

end

end OAI.MathematicalPhysics.NavierStokes
