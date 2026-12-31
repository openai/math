module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsCalendarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# First arrival of light

Statements for
* Lemma "Two contributions to one arrival"
* Theorem "Angular laws", and the threshold for distance-power weighting (Ao2)
* Proposition "Centered angular deviations"
* Year-rules and arrival readings for "Simultaneous prescription" and
  "Two random exponents"

These are phrased for data (`Trace`) of possible measurements.
See `ArrivalLaw` for the top-level statement. See `Obs.Calendar.Defs`
for conventions on years, clocks and scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology Asymptotics

/-! ## Detectors and depth -/

/-- The angle sphere (carrier of `sph 2`). -/
abbrev Angle := {x : V (2 + 1) // x ⬝ᵥ x = 1}

/-- Angular error measured by the integral of the norm (essential supremum
at infinity). This definition also fixes the convention for readouts that
are not strongly measurable. The limit laws only need readouts that are
eventually measurable. -/
def angularLp (r : Angle → ℝ) (m : ENNReal) (μ : Measure Angle) : ENNReal :=
  if m = 0 then 0 else if m = ⊤ then eLpNormEssSup r μ else eLpNorm' r m.toReal μ

lemma angularLp_eq {r : Angle → ℝ} {μ} (m) (hr : AEStronglyMeasurable r μ) :
    angularLp r m μ = eLpNorm r m μ := by
  rw [eLpNorm, ite_eq_left hr]
  rfl

lemma angularLp_sub_comm (f g : Angle → ℝ) (m μ) :
    angularLp (f - g) m μ = angularLp (g - f) m μ := by
  simp only [angularLp, eLpNormEssSup, eLpNorm', Pi.sub_apply, enorm_sub_rev]

/-- Spherical shell of radii one and two. -/
def shell : Set (V 3) := rad ⁻¹' Icc 1 2

/-- Normalized round area via solid angles. Sample uniformly in a Euclidean
spherical shell, then radially project onto the unit sphere. -/
def area : Measure Angle :=
  (volume shell)⁻¹ • (((volume.restrict shell).map dir).comap Subtype.val)

lemma Angle.unit (θ : Angle) : rad θ.val = 1 := rad_eq_one.mpr θ.property

lemma Angle.compact : IsCompact {x : V (2 + 1) | x ⬝ᵥ x = 1} := by
  simp_rw [← rad_eq_one]
  exact isCompact_rad_eq _

lemma Angle.compactSpace : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp compact

lemma shell_compact : IsCompact shell :=
  (isCompact_rad_le 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) fun _ hx => hx.2

lemma shell_ne {x : V 3} (hx : x ∈ shell) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.1)

lemma shell_pos : 0 < volume shell := by
  have ne : Set.Nonempty (rad ⁻¹' Ioo 1 2 : Set (V 3)) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V 3)
    refine ⟨(3 / 2 : ℝ) • dir x, ?_⟩
    rw [mem_preimage, rad_smul, rad_dir hx]
    constructor <;> norm_num
  exact lt_of_lt_of_le ((isOpen_Ioo.preimage continuous_rad).measure_pos volume ne)
    (measure_mono (preimage_mono Ioo_subset_Icc_self))

lemma Angle.meas : MeasurableEmbedding (Subtype.val : Angle → V 3) :=
  MeasurableEmbedding.subtype_coe compact.isClosed.measurableSet

lemma measurable_dir : Measurable (dir : V 3 → V 3) :=
  continuous_rad.measurable.inv.smul measurable_id

/-- Solid cone section associated to an angular detector. -/
def sector (A : Set Angle) : Set (V 3) :=
  shell ∩ dir ⁻¹' (Subtype.val '' A)

lemma sector_meas {A : Set Angle} (hA : MeasurableSet A) : MeasurableSet (sector A) :=
  shell_compact.isClosed.measurableSet.inter
    (measurable_dir (Angle.meas.measurableSet_image' hA))

lemma area_apply {A : Set Angle} (hA : MeasurableSet A) :
    area A = (volume shell)⁻¹ * volume (sector A) := by
  have h := Angle.meas.measurableSet_image' hA
  rw [area, Measure.smul_apply, Angle.meas.comap_apply, Measure.map_apply measurable_dir h,
    Measure.restrict_apply (measurable_dir h), inter_comm]
  rfl

instance : IsProbabilityMeasure area where
  measure_univ := by
    have all : sector univ = shell :=
      inter_eq_self_of_subset_left fun x hx =>
        ⟨⟨dir x, rad_eq_one.mp (rad_dir (shell_ne hx))⟩, trivial, rfl⟩
    rw [area_apply MeasurableSet.univ, all]
    exact ENNReal.inv_mul_cancel shell_pos.ne' shell_compact.measure_lt_top.ne

namespace Dials

def fast (w : Dials) := w.beta - w.slow

/-- The threshold for powers `σ > -2`. -/
def threshold (w : Dials) (σ : ℝ) : ℝ :=
  (if -1 ≤ σ then w.beta + σ * w.slow else (2 + σ) * w.fast) / w.chi

end Dials

namespace Readings

def separation (scar θ : Angle) : ℝ := arccos (θ.val ⬝ᵥ scar.val)

def weight (scar : Angle) (σ : ℝ) (θ : Angle) := separation scar θ ^ σ

def pickup (scar : Angle) (σ : ℝ) : Measure Angle :=
  area.withDensity fun θ => ENNReal.ofReal (weight scar σ θ)

/-- Weight by a power of angular distance, then normalize. -/
def weighted (scar : Angle) (σ : ℝ) : Measure Angle :=
  (pickup scar σ univ)⁻¹ • pickup scar σ

/-- Comparable near the scar (for finite measures). -/
def Like (scar : Angle) (μ ν : Measure Angle) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 scar, ∀ A, MeasurableSet A → A ⊆ U →
    μ.real A ≤ C * ν.real A ∧ ν.real A ≤ C * μ.real A

/-- Choice of detector and its threshold. -/
structure Detector (w : Dials) (scar : Angle) (μ : Measure Angle) (q : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  kind : ∃ σ > -2, q = w.threshold σ ∧ Like scar μ (pickup scar σ)

/-- Sink-depth tail. Depth is counted in strides of length `w.T`. -/
def deep (depth : Angle → ℕ∞) (n : ℕ) : Set Angle := {θ | (n : ℕ∞) < depth θ}

end Readings

open Readings

/-- Ao2.4: the creasing of round area by sink dynamics. `B n` is
minus log angular determinant along the actual sink orbit (or
another proxy differing by bounded amounts, provided increments
still converge). -/
structure Crease (w : Dials) (depth : Angle → ℕ∞) (B : ℕ → ℝ) : Prop where
  step : Tendsto (fun n => B (n+1) - B n) atTop (𝓝 (w.beta * w.T))
  tail : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, exp (B n) * area.real (deep depth n) ∈ Icc c C

/-- Sharp area and radius exponents for depth. Also: inner ball and a
linear-in-radius estimate in small caps, for singular detectors.
The `dist` here uses the ambient sup norm. -/
structure DepthLaw (w : Dials) (scar : Angle) (depth : Angle → ℕ∞) : Prop where
  top_iff (θ) : depth θ = ⊤ ↔ θ = scar
  closed : ∀ᶠ n in atTop, IsClosed (deep depth n)
  creased : ∃ B, Crease w depth B
  radius : ∀ b > -(w.slow * w.T), ∀ᶠ n in atTop,
    ∀ θ ∈ deep depth n, dist θ scar ≤ exp (n * b)
  inner : ∀ b < -(w.fast * w.T), ∀ᶠ n : ℕ in atTop,
    Metric.closedBall scar (exp (n * b)) ⊆ deep depth n
  slice : ∀ b > -(w.fast * w.T), ∀ᶠ n in atTop, ∀ r : ℝ, 0 < r →
    area.real (deep depth n ∩ Metric.closedBall scar r) ≤ exp (n * b) * r

/-! ## Readings -/

namespace Readings

/-- Channel index `(emitter, kind)`: emitter false (null) or true (timelike),
kind false (arrival gap) or true (frequency). -/
abbrev Channel := Bool × Bool

abbrev Readout := Channel → ℝ

end Readings

/-- Possible Y readings. -/
def Trace.Y (tr : Trace) (c : Channel) (s : ℝ) : Set ℝ :=
  if c.2 then (fun f => log (f / s)) '' (tr.freq c.1 s) else {-log (tr.gap c.1 s)}

/-- A reading, with a choice of first signal if needed. -/
def Trace.ReadsY (tr : Trace) (c : Channel) (y : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] 0, y s ∈ tr.Y c s

namespace Readings

/-- Readings with measurable choices in angle (completion suffices). -/
def Surveys (sky : Angle → Trace) (μ : Measure Angle) (y : ℝ → Angle → Readout) : Prop :=
  ∀ᶠ s in 𝓝[>] 0, AEMeasurable (y s) μ ∧ ∀ θ c, y s θ c ∈ (sky θ).Y c s

/-- X reading: normalize Y on the fine scale. -/
def fine (y : ℝ → ℝ) (s : ℝ) := y s / typical s

/-! ## The ordinary profile and its calendar -/

/-- Explicit source proxy. Detuning is held at the prescribed value
for each cycle. -/
def Z (c : Calendar) (scr : Script) (b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..b, (2 / c.P) * √(c.detune scr (c.cycle t))

/-- The ordinary proxy `Z(A)`. -/
def baseline (f : Firmware) (scr : Script) (w : Dials) (s : ℝ) : ℝ :=
  Z w.cal scr (A f.d s)

/-- We state the year-rule for any calendar depth function agreeing
with `A` up to `O(coarse)`. Thus the statement works also for
the actual emission year on either emitter (even with fixed time shift).

At the beginning (`startTime`) of year `l` the relation specializes
to a checkpoint at a single prescribed mark.
-/
def YearRule (f : Firmware) (scr : Script) (w : Dials) (x : ℝ → ℝ) : Prop :=
  ∀ b, (b - A f.d) =O[𝓝[>] 0] coarse → ∃ C, ∀ᶠ s in 𝓝[>] 0,
    let l := w.cal.year (b s)
    let p := f.C * scr.b l
    let q := f.C * scr.b (l + 1)
    let e := C / √(l : ℝ)
    x s ∈ Icc (min p q - e) (max p q + e) ∧
      (b s = w.cal.startTime l → |x s - p| ≤ e)

/-- Limits and tails on the typical scale.
The equivalence `sync` across all ordinary readings also specifies
the **joint** cluster sets (diagonal in any finite collection; see
also `Statistics.lp_sync`). -/
structure VReading (f : Firmware) (scr : Script) (w : Dials) (x : ℝ → ℝ) : Prop where
  year : YearRule f scr w x
  liminf_eq : liminf x (𝓝[>] 0) = f.vLo scr
  limsup_eq : limsup x (𝓝[>] 0) = f.vHi scr
  cluster (v) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧ Tendsto (x ∘ u) atTop (𝓝 v))
    ↔ v ∈ Icc (f.vLo scr) (f.vHi scr)
  sync (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[>] 0)) (v) :
    Tendsto (x ∘ u) atTop (𝓝 v) ↔ Tendsto (fine (baseline f scr w) ∘ u) atTop (𝓝 v)
  offsets (D) : f.VOffsets scr D →
    (fun s : ℝ => f.vLo scr - ⨅ r : Ioc 0 s, x r) ~[𝓝[>] 0] (fun s => D ⌊1 / s⌋₊)

/-- Conclusions for readings at ordinary receivers and their analogues
(subcritical moments, means). -/
structure TypicalLaw (f : Firmware) (scr : Script) (w : Dials) (y : ℝ → ℝ) : Prop where
  estimate : (y - baseline f scr w) =O[𝓝[>] 0] coarse
  normalized : VReading f scr w (fine y)

structure BaselineLaw (f : Firmware) (scr : Script) (w : Dials) : Prop where
  size : baseline f scr w =Θ[𝓝[>] 0] typical
  pos : ∀ᶠ s in 𝓝[>] 0, 0 < baseline f scr w s
  endpoints : f.C ≤ f.vLo scr ∧ f.vLo scr ≤ f.vHi scr ∧ f.vHi scr ≤ 3 * f.C
  proxy : VReading f scr w (fine (baseline f scr w))

/-! ## Statistics -/

/-- LDP with rate `q * x` on diagonal vectors of value `x ∈ D`; infinity
elsewhere. Speed `R s` (usually `s ↓ 0`). The log-probability bounds are given
as exponential inequalities with any real test threshold strictly on
the appropriate side of the rate infimum. -/
structure Deviations (μ : Measure Angle) (q : ℝ) (D : Set ℝ)
    (R : ℝ → ℝ) (z : ℝ → Angle → Readout) (l : Filter ℝ := 𝓝[>] 0) : Prop where
  good (a : ℝ) : IsCompact ((fun x (_ : Channel) => x) '' {x | x ∈ D ∧ q * x ≤ a})
  upper (C : Set Readout) (hC : IsClosed C) (r : ℝ)
      (hr : ∀ x ∈ D, (fun _ => x) ∈ C → r < q * x) :
    ∀ᶠ s in l, μ.real ((z s) ⁻¹' C) ≤ exp (R s * -r)
  lower (U : Set Readout) (hU : IsOpen U) (r : ℝ)
      (hr : ∃ x ∈ D, (fun _ => x) ∈ U ∧ q * x < r) :
    ∀ᶠ s in l, exp (R s * -r) ≤ μ.real ((z s) ⁻¹' U)

def tilt (p : Readout) (y : ℝ → Angle → Readout) (s : ℝ) (θ : Angle) : ℝ :=
  exp (∑ i, p i * y s θ i)

def mass (μ : Measure Angle) (p : Readout) (y : ℝ → Angle → Readout) (s : ℝ) : ℝ :=
  ∫ θ, tilt p y s θ ∂μ

/-- Lower quantile at cumulative probability `p`. -/
def quantile (μ : Measure Angle) (x : Angle → ℝ) (p : ℝ) : ℝ :=
  sInf {t | p ≤ μ.real {θ | x θ ≤ t}}

/-- A scale intermediate between noise and speed. -/
structure Midscale (R : ℝ → ℝ) : Prop where
  pos : ∀ᶠ s in 𝓝[>] 0, 0 < R s
  above : noise =o[𝓝[>] 0] R
  below : R =o[𝓝[>] 0] speed

/-- Centered deviations, norm and quantile for a fixed reference
ordinary angle. -/
structure CenteredLaw (μ : Measure Angle) (q : ℝ)
    (y : ℝ → Angle → Readout) (η : Angle) : Prop where
  deviations (R) : Midscale R →
    Deviations μ q (Ici 0) R (fun s θ i => (y s θ i - y s η i) / R s)
  lp (i) (m : ENNReal) (hm : m ∈ Ico 1 ⊤) :
    (fun s => (angularLp (fun θ => y s θ i / typical s - y s η i / typical s) m μ).toReal)
      =O[𝓝[>] 0] (fun s => noise s / typical s)
  quant (i) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun s => quantile μ (fun θ => y s θ i / typical s)
      (1 - exp (-c * typical s)) - y s η i / typical s)
      (𝓝[>] 0) (𝓝 (c / q))

/-- Angular statistics. The concentration is stated as normalized
tilted mass tending to zero off any open neighborhood of the scar
(weak convergence to the point mass there).

`lp_sync` classifies all cluster values in finite Lᵐ, by reducing
convergence along any sequence to that of a single proxy
(`fine (baseline ...)`, whose cluster interval is specified in
`BaselineLaw`). The limit functions are constants modulo a.e.
equality. -/
structure Statistics (f : Firmware) (scr : Script) (w : Dials) (scar : Angle)
    (μ : Measure Angle) (q : ℝ) (y : ℝ → Angle → Readout) : Prop where
  deviations : Deviations μ q (Icc 0 (w.k f)) speed (fun s θ i => y s θ i / speed s)
  mass_pos (p) : ∀ᶠ s in 𝓝[>] 0, 0 < mass μ p y s
  pressure (p) : Tendsto (fun s => log (mass μ p y s) / speed s)
    (𝓝[>] 0) (𝓝 (w.k f * max 0 ((∑ i, p i) - q)))
  concentration (p : Readout) (hp : q < ∑ i, p i) (U) (hU : IsOpen U) (h : scar ∈ U) :
    Tendsto (fun s => (∫ θ in Uᶜ, tilt p y s θ ∂μ) / mass μ p y s)
      (𝓝[>] 0) (𝓝 0)
  subcritical (p : Readout) (hp : ∑ i, p i < q) (hp₀ : ∑ i, p i ≠ 0) :
    TypicalLaw f scr w (fun s => log (mass μ p y s) / ∑ i, p i)
  mean (i) : TypicalLaw f scr w (fun s => ∫ θ, y s θ i ∂μ)
  centered (η) (h : η ≠ scar) : CenteredLaw μ q y η
  memLp : ∀ᶠ s in 𝓝[>] 0, ∀ i m, MemLp (fun θ => y s θ i) m μ
  lp_sync (i) (m) (hm : m ∈ Ico 1 ⊤) (g) (hg : MemLp g m μ)
      (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[>] 0)) :
    Tendsto (fun n => angularLp (fun θ => y (u n) θ i / typical (u n) - g θ) m μ)
      atTop (𝓝 0) ↔
    ∃ v, Tendsto (fine (baseline f scr w) ∘ u) atTop (𝓝 v) ∧ (∀ᵐ θ ∂μ, g θ = v)
  fixed_quant (i) (p) (hp : p ∈ Ioo 0 1) :
    let x := fun s => quantile μ (fun θ => y s θ i / typical s) p
    VReading f scr w x ∧ ∀ η, η ≠ scar →
      (fun s => x s - y s η i / typical s) =O[𝓝[>] 0] (fun s => noise s / typical s)
  sharp (p : Readout) (hp : ∑ i, p i < q) (η) (h : η ≠ scar) (j : Channel) :
    (fun s => log (mass μ p y s) - (∑ i, p i) * y s η j) =O[𝓝[>] 0] noise

/-! ## Transit -/

/-- Two transit estimates, both independent of emitter and channel:
the sharp profile (`a` the time on emitter zero) and a coarser one
using the explicit `Z`. Gains are specified at stride seams (rather
than interpolated), so we round down to those times. The gain increments
per stride and the slopes of Z are bounded so this convention
accounts for at most bounded errors. -/
def TransitAt (f : Firmware) (scr : Script) (w : Dials)
    (a : ℝ → ℝ) (U W : ℕ → ℝ) (depth : ℕ∞) (tr : Trace) (C s : ℝ) : Prop :=
  ∀ i, ∀ y ∈ tr.Y i s,
    let n := clip depth ⌊A f.d s / w.T⌋₊
    |y - profile U W depth ⌊a s / w.T⌋₊| ≤ C * noise s ∧
    |y - (baseline f scr w s + W n - Z w.cal scr (n * w.T))| ≤ C * coarse s

/-- The profile and depth laws. -/
structure Passage (f : Firmware) (scr : Script) (w : Dials)
    (scar : Angle) (τ : Bool → ℝ → ℝ)
    (sky : Angle → Trace) (observers : Angle → Set Trace)
    (U W : ℕ → ℝ) (depth : Angle → ℕ∞) : Prop where
  gains : w.Gains scr U W
  src_limit : Tendsto (fun n => U (n + 1) - U n) atTop (𝓝 0)
  cost : DepthLaw w scar depth
  sky_transit : ∃ C, ∀ᶠ s in 𝓝[>] 0, ∀ θ,
    TransitAt f scr w (τ false) U W (depth θ) (sky θ) C s
  watch_transit : ∀ θ, ∀ tr ∈ observers θ, ∃ C,
    ∀ᶠ s in 𝓝[>] 0, TransitAt f scr w (τ false) U W (depth θ) tr C s

/-! ## Top level -/

/-- Fixed-receiver conclusions. Power laws are stated as logarithmic
equivalents: with exponent `k` for the readings, the gap is `s^(k+o(1))`
and the frequency ratio is `s^(1-k+o(1))`. -/
structure FixedLaw (f : Firmware) (scr : Script) (w : Dials)
    (scar θ : Angle) (tr : Trace) : Prop where
  valid : ∀ᶠ s in 𝓝[>] 0, tr.ValidAt s
  ends : tr.Ends
  redshift : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] 0, ∀ r ∈ tr.freq i s, r < ε
  exceptional (i y) : θ = scar → tr.ReadsY i y →
    Tendsto (fun s => y s / speed s) (𝓝[>] 0) (𝓝 (w.k f))
  ordinary (i y) : θ ≠ scar → tr.ReadsY i y →
    Tendsto (fun s => y s / speed s) (𝓝[>] 0) (𝓝 0) ∧ TypicalLaw f scr w y

end Readings

/-- First arrival laws. Two thresholds for two detectors recover
`slow/chi` and `(beta-slow)/chi` by the formulas for `q` and `q2`.
Use `detector_area` and `detector_weighted` for the normalized
detectors themselves; statistics also hold for locally comparable detectors.
For joint cluster conclusions see the synchronization statements of
`VReading` and `Statistics` along arbitrary sequences at zero. -/
structure ArrivalLaw (f : Firmware) (scr : Script) (w : Dials)
    (scar : Angle) (τ : Bool → ℝ → ℝ)
    (sky : Angle → Trace) (observers : Angle → Set Trace) : Prop where
  valid : w.Valid f
  clocks : Twin f.d τ
  baseline_law : BaselineLaw f scr w
  typical_scale : Midscale typical
  passage : ∃ U W depth, Passage f scr w scar τ sky observers U W depth
  sky_valid : ∀ᶠ s in 𝓝[>] 0, ∀ θ, (sky θ).ValidAt s
  sky_ends : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] 0, ∀ θ, (sky θ).gap i s < ε
  sky_redshift : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] 0, ∀ θ, ∀ r ∈ (sky θ).freq i s, r < ε
  measured : ∀ i, ∀ᶠ s in 𝓝[>] 0, Measurable (fun θ => (sky θ).gap i s) ∧
    ∃ f : Angle → ℝ, Measurable f ∧ ∀ θ, f θ ∈ (sky θ).freq i s
  fixed_sky (θ) : FixedLaw f scr w scar θ (sky θ)
  fixed_observer (θ tr) : tr ∈ observers θ → FixedLaw f scr w scar θ tr
  scar_null : area {scar} = 0
  surveys : ∃ y, ∀ μ, Surveys sky μ y
  statistics (μ q y) : Detector w scar μ q → Surveys sky μ y →
    Statistics f scr w scar μ q y

class ArrivalAPI : Prop where
  together {f : Firmware} {scr} {w : Dials} {U W τ scar depth sky observers} :
    f.Valid → f.Allows scr → w.Valid f → w.Gains scr U W →
    Twin f.d τ → DepthLaw w scar depth →
    FlightData w.T τ U W depth sky observers →
    ArrivalLaw f scr w scar τ sky observers ∧ Passage f scr w scar τ sky observers U W depth
  relabel {w star depth} {L : Angle → Angle} {scar} :
    DepthLaw w star depth → Function.Bijective L →
    (∃ K : ℝ, 0 < K ∧ ∀ θ η,
      dist (L θ) (L η) ≤ K * dist θ η ∧ dist θ η ≤ K * dist (L θ) (L η)) →
    L scar = star → DepthLaw w scar (depth ∘ L)

lemma ArrivalAPI.law [ArrivalAPI]
    {f : Firmware} {scr} {w : Dials} {U W τ scar depth sky observers} :
    f.Valid → f.Allows scr → w.Valid f → w.Gains scr U W →
    Twin f.d τ → DepthLaw w scar depth →
    FlightData w.T τ U W depth sky observers →
    ArrivalLaw f scr w scar τ sky observers :=
  fun a b c d e g h => (ArrivalAPI.together a b c d e g h).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
