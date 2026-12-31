module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendarAsymptotics
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Script
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Calendar and clocks for observables

* Constants and offsets for the limiting and programmable readings
  (end of the section *Tidal focusing and the first arrival of light*).
* Abstract arrival-time gap and frequency data from a pair of emitters to
  one receiver.

Our firmware uses a period in units of log two. The coefficient relating
the year and the fine log-clock variable differs too: we are using
1/16 instead of 1/10 (see the calendar definition), and our `bY` is in
units of 256.

Throughout, emitter indices: `false` null, `true` timelike.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

namespace Obs

/-- A computable bound used to change indices (year ↦ reciprocal parameter). -/
public def overhead (n : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ (n ^ 2)))

public lemma overhead_eq (n) : overhead n = 2 ^ (2 ^ (2 ^ (n ^ 2))) := by
  rfl

end Obs

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology Asymptotics

namespace Firmware

variable (f : Firmware)

def period : ℝ := f.P * log 2

def gamma : ℝ := 16 * (f.bY : ℝ) * log 2

def d : ℝ := 2 - f.κ

/-- C-star. -/
def C : ℝ := 2 * √f.gamma / (f.period * f.d)

def j (a : ℝ) : ℝ := (1 - (1 - a) * f.κ) / f.d

def J (s : Script) : ℝ := f.j s.lim

def vLo (s : Script) : ℝ := f.C * liminf (fun i => (s.b i : ℝ)) atTop

def vHi (s : Script) : ℝ := f.C * limsup (fun i => (s.b i : ℝ)) atTop

/-- Tail proxies for vLo. -/
def vTail (s : Script) (n : ℕ) : ℝ := f.C * ⨅ i : Ici n, (s.b i : ℝ)

structure Timed (c : Calendar) : Prop where
  period : c.P = f.period
  b : c.b = f.bY
  slip : ∀ᶠ y in atTop, c.slip y ≤ y ^ 2
  runs : c.Runs

variable {f}

lemma Valid.period_pos (h : f.Valid) : 0 < f.period :=
  mul_pos (Nat.cast_pos.mpr h.P_pos) (log_pos (by norm_num))

lemma Valid.gamma_pos (h : f.Valid) : 0 < f.gamma :=
  mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr h.bY_pos)) (log_pos (by norm_num))

lemma Valid.d_pos (h : f.Valid) : 0 < f.d := by
  apply sub_pos.mpr
  exact_mod_cast h.κ_lt_two

lemma Valid.C_pos (h : f.Valid) : 0 < f.C :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr h.gamma_pos))
    (mul_pos h.period_pos h.d_pos)

end Firmware

namespace Obs

/-- Sufficient slowness for a target error sequence. -/
structure SlowOffset (D : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < D n
  anti : Antitone D
  room : (fun n : ℕ => (√(n : ℝ))⁻¹) =o[atTop] D
  slow : D ∘ overhead ~[atTop] D

end Obs

namespace Firmware

/-- Offsets for Jacobi readings. -/
structure JOffsets (f : Firmware) (s : Script) (D : ℕ → ℝ) : Prop where
  slow : Obs.SlowOffset D
  equiv : (fun n => f.J s - f.j (s.a n)) ~[atTop] D

/-- Offsets for ordinary arrival readings (liminf). -/
structure VOffsets (f : Firmware) (s : Script) (D : ℕ → ℝ) : Prop where
  slow : Obs.SlowOffset D
  equiv : (fun n => f.vLo s - f.vTail s n) ~[atTop] D

end Firmware

namespace Obs

/-- A finite-time Jacobi exponent with the offset law for slow tails. -/
structure JReading (f : Firmware) (s : Script) (j : ℝ → ℝ) : Prop where
  tends : Tendsto j (𝓝[>] 0) (𝓝 (f.J s))
  offsets (D) : f.JOffsets s D →
    (fun r => f.J s - j r) ~[𝓝[>] 0] (fun r => D ⌊1 / r⌋₊)

/-- Parameters for arrival laws.
`T` here is a **stride duration** (a multiple of the period),
not the manuscript's large deviation speed. -/
structure Dials where
  cal : Calendar
  T : ℝ
  /-- Frequency growth rate at sink. -/
  chi : ℝ
  /-- Area contraction rate at sink. -/
  beta : ℝ
  /-- Smaller angular contraction rate at sink. -/
  slow : ℝ
  -- For the readings with a distinguished generator, retain
  -- the common limiting station as well (both chambers); see
  -- `Obs.Headline` for the geometry.
  iModel : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  eModel : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  graph : ℝ × (Fin 3 → ℝ) → ℝ
  src : Fin 3 → ℝ
  sink : Fin 3 → ℝ

namespace Dials

variable (w : Dials)

/-- Power law exponent at the scar. -/
def k (f : Firmware) : ℝ := w.chi / f.d

/-- Moment threshold. -/
def q : ℝ := w.beta / w.chi

/-- Moment threshold under squared-distance weighting. -/
def q2 : ℝ := w.q + 2 * w.slow / w.chi

structure Valid (f : Firmware) : Prop where
  timed : f.Timed w.cal
  T_pos : 0 < w.T
  slow_pos : 0 < w.slow
  rates : w.slow ≤ w.beta - w.slow
  beta_lt : w.beta < w.chi
  chi_lt : w.chi < f.d

variable {w} {f : Firmware}

lemma Valid.beta_pos (h : w.Valid f) : 0 < w.beta :=
  h.slow_pos.trans (sub_pos.mp (h.slow_pos.trans_le h.rates))

lemma Valid.chi_pos (h : w.Valid f) : 0 < w.chi := h.beta_pos.trans h.beta_lt

lemma Valid.q_range (h : w.Valid f) : w.q ∈ Ioo 0 1 :=
  ⟨div_pos h.beta_pos h.chi_pos, (div_lt_one h.chi_pos).mpr h.beta_lt⟩

lemma Valid.k_range (h : w.Valid f) : w.k f ∈ Ioo 0 1 :=
  have p := h.chi_pos.trans h.chi_lt
  ⟨div_pos h.chi_pos p, (div_lt_one p).mpr h.chi_lt⟩

end Dials

/-! ## Scales -/

/-- Large deviation speed. -/
def speed (s : ℝ) : ℝ := -log s

/-- log log of the speed. -/
def ell (s : ℝ) : ℝ := log (log (speed s))

/-- The depth inferred from the speed. -/
def A (d s : ℝ) : ℝ := speed s / d

/-- Typical arrival scale, to be divided out for normalized readings X. -/
def typical (s : ℝ) : ℝ := speed s / √(ell s)

/-- Sharp error. -/
def noise (s : ℝ) : ℝ := log (2 + ell s)

/-- Coarser error. -/
def coarse (s : ℝ) : ℝ := speed s / ell s

lemma tendsto_speed : Tendsto speed (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

lemma tendsto_ell : Tendsto ell (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_speed)

/-- Reciprocal log log error as a function of seam index. -/
def rr (n : ℕ) : ℝ := 1 / max (log (log n)) 1

def totErr (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range n, rr k

/-- Error in a signal gain as a function of seam index. -/
def sigNoise (n : ℕ) : ℝ := log (2 + max (log (log n)) 1)

lemma rr_pos (n) : 0 < rr n :=
  one_div_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))

lemma sigNoise_pos (n) : 0 < sigNoise n :=
  log_pos (by linarith [le_max_right (log (log n)) 1])

/-! ## Parametrizing an emitter -/

/-- Raw input for comparing the two affine clocks, including
their year-scale estimates. Emission time as a function of remaining
parameter is `τ`; its inverse `σ` has derivative `-v`. -/
structure StripRaw (d T : ℝ) (τ σ v : ℝ → ℝ) : Prop where
  tends : Tendsto τ (𝓝[>] 0) atTop
  rightInv : ∀ᶠ s in 𝓝[>] 0, σ (τ s) = s
  limit : Tendsto σ atTop (𝓝[>] 0)
  deriv : ∀ᶠ a in atTop, HasDerivAt σ (-v a) a
  ratio : ∃ c > 0, ∃ C, ∀ᶠ a in atTop, v a / σ a ∈ Icc c C
  increment :
    (fun n => log (v (↑(n + 1 : ℕ) * T)) - log (v (n * T)) + d * T) =O[atTop] rr

structure StripClock (d : ℝ) (τ : ℝ → ℝ) : Prop where
  tends : Tendsto τ (𝓝[>] 0) atTop
  sharp : (τ - A d) =O[𝓝[>] 0] coarse
  increments : ∃ c > 0, ∃ C, ∀ᶠ t in atTop, ∀ u ≥ t,
    τ (exp (-u)) - τ (exp (-t)) ∈ Icc (c * (u - t)) (C * (u - t))

structure Twin (d : ℝ) (τ : Bool → ℝ → ℝ) : Prop where
  each (i) : StripClock d (τ i)
  agree : (τ true - τ false) =O[𝓝[>] 0] (fun _ => (1 : ℝ))

class ClockAPI : Prop where
  strip {d T τ σ v} : 0 < d → 0 < T → StripRaw d T τ σ v → StripClock d τ
  twin {d T : ℝ} {τ σ v : Bool → ℝ → ℝ} :
    0 < d → 0 < T →
    (∀ i, StripRaw d T (τ i) (σ i) (v i)) →
    (∃ c > 0, ∃ C, ∀ᶠ a in atTop, v true a / v false a ∈ Icc c C) →
    Twin d τ

/-! ## Arrival data -/

/-- Clip infinite or large depths to the present number of strides. -/
def clip (depth : ℕ∞) (n : ℕ) : ℕ := (min depth n).toNat

/-- Combined log-gain profile.
Last (up to) `depth` strides near sink, the rest near source.
`U` and `W` are cumulative source and sink log gains, respectively. -/
def profile (U W : ℕ → ℝ) (depth : ℕ∞) (n : ℕ) :=
  U n + W (clip depth n) - U (clip depth n)

/-- Measurements from the two emitters at one receiver. -/
structure Trace where
  /-- Time at cutoff minus time at first reception. -/
  gap : Bool → ℝ → ℝ
  /-- Possible ratios of received to emitted frequency for first rays. -/
  freq : Bool → ℝ → Set ℝ

namespace Trace

variable (tr : Trace)

/-- Endpoint variation (supporting lower slope for the gap). -/
def DiniAt (i : Bool) (s : ℝ) : Prop :=
  ∀ f ∈ tr.freq i s, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s,
    tr.gap i s + (t - s) / f - ε * |t - s| ≤ tr.gap i t

structure ValidAt (s : ℝ) : Prop where
  gap_pos (i) : 0 < tr.gap i s
  nonempty (i) : (tr.freq i s).Nonempty
  freq_pos (i) : ∀ f ∈ tr.freq i s, 0 < f

/-- Inputs to integrate the gap comparison. -/
structure FlightAt (T : ℝ) (τ : Bool → ℝ → ℝ) (U W : ℕ → ℝ) (depth : ℕ∞)
    (C s : ℝ) : Prop extends tr.ValidAt s where
  cont (i) : ContinuousAt (tr.gap i) s
  dini (i) : tr.DiniAt i s
  bound (i) : ∀ f ∈ tr.freq i s,
    |log (f / s) - profile U W depth ⌊τ i s / T⌋₊| ≤ C * sigNoise ⌊τ i s / T⌋₊

/-- The gaps tend to zero. -/
def Ends : Prop := ∀ i, Tendsto (tr.gap i) (𝓝[>] 0) (𝓝 0)

end Trace

structure FlightData {Θ : Type} [MeasurableSpace Θ]
    (T : ℝ) (τ : Bool → ℝ → ℝ) (U W : ℕ → ℝ) (depth : Θ → ℕ∞)
    (sky : Θ → Trace) (observers : Θ → Set Trace) : Prop where
  ends : ∀ θ, (sky θ).Ends
  uniform : ∃ C, ∀ᶠ s in 𝓝[>] 0, ∀ θ, (sky θ).FlightAt T τ U W (depth θ) C s
  measured : ∀ i, ∀ᶠ s in 𝓝[>] 0, Measurable (fun θ => (sky θ).gap i s) ∧
    ∃ f : Θ → ℝ, Measurable f ∧ ∀ θ, f θ ∈ (sky θ).freq i s
  watch : ∀ θ tr, tr ∈ observers θ → tr.Ends ∧
    ∃ C, ∀ᶠ s in 𝓝[>] 0, tr.FlightAt T τ U W (depth θ) C s

end Obs

/-! ## Years and marks -/

namespace Calendar

def track (c : Calendar) (f : ℕ → ℝ) (i : ℤ) : ℝ := c.interp f (c.label i)

/-- Tangential parameter at red. -/
def alpha (c : Calendar) (s : Script) (i : ℤ) : ℝ :=
  c.track (fun y => s.a y) i

/-- Prescribed detuning in cycle i. -/
def detune (c : Calendar) (s : Script) (i : ℤ) : ℝ :=
  c.track (fun y => (s.b y : ℝ) ^ 2 / max (y : ℝ) 1) i

end Calendar

namespace Obs

structure Dials.Gains (w : Dials) (scr : Script) (U W : ℕ → ℝ) : Prop where
  u : ∃ reps : ℕ, w.T = reps * w.cal.P ∧
    (fun n : ℕ => U (n + 1) - U n -
      2 * (reps : ℝ) * √(w.cal.detune scr ((n : ℤ) * reps))) =O[atTop] rr
  sink : Tendsto (fun n => W (n + 1) - W n) atTop (𝓝 (w.chi * w.T))

/-- Auxiliary bounds at the cycle index. -/
structure YearBounds (c : Calendar) (s : Script) : Prop where
  year_inv :
    (fun n : ℕ => ((c.yearOfCycle n : ℝ) + 1)⁻¹) =Θ[atTop] rr
  h_rpow (a : ℝ) (ha : 0 < a) (m : ℕ) :
    (fun n : ℕ => c.h (c.yearOfCycle n) ^ a) =o[atTop] (fun n => rr n ^ m)
  detune_pos (i : ℤ) : 0 < c.detune s i
  detune : (fun n : ℕ => c.detune s n) =Θ[atTop] rr
  detune_step (k m : ℕ) :
    (fun n : ℕ => c.detune s (n + k : ℕ) - c.detune s n) =o[atTop] (fun n => rr n ^ m)
  sqrt_detune_step (k m : ℕ) :
    (fun n : ℕ => √(c.detune s (n + k : ℕ)) - √(c.detune s n)) =o[atTop] (fun n => rr n ^ m)
  alpha_step (k m : ℕ) :
    (fun n : ℕ => c.alpha s (n + k : ℕ) - c.alpha s n) =o[atTop] (fun n => rr n ^ m)

class YearAPI : Prop where
  rr_tendsto : Tendsto rr atTop (𝓝 0)
  rr_antitone : Antitone rr
  rr_scale (offset reps : ℕ) (h : 0 < reps) :
    (fun n => rr (offset + n * reps)) ~[atTop] rr
  bounds {f : Firmware} {c s} :
    f.Valid → f.Timed c → f.Allows s → YearBounds c s

/-- From the seam estimate with year marks to the prescribed finite readings. -/
class JacClockAPI : Prop where
  reading {f : Firmware} {c : Calendar} {scr : Script}
      {T : ℝ} {reps : ℕ} {τ j : ℝ → ℝ} :
    f.Valid → f.Timed c → f.Allows scr →
    0 < T → T = reps * c.P →
    StripClock f.d τ →
    (fun s => j s * log s -
      ∑ n ∈ Finset.range ⌊τ s / T⌋₊,
        (-1 + (1 - c.alpha scr ((n : ℤ) * reps)) * f.κ) * T)
      =O[𝓝[>] 0] (fun s => totErr ⌊τ s / T⌋₊) →
    JReading f scr j

end Obs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
