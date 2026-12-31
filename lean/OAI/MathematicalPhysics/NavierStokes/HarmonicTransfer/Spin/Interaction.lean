module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenMismatchAsFourierMultiplier
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.Signal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wave
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro


open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

variable [Scale]

/-!
## Candidate signal from neighbor cues

At each primary, a quadratic cue coming from mixed interactions of
adjacent labels. Dividing out dispersion gives the spin profile candidate.
A weighted version (the `color`) enters also in the radial derivative
signal.

Later we verify separately

* sharp jets of this candidate over the resonance and out through
  its wings (using the pulse design),
* that an actual spin coefficient is close (via pressure and
  moment calculations).
-/

section

open Label

variable [Capacity]

/-- Neighbor label at the angular mode of primary i. -/
abbrev wingman (i j : trios.Idx) := trios.atLabel j (trios.m i.1) 0

/-- Interaction cue at a primary: neighboring strikes into this line.
Here `p` is meant to be the pure active pressure packet. -/
abbrev cue (p : Skt) (i : trios.Idx) :=
  Coupling.cue p i (trios.m i.1) 0

/-- Color: like `cue` but weighted by the wingman's `absFreq`. -/
def color (p : Skt) (i : trios.Idx) : Skt :=
  ∑ j ∈ trios.neighbors i,
    (absFreq (wingman i j) : 𝓒) • Coupling.strike p i (trios.m i.1) 0 j

/-- Fourier measurement at primary and detuning. -/
abbrev primaryProbe (i : trios.Idx) (t u : 𝓡) :=
  sProbe t (trios.primary i) (k (trios.primary i) + u)

section
variable [Dispersion.Data]

/-- Predict the profile via minus cue divided by dispersion. -/
def prediction (p : Skt) (i : trios.Idx) (t u : 𝓡) : 𝓒 :=
  -primaryProbe i t u (cue p i) / Dispersion.crit i u

/-- Candidate signal derived from the mixed interaction. -/
def signal (p : Skt) : Signal where
  top := prediction p
  kick i t u := absFreq (trios.primary i) *
    (prediction p i t u - primaryProbe i t u (color p i))

end

open Packet

omit [Scale] in
lemma wingman_k (i j) : isK (wingman i j) := (trios.active_at ..).isK

variable {p : Skt}

lemma cue_macro (hp : Macro .narrow p) (i) : Macro .narrow (cue p i) :=
  Coupling.macro_cue hp ..

lemma color_macro (hp : Macro .narrow p) (i) : Macro .narrow (color p i) :=
  .sum (fun _ _ => (Coupling.macro_strike hp ..).csmul _)

end

/-!
## Shape of the cue

At each spinning primary the resonance cue gives almost a common
impulse. Its error, measured against the charge factor at any time,
gains a power. The same holds for the color cue, employing there
also the approximate phase synchronization of the chords.

Because the approximation takes place inside a sharp axial length C,
its Fourier version is valid also with detuning jets.
-/

section

open Set Label ResonanceTuning

variable [Capacity]

/-- Average absFreq of the neighbors in this trio. -/
def tint (i : trios.Idx) : 𝓡 :=
  if i.2 = 0 then (absFreq (wingman i (i.1, 1)) + absFreq (wingman i (i.1, 2))) / 2
  else absFreq (wingman i (i.1, 0))

lemma tint_bounds (i : trios.Idx) : tint i ∈ Icc (0 : 𝓡) 2 := by
  have h (k) : absFreq (wingman i k) ∈ Icc (0 : 𝓡) 2 := by
    have hm : |a (wingman i k)| < _ := (trios.abs_a k).2
    have h2 : fixed (2 : ℝ) = 2 := by simpa using fixed_natCast (𝕜 := ℝ) 2
    exact ⟨(fixed_zero (F := ℝ)).symm.le.trans (fixed_le.mpr (abs_nonneg _)),
      h2 ▸ fixed_le.mpr (hm.le.trans (by norm_num))⟩
  unfold tint
  split
  · constructor
    · exact div_nonneg (add_nonneg (h _).1 (h _).1) (by norm_num)
    · rw [div_le_iff₀ (by norm_num), mul_two]
      exact add_le_add (h _).2 (h _).2
  · exact h _

lemma norm_tint (i : trios.Idx) : ‖tint i‖ ≤ 1 := by
  simpa using norm_mono (tint_bounds i).1 (tint_bounds i).2

private lemma color_chord {i : trios.Idx} (hi : trios.Spin i) :
    ‖(∑ j ∈ trios.neighbors i, absFreq (wingman i j) * trios.chord i j) -
      tint i * (-trios.diag i)‖ ≤ ‖FrequencyGraph.breaker‖ := by
  rw [FrequencyGraph.neighbors_sum_within hi _
    (fun _ h => by rw [FrequencyGraph.chord_zero h, mul_zero]), tint]
  split_ifs with h
  · let x := absFreq (wingman i (i.1, 1))
    let y := absFreq (wingman i (i.1, 2))
    have e : (x : 𝓒) * trios.chord i (i.1, 1) + y * trios.chord i (i.1, 2) -
        (((x + y) / 2 : 𝓡) : 𝓒) * (-trios.diag i) =
          FrequencyGraph.breaker * ((x : 𝓒) - y) := by
      simp [FrequencyGraph.chord, FrequencyGraph.diag, h, map_ofNat]
      ring
    rw [e]
    trop [norm_absFreq_le (wingman i (i.1, 1)), norm_absFreq_le (wingman i (i.1, 2))]
  · simp [FrequencyGraph.chord, h]

variable [Binding.Data] {i : trios.Idx} {t : 𝓡} {w : Skt} {a : 𝓒}

private def Approx (i : trios.Idx) (t : 𝓡) (w : Skt) (a : 𝓒) : Prop :=
  ∀ z, ‖env w (trios.primary i) (t, z) - a * knock i t z‖ ≤ ‖FrequencyGraph.breaker‖ * ‖knock i t z‖

private lemma calibrated [Frozen.Data] {p b pa} (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (F : trios.Idx → 𝓒) (hf : ∀ j, ‖F j‖ ≤ 1)
    (he : w = ∑ j ∈ trios.neighbors i, F j • Coupling.strike pa i (trios.m i.1) 0 j)
    (hc : ‖(∑ j ∈ trios.neighbors i, F j * trios.chord i j) - a‖ ≤ ‖FrequencyGraph.breaker‖) :
    Approx i t w a := by
  intro z
  refine um_trans (y := (∑ j ∈ trios.neighbors i, F j * trios.chord i j) * knock i t z) ?_ ?_
  · rw [he, env, Pack.sum_apply, map_sum, TrigonometricField.sum_apply, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j hj
    rw [Pack.smul_apply, map_smul, TrigonometricField.smul_apply,
      smul_eq_mul, mul_assoc, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans
      (hw.calibrated ht (FrequencyGraph.mem_neighbors.mp hj) z)
  · rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

variable [Dispersion.Data] [Binding.Frequency] [Binding.Law]

/-- Fourier probe the estimate; short length C yields sharp detuning jets. -/
private lemma jet (hi : trios.Spin i) (ht : t ∈ timeTile.dom)
    (hm : Packet.Macro .narrow w) (ha : Approx i t w a) (u : 𝓡) :
    JetBound Dispersion.zone (fun v =>
        primaryProbe i t v w - amp t * X * delta * a * Dispersion.hat i v)
      u (‖amp t‖ * ‖X‖ * ‖delta‖ * ‖FrequencyGraph.breaker‖) := by
  let d : 𝓒 := a * ((amp t : 𝓒) * jump)
  have hθ := Binding.Law.wave hi
  let f : 𝓡 → 𝓒 := fun z => env w (trios.primary i) (t, z)
  let g : 𝓡 → 𝓒 := fun z => Binding.θ i (t, z)
  have hw := hm.kTest (primary_k i) ht
  have hf : Whole f := ((hm.pulse_demod (primary_k i)).kTest ht).test.whole
  have hg : Whole g := (hθ.pulse_θ.kTest ht).test.whole
  have hg' : Whole (d • g) := hg.const_mul d
  have ej : jump * C = delta * X := by rw [jump, div_mul_cancel₀ _ (cpowN_pos _).ne']
  have e (v) : primaryProbe i t v w - amp t * X * delta * a * Dispersion.hat i v =
      cft (f - d • g) v := by
    rw [cft_sub hf hg', cft_smul hg, Pi.sub_apply, Pi.smul_apply]
    refine congrArg₂ (· - ·) (probe_carrier ht hw _) ?_
    unfold g d
    rw [Binding.Frequency.cft_θ hi ht, smul_eq_mul]
    have := congrArg (algebraMap 𝓡 𝓒) ej
    rw [map_mul, map_mul] at this
    linear_combination -(a * amp t * Dispersion.hat i v) * this
  have hb (z) : ‖(f - d • g) z‖ ≤
      ‖FrequencyGraph.breaker‖ * ‖(amp t : 𝓒) * jump * Binding.θ i (t, z)‖ := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d]
    rw [mul_assoc a]
    exact ha z
  have hs : Short (f - d • g) ‖C‖ := by
    intro z hz
    simpa [hθ.θ_short ht hz] using hb z
  have bd (z) : ‖(f - d • g) z‖ ≤ ‖amp t‖ * ‖jump‖ * ‖FrequencyGraph.breaker‖ := by
    have : ‖Binding.θ i (t, z)‖ ≤ 1 := (TrigonometricField.norm_apply_le ..).trans hθ.bound_θ
    trop [this, hb z]
  simp only [e]
  refine ((hs.jetBound_cft (hf.sub hg').ni (hs.weighted_bound bd) u).mono ?_).mono_set ?_
  · trop [congrArg norm ej]
  · intro v (hv : ‖v‖ ≤ ‖rho‖)
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (by trop [])

variable [Frozen.Data] {p b pa : Skt}

lemma cue_impulse (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (u : 𝓡) :
    JetBound Dispersion.zone (fun v =>
        primaryProbe i t v (cue pa i) -
          amp t * X * delta * (-trios.diag i) * Dispersion.hat i v)
      u (‖amp t‖ * ‖X‖ * ‖delta‖ * ‖FrequencyGraph.breaker‖) := by
  refine jet hi ht (cue_macro hw.active.field i)
    (calibrated hw ht 1 (by simp) (by simp [cue, Coupling.cue]) ?_) u
  simp [trios.sum_chord hi]

lemma color_impulse (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (u : 𝓡) :
    JetBound Dispersion.zone (fun v =>
        primaryProbe i t v (color pa i) -
          amp t * X * delta * (tint i * (-trios.diag i)) * Dispersion.hat i v)
      u (‖amp t‖ * ‖X‖ * ‖delta‖ * ‖FrequencyGraph.breaker‖) := by
  exact jet hi ht (color_macro hw.active.field i)
    (calibrated hw ht (fun j => absFreq (wingman i j))
      (fun j => by simpa using norm_absFreq_le (wingman i j)) rfl (color_chord hi)) u

end

/-!
## Signal through the spectral wings

Using the resonance cue and synchronized multiplier. We also
establish a key real-part estimate for the color combination,
even far out where the correction to the prediction from color
is itself leading order.
-/

section

open Set ResonanceTuning

variable [Capacity] [Binding.Data] [Frozen.Data] [Dispersion.Data]
  [Binding.Frequency] [Binding.Law] [Dispersion.Law]
variable {p b pa : Skt} {i : trios.Idx} {t u : 𝓡}

lemma probe_cue_bound (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (u : 𝓡) :
    ‖primaryProbe i t u (cue pa i)‖ ≤ ‖amp t‖ * ‖X‖ * ‖delta‖ := by
  trop [(cue_impulse hw ht hi u).norm, trios.norm_diag i,
    ((Dispersion.Law.shape hi).jet_hat u).norm, FrequencyGraph.norm_breaker_lt]

lemma prediction_bound (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (hu : u ∈ Dispersion.zone) :
    ‖prediction pa i t u‖ ≤ size t u := by
  unfold prediction size
  trop [probe_cue_bound hw ht hi u, (Dispersion.Law.shape hi).norm_crit hu, decay_pos u]

private lemma prediction_jet (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (hu : Wing u) :
    JetBound (Dispersion.dirs u) (fun v =>
      prediction pa i t v - (amp t * X * Dispersion.model i v : 𝓡)) u
      (Real.exp (-0.01 * Ex.x) * size t u) := by
  have h := Dispersion.Law.shape hi
  -- Two errors: impulse approximation before division; synchronization error.
  have h₁ := ((cue_impulse hw ht hi u).mono_set (Dispersion.dirs_zone hu.zone)).div
    (h.jet_crit hu.zone) (crit_ne h hu.zone) le_rfl
  have h₂ := (JetBound.const ((amp t : 𝓒) * X)).mul (h.jet_error u hu.far)
  refine ((h₂.sub h₁).mono ?_).congr (.of_forall fun v => ?_)
  · unfold size
    trop [h.norm_crit hu.zone, decay_pos u, FrequencyGraph.norm_breaker]
  · simp only [prediction, Dispersion.sync, map_mul]
    ring

-- Color as a correction proportional to the prediction.
private lemma kick_error (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (hu : u ∈ Dispersion.zone) :
    ‖(signal pa).kick i t u -
      absFreq (trios.primary i) * (1 + tint i * Dispersion.crit i u) * prediction pa i t u‖ ≤
        Real.exp (-0.01 * Ex.x) * size t u := by
  have h := Dispersion.Law.shape hi
  let H := primaryProbe i t u (cue pa i)
  let G := primaryProbe i t u (color pa i)
  have e : Dispersion.crit i u * prediction pa i t u = -H :=
    mul_div_cancel₀ _ (crit_ne h hu)
  let M := (amp t : 𝓒) * X * delta
  have e' : (signal pa).kick i t u -
      absFreq (trios.primary i) * (1 + tint i * Dispersion.crit i u) * prediction pa i t u =
      absFreq (trios.primary i) *
       (tint i * (H - M * (-trios.diag i) * Dispersion.hat i u) -
        (G - M * (tint i * (-trios.diag i)) * Dispersion.hat i u)) := by
    change absFreq _ * (prediction _ _ _ _ - G) - _ = _
    linear_combination -(absFreq (trios.primary i) : 𝓒) * tint i * e
  rw [e']
  unfold size
  trop [(cue_impulse hw ht hi u).norm, (color_impulse hw ht hi u).norm,
    norm_absFreq_le (trios.primary i), norm_tint i, FrequencyGraph.norm_breaker,
    decay_pos u, Dispersion.Law.decay_le hu]

omit [Binding.Data] [Binding.Frequency] [Binding.Law] [Frozen.Data] in
private lemma factor_bound (h : Dispersion.Shape i) (hu : u ∈ Dispersion.zone) :
    let F := absFreq (trios.primary i) * (1 + tint i * Dispersion.crit i u)
    ‖F‖ ≤ 1 ∧ 1 ≤ ‖cre F‖ := by
  constructor
  · trop [norm_absFreq_le (trios.primary i), norm_tint i,
      h.norm_crit hu, Dispersion.Law.decay_le hu]
  · have hhalf : 1 / 2 ≤ 1 + tint i * cre (Dispersion.crit i u) := by
      have hle := mul_le_mul_of_nonneg_left (h.cre_crit hu) (tint_bounds i).1
      linarith only [hle, (tint_bounds i).2]
    simp [cre_mul, norm_absFreq (primary_k i)]
    simpa using norm_mono (by norm_num) hhalf

omit [Binding.Data] [Binding.Frequency] [Binding.Law] [Frozen.Data] in
private lemma regular (ht : t ∈ timeTile.dom) (hi : trios.Spin i) (pa : Skt) :
    RegularOn (prediction pa i t) Dispersion.zone := by
  have h := Dispersion.Law.shape hi
  unfold prediction
  refine RegularOn.div (RegularOn.neg ?_) h.reg_crit (fun _ => crit_ne h)
  refine RegularOn.mono ?_ (subset_univ _)
  simp only [primaryProbe, sProbe_apply, probe_apply ht]
  exact RegularOn.intervalIntegral_const_open
    (.mul (by fun_prop) (TrigonometricField.reg _ |>.comp (by fun_prop) (fun _ _ => ⟨ht, trivial⟩)))
    isOpen_univ

/-- The predicted signal has the required size and accuracy
(on the full occupied wing). -/
theorem signal_clear (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hi : trios.Spin i) (hu : Wing u) : (signal pa).Clear i t u := by
  have h := Dispersion.Law.shape hi
  have top := prediction_jet hw ht hi hu
  have k := kick_error hw ht hi hu.zone
  let F := absFreq (trios.primary i) * (1 + tint i * Dispersion.crit i u)
  have hb : ‖F‖ ≤ 1 ∧ 1 ≤ ‖cre F‖ := factor_bound h hu.zone
  have hk : ‖(signal pa).kick i t u‖ ≤ size t u := by
    trop [k, hb, prediction_bound hw ht hi hu.zone]
  refine ⟨regular ht hi pa, top, hk, le_antisymm ((norm_cre_le _).trans hk) ?_⟩
  let s := amp t * X * Dispersion.model i u
  have hs : ‖s‖ = size t u := size_eq h t u
  have he : ‖(signal pa).kick i t u - F * s‖ ≤ Real.exp (-0.01 * Ex.x) * size t u := by
    rw [← sub_add_sub_cancel _ (F * prediction pa i t u), ← mul_sub]
    trop [top.norm, k, hb]
  -- Now for the lower bound: `F` has big real part, and `s` is real.
  have he' := (norm_cre_le _).trans he
  rw [map_sub, cre_mul, cre_ofReal, cim_ofReal, mul_zero, sub_zero] at he'
  trop [he', hs, hb]

end

/-! ## Truncated Fourier probes and speed slices -/

open Frozen in
lemma sProbe_bound {t : 𝓡} {l : Label} {M} (ht : t ∈ timeTile.dom)
    {p : Skt} (hp : SAt p t l M) (ξ) :
    ‖sProbe t l ξ p‖ ≤ Real.exp (2 * Ex.b) * M :=
  probe_bound ht l ξ (fun z _ => hp z)

section

open Set Label Packet Frozen

/-- Slice at fixed level and speed; a field on the `(time, axial)` slab. -/
def slabAt (l : Label) (y q : 𝓡) (f : Qpkt) : TrigonometricField slab :=
    TrigonometricField.slice y (TrigonometricField.slice q (f l))

variable {t y q : 𝓡}

lemma slabAt_apply (f : Qpkt) (l) (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
    (ht : t ∈ timeTile.dom) (z) :
    slabAt l y q f (t, z) = f l (((t, z), y), q) := by
  change TrigonometricField.slice y (TrigonometricField.slice q (f l)) (t, z) = _
  rw [TrigonometricField.slice_apply _ hy (show (t, z) ∈ slab.dom from ⟨ht, trivial⟩)]
  exact TrigonometricField.slice_apply _ hq ⟨⟨ht, trivial⟩, hy⟩

end

/-!
## Linear pressure and moment measurements

We prove some estimates on Fourier probes of these. Pressure at
depth takes on a correction from Elastic, driven by an outer moment.
The key leading-order estimates *of that correction* are also given.
-/

section

open Label Frozen Packet

variable {t ξ y : 𝓡} {l : Label} {M : ℝ}

variable {p : Skt} {g : Ypk}

lemma yProbe_inv (hg : Macro .narrow g) (hl : isK l)
    (ht : t ∈ timeTile.dom) (hy : y ∈ yBand.dom)
    (h : ∀ ξ ∈ Dispersion.band l, ‖yProbe t l ξ y g‖ ≤ M) (z) :
    ‖g l ((t, z), y)‖ ≤ M := by
  rw [← dipY_apply _ _ (slab_mem.mpr ht) hy]
  exact probe_inv (((vert_dipY y).isMacro hg).kTest hl ht) l ht
    (fun ξ hξ => h ξ (Dispersion.band_k.mpr (Dispersion.zone_margin hξ))) z

private lemma flex (hl : isK l) (hb : ξ ∈ Dispersion.band l) :
    ‖(ξ / K) ^ 2 * vacuum l - absFreq l‖ ≤ ‖D‖⁻¹ ^ 2 := by
  have h := close_absFreq (Dispersion.band_omega hb)
  rw [← mul_one (absFreq l), ← absFreq_mul hl, ← mul_assoc, ← sq, ← sub_mul,
    ← sq_abs (ξ / K), sq_sub_sq]
  trop [h, norm_vacuum_le l, norm_absFreq hl]

/-- Elastic pressure correction if the driving moment
(at the probed frequency) is approximately constant in depth, `-vacuum l * Z`. -/
lemma probe_pad (hg : Macro .narrow g) (hl : isK l) (ht : t ∈ timeTile.dom)
    (hb : ξ ∈ Dispersion.band l) {Z : 𝓒}
    (he : ∀ r ∈ yBand.dom, ‖yProbe t l ξ r g + vacuum l * Z‖ ≤ M)
    (hz : ‖D‖⁻¹ ^ 2 * ‖Z‖ ≤ M) (hy : y ∈ yBand.dom) :
    ‖yProbe t l ξ y (Elastic.pad g) - bend * y * absFreq l * Z‖ ≤ ‖bend‖ * M := by
  let c := -(vacuum l * Z)
  let L := Dispersion.load (fun v => yProbe t l ξ v g) y
  have h : ‖L - y * c‖ ≤ M :=
    Dispersion.load_approx (Dispersion.y_ni l ht ξ g)
      (fun r hr => by rw [sub_neg_eq_add]; exact he r hr) hy
  let F := (ξ / K) ^ 2
  have e : Dispersion.loadFactor ξ * L - bend * y * absFreq l * Z =
      bend * (y * ((F * vacuum l - absFreq l : 𝓡) : 𝓒) * Z -
        (F : 𝓒) * (L - y * c)) := by
    rw [show Dispersion.loadFactor ξ = -(bend * F) by rfl]
    simp only [map_mul, map_sub, map_neg]
    unfold c
    ring
  rw [Dispersion.y_pad hg hl ht ξ hy, e]
  have hf : ‖F‖ ≤ 1 := by unfold F; trop [Dispersion.band_norm hl hb]
  trop [h, hf, hz, flex hl hb, yBand.norm_le hy]

lemma probe_pad_bound (hg : Macro .narrow g) (hl : isK l) (ht : t ∈ timeTile.dom)
    (hb : ξ ∈ Dispersion.band l) (h : ∀ r ∈ yBand.dom, ‖yProbe t l ξ r g‖ ≤ M)
    (hy : y ∈ yBand.dom) :
    ‖yProbe t l ξ y (Elastic.pad g)‖ ≤ ‖bend‖ * M := by
  have := (norm_nonneg _).trans (h _ hy)
  simpa using probe_pad hg hl ht hb (Z := 0) (M := M) (by simpa) (by simpa) hy

variable [Capacity] [Data] [Dispersion.Data] [Moves] [Dispersion.Exact] [Model] [Dispersion.Law]

/-- At each probing frequency, the moment is given to leading order by
a vacuum term and the dispersion. -/
lemma probe_outer_approx (hp : Macro .narrow p) (hk : kp p = p)
    (hl : isK l) (ht : t ∈ timeTile.dom) (hb : ξ ∈ Dispersion.band l) (hy : y ∈ yBand.dom) :
    ‖yProbe t l ξ y (outer p) + vacuum l * sProbe t l ξ p - sProbe t l ξ (disp p)‖ ≤
      ‖D‖⁻¹ ^ 2 * ‖sProbe t l ξ p‖ := by
  have hrec := Dispersion.Exact.record hp hk hl ht hb
  let G := Dispersion.gamma .spin l ξ
  have hg : ‖G‖ ≤ 1 := (Dispersion.Law.bounds hl).gamma_bound _ hb
  have he : ‖Dispersion.symb l ξ - vacuum l - G‖ ≤ ‖D‖⁻¹ ^ 10 :=
    (Dispersion.Law.bounds hl).outer_approx hb
  have h : ∀ r ∈ yBand.dom, ‖yProbe t l ξ r (outer p)‖ ≤ ‖sProbe t l ξ p‖ := by
    intro r hr
    rw [hrec.moment hr]
    trop [hg, hrec.level hr]
  rw [hrec.moment hy, hrec.disp,
    Model.level_eq, map_add, yProbe_lift]
  rw [show ∀ a b : 𝓒, G * (a + b) + vacuum l * a - Dispersion.symb l ξ * a =
    G * b - (Dispersion.symb l ξ - vacuum l - G) * a by intros; ring]
  trop [hg, he, probe_pad_bound (Moves.outer_macro hp) hl ht hb h hy]

omit [Moves] [Frozen.Model] in
lemma probe_outer_neutral (hp : Macro .narrow p) (hk : kp p = p)
    (hl : isK l) (ht : t ∈ timeTile.dom) (hb : ξ ∈ Dispersion.band l) (hy : y ∈ yBand.dom)
    (hz : charge l = 0) :
    ‖yProbe t l ξ y (outer p)‖ ≤ ‖D‖⁻¹ ^ 2 * ‖sProbe t l ξ p‖ := by
  have hrec := Dispersion.Exact.record hp hk hl ht hb
  rw [hrec.moment hy]
  trop [(Dispersion.Law.bounds hl).neutral hz hb, hrec.level hy]

end

/-!
## Pressure and moments on neighboring labels

Compute linear pressures and moments entering the interaction.
The two input waves look quite different: the wingman's moment
reflects its pressure, while the controller's is negligible.
-/

section

open Label Packet Frozen ResonanceTuning

variable [Capacity] {i j : trios.Idx}

omit [Scale] in
lemma wingman_selected (h : trios.Adj i j) : trios.Selected (wingman i j) :=
  (trios.selected_at ..).mpr ⟨h.symm.spin, h.abs_m⟩

variable [Data] [Binding.Data] {p pa b : Skt} {t y : 𝓡}

lemma wingman_charge (hw : Wave p b pa) (ht : t ∈ timeTile.dom) (hj : trios.Adj i j) :
    Coupling.Charge pa b t (wingman i j) ‖amp t‖ :=
  hw.selected ht (wingman_selected hj)

lemma interactions [Coupling.Theory] (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (i : trios.Idx) :
    Coupling.Formulas pa b t i (trios.m i.1) 0 ‖amp t‖ ‖drive‖ :=
  Coupling.formulas hw.active.wide hw.grating.wide
    ⟨ht, norm_nonneg _, norm_nonneg _, fun _ => wingman_charge hw ht, fun _ => hw.cost ht⟩

variable [Moves] [Model]

omit [Capacity] [Binding.Data] in
/-- Pass spectral moment estimates to physical space,
getting at the same time the depth effect on pressure. -/
private lemma reflect {a a' : Skt} (ha : Macro .narrow a) (ha' : Macro .narrow a')
    (ht : t ∈ timeTile.dom) {l} (hl : isK l) {M : ℝ}
    (h : ∀ ξ ∈ Dispersion.band l,
      (∀ r ∈ yBand.dom, ‖yProbe t l ξ r (outer a) + vacuum l * sProbe t l ξ a'‖ ≤ M) ∧
      ‖D‖⁻¹ ^ 2 * ‖sProbe t l ξ a'‖ ≤ M)
    (hy : y ∈ yBand.dom) (z) :
    ‖outer a l ((t, z), y) + vacuum l * a' l (t, z)‖ ≤ M ∧
    ‖level a l ((t, z), y) - a l (t, z) - bend * y * absFreq l * a' l (t, z)‖ ≤ ‖bend‖ * M := by
  have ho := Moves.outer_macro ha
  have hx : ((t, z), y) ∈ ySlab.dom := ⟨⟨ht, trivial⟩, hy⟩
  have hm := vert_liftY.isMacro ha'
  constructor
  · have hg := ho.add (hm.csmul (vacuum l : 𝓒))
    have hh := yProbe_inv (M := M) hg hl ht hy (fun ξ hξ => by
      rw [map_add, map_smul, yProbe_lift]
      exact (h ξ hξ).1 y hy) z
    simpa only [Pack.add_apply, Pack.smul_apply,
      TrigonometricField.add_apply, TrigonometricField.smul_apply,
      liftY_apply _ _ hx, smul_eq_mul] using hh
  · have hg := ((Moves.level_macro ha).sub (vert_liftY.isMacro ha)).sub
      (hm.csmul ((bend : 𝓒) * y * absFreq l))
    have hh := yProbe_inv (M := ‖bend‖ * M) hg hl ht hy (fun ξ hξ => by
      rw [Model.level_eq, add_sub_cancel_left, map_sub, map_smul, yProbe_lift]
      exact probe_pad ho hl ht hξ (h ξ hξ).1 (h ξ hξ).2 hy) z
    simpa only [Pack.sub_apply, Pack.smul_apply,
      TrigonometricField.sub_apply, TrigonometricField.smul_apply,
      liftY_apply _ _ hx, smul_eq_mul] using hh

abbrev mist : ℝ := Real.exp (-0.9 * Ex.D)

variable [Dispersion.Data] [Dispersion.Exact] [Dispersion.Law]

/-- Wingman pressure reflected in moment.
Dispersion contribution to moment is small by the grating
and mismatch hypotheses. -/
lemma wingman_est (hw : Wave p b pa) (ht : t ∈ timeTile.dom) (hj : trios.Adj i j)
    (hy : y ∈ yBand.dom) (z) :
    let l := wingman i j
    ‖outer pa l ((t, z), y) + vacuum l * pa l (t, z)‖ ≤ mist * ‖amp t‖ ∧
    ‖level pa l ((t, z), y) - pa l (t, z) - bend * y * absFreq l * pa l (t, z)‖ ≤
      ‖bend‖ * (mist * ‖amp t‖) := by
  intro l
  have hl : isK l := wingman_k _ _
  have ha := hw.active
  have hc := wingman_charge hw ht hj
  have he : b l = 0 := hw.dark (wingman_selected hj)
  have hd : SAt (disp pa) t l (‖amp t‖ / ‖D‖) := fun z => by
    simpa [show b (wingman i j) = 0 from he] using hc.mismatch z
  refine reflect ha.field ha.field ht hl (fun ξ hξ => ?_) hy z
  have hp := sProbe_bound ht hc.pres ξ
  constructor
  · intro r hr
    trop [hp, sProbe_bound ht hd ξ, probe_outer_approx ha.field ha.kpart hl ht hξ hr]
  · trop [hp]

/-- Controller does not reflect: spin-bank moment multiplier small at neutral frequencies. -/
lemma ctrl_est (hw : Wave p b pa) (ht : t ∈ timeTile.dom) (hj : trios.Adj i j)
    (hy : y ∈ yBand.dom) (z) :
    let l := trios.ctrl i j
    ‖outer pa l ((t, z), y)‖ ≤ mist * ‖drive‖ ∧
    ‖level pa l ((t, z), y) - pa l (t, z)‖ ≤ ‖bend‖ * (mist * ‖drive‖) := by
  intro l
  have ha := hw.active
  have hl : isK l := hj.active_ctrl.isK
  have hh := reflect (M := mist * ‖drive‖) ha.field .zero ht hl (fun ξ hξ => by
    constructor
    · intro r hr
      rw [map_zero, mul_zero, add_zero]
      trop [sProbe_bound ht (hw.cost ht hj).pres ξ,
        probe_outer_neutral ha.field ha.kpart hl ht hξ hr (trios.charge_ctrl ..)]
    · simp only [map_zero, norm_zero, mul_zero]
      unfold mist
      positivity) hy z
  simpa using hh

end

/-!
## Mixed interaction formulas specialized to spin

Putting together the coupling algebra with the pressure and moment
estimates on the neighboring labels, we express three quadratic
signals at the primary via the cue (and for radial dependence in the
energy, also via color).
-/

section

open Label Frozen Packet ResonanceTuning

/-- Error scale in the three mixed interaction formulas. -/
abbrev faint (t : 𝓡) : ℝ := ‖amp t‖ * ‖delta‖ * Real.exp (-0.6 * Ex.D)

private lemma cost_le (t) : Coupling.cost ‖amp t‖ ‖drive‖ ≤ faint t := by
  unfold Coupling.cost drive jump faint
  trop

variable [Capacity] {p pa b : Skt} {i j : trios.Idx} {t y : 𝓡}

open Coupling (γ factor)

local notation "I" => trios.primary i
local notation "J" => wingman i j
local notation "L" => trios.ctrl i j
local notation "mode" => trios.m (Prod.fst i)

private lemma forward (h : trios.Adj i j) :
    (γ I J L : 𝓒) = -(absFreq I * (factor i j : 𝓒)) :=
  Coupling.forward h mode 0

private lemma side_coupling (h : trios.Adj i j) :
    γ J I L * (vacuum J : 𝓒) = -(factor i j : 𝓒) := by
  rw [← map_mul, ← map_neg]
  exact congrArg _ (Coupling.edge h mode 0).coeff.2

variable [Data] [Binding.Data]

lemma interaction_quad [Coupling.Theory] (hw : Wave p b pa)
    (ht : t ∈ timeTile.dom) (z) :
    ‖quad pa b I (t, z) -
      (cue pa i I (t, z) - absFreq I * disp (cue pa i) I (t, z))‖ ≤ faint t :=
  ((interactions hw ht i).quad z).trans (cost_le _)

variable [Dispersion.Data] [Moves] [Dispersion.Exact] [Dispersion.Law]
  [Model]

private lemma outer_term (hw : Wave p b pa) (ht : t ∈ timeTile.dom) (hj : trios.Adj i j)
    (hy : y ∈ yBand.dom) (z) (o : 𝓒) :
    let pj := pa J (t, z)
    let pl := pa L (t, z)
    let oj := outer pa J ((t, z), y)
    let ol := outer pa L ((t, z), y)
    ‖γ I J L • o + γ J I L • (oj * pl) + γ L I J • (ol * pj) -
      (factor i j * (pj * pl) - absFreq I * (factor i j * o))‖ ≤ faint t := by
  intro pj pl oj ol
  have e : γ I J L • o + γ J I L • (oj * pl) + γ L I J • (ol * pj) -
      (factor i j * (pj * pl) - absFreq I * (factor i j * o)) =
    γ J I L * (oj + vacuum J * pj) * pl + γ L I J * ol * pj := by
    simp only [Algebra.smul_def, forward hj]
    linear_combination -pj * pl * side_coupling hj
  rw [e]
  apply le_trans _ (cost_le t)
  unfold Coupling.cost
  trop [(wingman_charge hw ht hj).pres z, (hw.cost ht hj).pres z,
    (wingman_est hw ht hj hy z).1, (ctrl_est hw ht hj hy z).1,
    Coupling.norm_gamma J I L, Coupling.norm_gamma L I J]

open IsUltrametricDist

lemma interaction_outer [Coupling.Theory] (hw : Wave p b pa)
    (ht : t ∈ timeTile.dom) (z) (hy : y ∈ yBand.dom) :
    ‖outBil pa pa I ((t, z), y) -
      (cue pa i I (t, z) - absFreq I * outer (cue pa i) I ((t, z), y))‖ ≤ faint t := by
  rw [← sub_add_sub_cancel _ (Coupling.outerApprox pa i mode 0 t z y)]
  refine (norm_add_le_max ..).trans (max_le
    (((interactions hw ht i).outer z y hy).trans (cost_le _)) ?_)
  simp only [Coupling.outerApprox, cue, Coupling.cue,
    map_sum, Pack.sum_apply, TrigonometricField.sum_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by unfold faint; positivity) (fun j hj => ?_)
  simp only [FrequencyGraph.primary, Coupling.strike,
    map_smul, Pack.smul_apply, TrigonometricField.smul_apply,
    smul_eq_mul, Coupling.mix_apply, TrigonometricField.mul_apply]
  exact outer_term hw ht (FrequencyGraph.mem_neighbors.mp hj) hy z
    (outer (Coupling.mix pa i mode 0 j) I ((t, z), y))

private lemma energy_term (hw : Wave p b pa) (ht : t ∈ timeTile.dom) (hj : trios.Adj i j)
    (hy : y ∈ yBand.dom) (z) :
    let pj := pa J (t, z)
    let pl := pa L (t, z)
    let uj := level pa J ((t, z), y)
    let ul := level pa L ((t, z), y)
    ‖γ I J L • (uj * ul) +
      absFreq I * (factor i j * (pj * pl) +
        bend * y * (absFreq J * (factor i j * (pj * pl))))‖ ≤ ‖bend‖ * faint t := by
  intro pj pl uj ul
  let r := (bend : 𝓒) * y * absFreq J * pj
  have e : γ I J L • (uj * ul) +
      absFreq I * (factor i j * (pj * pl) + bend * y * (absFreq J * (factor i j * (pj * pl)))) =
      γ I J L * ((uj - pj - r) * ul + (pj + r) * (ul - pl)) := by
    rw [Algebra.smul_def, forward hj]
    unfold r
    ring
  rw [e]
  have hp := (wingman_charge hw ht hj).pres z
  have hr : ‖r‖ ≤ ‖amp t‖ := by
    unfold r
    trop [hp, yBand.norm_le hy, norm_absFreq_le J]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_le t) (norm_nonneg bend))
  unfold Coupling.cost
  trop [hp, hr, (hw.cost ht hj).pres z,
    (wingman_est hw ht hj hy z).2, (ctrl_est hw ht hj hy z).2,
    Coupling.norm_gamma I J L]

/-- Remaining error in writing the kinetic energy via cue and
color. We need extra precision in its radial dependence. -/
def residue (pa : Skt) (i : trios.Idx) (y q : 𝓡) : TrigonometricField slab :=
  let l := trios.primary i
  slabAt l y q (energy pa pa) +
    (absFreq l : 𝓒) • (cue pa i l + ((bend : 𝓒) * y) • color pa i l)

private lemma residue_close (hw : Wave p b pa) (ht : t ∈ timeTile.dom)
    (hy : y ∈ yBand.dom) (i : trios.Idx) (z) {q} (hq : q ∈ qBand.dom) :
    ‖residue pa i y q (t, z) - Coupling.energyError pa i (trios.m i.1) 0 t z y q‖ ≤
      ‖bend‖ * faint t := by
  simp only [residue, TrigonometricField.add_apply, TrigonometricField.smul_apply, smul_eq_mul,
    slabAt_apply _ _ hy hq ht, Coupling.energyError]
  rw [← FrequencyGraph.primary]
  rw [show ∀ a b c : 𝓒, a + b - (a - c) = c + b by intros; abel]
  simp only [cue, Coupling.cue, color, Pack.sum_apply, TrigonometricField.sum_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by unfold faint; positivity) (fun j hj => ?_)
  simp only [FrequencyGraph.primary, Coupling.strike,
    Pack.smul_apply, TrigonometricField.smul_apply, smul_eq_mul,
    Coupling.mix_apply, TrigonometricField.mul_apply]
  exact energy_term hw ht (FrequencyGraph.mem_neighbors.mp hj) hy z

/-- In particular we get to read the color term in
the energy variation across depth. The difference estimate in
`Coupling.Formulas` is important here. -/
lemma interaction_energy [Coupling.Theory] (hw : Wave p b pa)
    (ht : t ∈ timeTile.dom)
    {z} (hz : ‖z‖ ≤ Real.exp Ex.b)
    {q} (hq : q ∈ qBand.dom) (hr : ‖Label.k I * q - Label.ω I‖ ≤ 1)
    (hy : y ∈ yBand.dom) :
    ‖residue pa i y q (t, z)‖ ≤ faint t ∧
    ‖residue pa i y q (t, z) - residue pa i 0 q (t, z)‖ ≤ ‖bend‖ * faint t := by
  let E r := Coupling.energyError pa i mode 0 t z r q
  have h := (interactions hw ht i).energy hz hq hr hy
  have he := residue_close hw ht hy i z hq
  constructor
  · trop [h.1, he, cost_le t]
  · rw [← sub_add_sub_cancel _ (E y), ← sub_add_sub_cancel (E y) (E 0),
      ← neg_sub _ (E 0)]
    trop [h.2, he, cost_le t, residue_close hw ht zero_mem_yBand i z hq]

end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
