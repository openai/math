module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Hush
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.SynthAudio
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.Analysis.AsymptoticField.Matrix

/-!
# Playback by free flight

Synthesis of reserve programming (Paper II A6.8).

* Each group of consecutive spatial Fourier modes (notes) chosen in
  `SynthAudio` works as a basis: the moment response vectors are the
  columns of an invertible matrix (`chords`).
* We decompose the assigned piece of the clip spectrum over that basis
  (`voicing`).
* Translated to the requisite speeds, this gives the programming for
  each note (`paint`). The response is exactly as desired by
  substitution in a Fourier integral (`motion_paint`, `response_chord`).
* We check the analytic properties and add up the responses.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Filter Function Topology
open scoped FastPack

variable [Scale]

open scoped Matrix.Norms.Elementwise

-- Throughout the synthesis construction we use this fixed context.

wvariable MovingLoop.Room MovingLoop.Tested SkylineLaw

variable {g : Clip} {a : ℝ} {k : 𝓡}

namespace Audio

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Capacity] [MovingLoop.Tested] in
theorem speed_pos (q) : 0 < speed q := SkylineLaw.reserve_pos q

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
variable [NormedSpace 𝓡 X] {S : Set X}

/-! ## Mode groups -/

abbrev Channel := Fin degree
abbrev chords (k) := testMatrix degree lap curve k

def spacing : 𝓡 := 2 * cpi / lap

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room] [Capacity]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem spacing_pos : 0 < spacing := div_pos (mul_pos (by norm_num) cpi_pos) lap_pos

omit [Capacity] [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem norm_spacing : ‖spacing‖ = 1 := by
  simp only [spacing, norm_div, norm_lap, div_one, norm_mul, norm_cpi, mul_one, norm_ofNat_col]

def pitchAt (k : 𝓡) (j : Channel) : 𝓡 := spacing * (k + j.val)

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem pitchAt_pos (hk : k ∈ modes) (j) : 0 < pitchAt k j :=
  mul_pos spacing_pos (pos_column hk _)

omit [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem norm_pitchAt (hk : k ∈ modes) (j) : ‖pitchAt k j‖ = 1 := by
  rw [pitchAt, norm_mul, norm_spacing, norm_column hk, one_mul]

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem reg_pitchAt {k : X → 𝓡} (hk : RegularOn k S) (j) :
    RegularOn (fun x => pitchAt (k x) j) S :=
  (RegularOn.const _).mul (hk.add (RegularOn.const _))

def note (k : 𝓡) (j : Channel) (s : 𝓡) : 𝓒 := wave (pitchAt k j * s)

section

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

theorem note_eq (k j s) : note k j s = cchar lap (k + j.val) s := by
  unfold note pitchAt spacing cchar
  rw [div_mul_eq_mul_div]

theorem chords_eq (k i j) : chords k i j =
    intervalIntegral 0 lap fun s => test curve i.val s • note k j s := by
  simp_rw [note_eq]
  rfl

theorem norm_note (k j s) : ‖note k j s‖ = 1 := norm_wave _

theorem reg_note {k s : X → 𝓡} (hk : RegularOn k S) (j) (hs : RegularOn s S) :
    RegularOn (fun x => note (k x) j (s x)) S :=
  ((reg_pitchAt hk j).mul hs).wave

theorem period_note (hk : k ∈ modes) (j s) : note k j (s + lap) = note k j s := by
  rw [note, mul_add, wave_add]
  have e : note k j lap = 1 :=
    (note_eq ..).trans (cchar_period _ (cInt.add_mem hk.1 (natCast_mem _ _)))
  rw [← note, ← note, e, mul_one]

end

omit [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem jet_note (hk : k ∈ modes) (j s) :
    JetBound {v | ‖v‖ ≤ 1} (note k j) s 1 :=
  (FT.cjet_wave _ _).mono_set (by simp [norm_pitchAt hk])

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem note_flight (k j s t v) :
    note k j (s - v * t) = note k j s * wave (-t * (pitchAt k j * v)) := by
  rw [note, note, ← wave_add]
  congr 1
  ring

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem regular_chords : Regular chords := by
  refine RegularOn.of_entry fun i j => ?_
  simp_rw [chords_eq]
  exact RegularOn.intervalIntegral_const_open (((regular_test _).after RegularOn.id.snd).smul
    (reg_note RegularOn.id.fst _ RegularOn.id.snd)) isOpen_univ

omit [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem norm_chords (k) : ‖chords k‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  rw [chords_eq]
  have h s : ‖test curve i.val s • note k j s‖ ≤ 1 := by
    rw [norm_smul, norm_note, mul_one]; exact norm_test _ _
  exact (norm_intervalIntegral_le (((regular_test _).smul (reg_note (.const _) _ .id)).ni.onSet)
    (fun _ _ => h _)).trans (by simp [norm_lap])

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem chords_good (hk : k ∈ modes) : ‖(chords k).det‖ = 1 :=
  MovingLoop.Tested.rank k hk.1 hk.2

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem chords_nonsing (hk : k ∈ modes) : (chords k).det ≠ 0 :=
  norm_ne_zero_iff.mp ((chords_good hk).trans_ne one_ne_zero)

omit [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem norm_basis (hk : k ∈ modes) (j i) : ‖(chords k)⁻¹ j i‖ ≤ 1 := by
  apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
  simpa only [one_pow] using norm_inv_matrix_unit (chords_good hk).ge (norm_chords _)

omit [SeparatedParameters.Params] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem reg_basis (j i) : RegularOn (fun k => (chords k)⁻¹ j i) modes :=
  ((regular_chords.onSet).matInv (fun _ => chords_nonsing)).entry j i

/-- Note amplitude as a function of temporal frequency: decompose a slice of
the spectrum over the chord modes. -/
def voicing (g : Clip) (k : 𝓡) (j : Channel) (ξ : 𝓡) : 𝓒 :=
  ∑ i, (chords k)⁻¹ j i * (selector spacing k ξ • treble g i ξ)

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] [SkylineLaw] in
theorem chords_voicing (hk : k ∈ modes) (g i ξ) :
    ∑ j, chords k i j * voicing g k j ξ = selector spacing k ξ • treble g i ξ := by
  let z i := selector spacing k ξ • treble g i ξ
  change (chords k).mulVec ((chords k)⁻¹.mulVec z) i = z i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (chords_nonsing hk)), Matrix.one_mulVec]

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] [SkylineLaw] in
theorem reg_voicing (h : Tape g a) {k ξ : X → 𝓡} (hk : RegularOn k S) (hm : MapsTo k S modes)
    (j) (hx : RegularOn ξ S) (hp : MapsTo ξ S (Ioi 0)) :
    RegularOn (fun x => voicing g (k x) j (ξ x)) S := by
  unfold voicing
  exact RegularOn.sum (fun i _ => ((reg_basis j i).comp hk hm).mul
    ((reg_selector _ hk hm hx hp).smul ((regular_treble h i).after hx)))

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Layout] [Skyline] [SkylineLaw] in
theorem disc_voicing {γ : 𝓡 → Clip} (hd : Disc γ) (h : ∀ z, ‖z‖ < 1 → Tape (γ z) a)
    (k j ξ) : Disc (fun z => voicing (γ z) k j ξ) := by
  unfold voicing
  exact Disc.sum _ (fun i _ => (Disc.const _).mul
    ((Disc.const _).smul (disc_treble hd h i ξ)))

omit [Layout] [Skyline] [SkylineLaw] in
theorem jet_voicing (h : Tape g a) (hk : k ∈ modes) (j) {ξ} (hp : 0 < ξ) :
    JetBound {v | ‖v‖ ≤ ‖ξ‖} (voicing g k j) ξ (a / ‖ξ‖) := by
  unfold voicing
  apply JetBound.sum (div_nonneg h.nonneg (norm_nonneg _))
  intro i _
  exact (((JetBound.const _).mono (norm_basis hk j i)).mul
    ((jet_selector _ _ hp).smul (jet_treble h i hp))).mono (by simp)

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Layout] [Skyline] [SkylineLaw] in
theorem voicing_support (h : Tape g a) {k j ξ} (hx : 0 < ξ) (hp : voicing g k j ξ ≠ 0) :
    selector spacing k ξ ≠ 0 ∧ threshold < ξ ∧ ‖ξ‖ ≤ ‖Slot.t0‖⁻¹ := by
  have : ∃ i, selector spacing k ξ • treble g i ξ ≠ 0 := by
    by_contra! hn
    exact hp (Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (hn i)))
  obtain ⟨i, hi⟩ := this
  have ht : treble g i ξ ≠ 0 := fun he => hi (by rw [he, smul_zero])
  have b := treble_window h ht
  rw [abs_of_pos hx] at b
  exact ⟨fun he => hi (by rw [he, zero_smul]), b⟩

/-! ## Painting a note

We have to turn each note into actual programming in the designated
reserve strip, with a frequency-dependent choice of speed.
-/

/-- Temporal frequency induced by streaming. -/
def stream (k : 𝓡) (j : Channel) (q : 𝓡) : 𝓡 :=
  pitchAt k j * speed q

/-- Frequency Jacobian (positive in programming range). -/
def pressure (k : 𝓡) (j : Channel) (q : 𝓡) : 𝓡 :=
  pitchAt k j * dirDerivWithin univ 1 speed q

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] in
theorem stream_pos (hk : k ∈ modes) (j q) : 0 < stream k j q :=
  mul_pos (pitchAt_pos hk _) (speed_pos _)

omit [MovingLoop.Tested] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem norm_stream (hk : k ∈ modes) (j q) : ‖stream k j q‖ = ‖speed q‖ := by
  rw [stream, norm_mul, norm_pitchAt hk, one_mul]

section

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested]

theorem deriv_stream (k j q) : HasDerivAt (stream k j) (pressure k j q) q := by
  rw [pressure, ← deriv_as_dirDerivWithin]
  exact (regular_speed.diff.differentiableAt univ_mem).hasDerivAt.const_mul _

theorem reg_stream {k q : X → 𝓡} (hk : RegularOn k S) (j) (hq : RegularOn q S) :
    RegularOn (fun x => stream (k x) j (q x)) S :=
  (reg_pitchAt hk j).mul (regular_speed.after hq)

theorem reg_pressure {k q : X → 𝓡} (hk : RegularOn k S) (j) (hq : RegularOn q S) :
    RegularOn (fun x => pressure (k x) j (q x)) S :=
  (reg_pitchAt hk j).mul ((regular_speed.cd uniqueDiffOn_univ _).after hq)

end

/-- A note contribution to reserve programming: its free-flight shifts
integrate voicing with the correct frequency Jacobian. -/
def paint (g : Clip) (k : 𝓡) (j : Channel) (x : 𝓡 × 𝓡) : 𝓒 :=
  pressure k j x.1 • (note k j x.2 * voicing g k j (stream k j x.1))

omit [SeparatedParameters.Params] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Capacity]
  [MovingLoop.Tested] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] in
theorem sweep_floor {ξ} (lo : threshold < ξ) : Real.exp 0.08 ≤ ‖ξ‖ :=
  calc
    _ ≤ Real.exp 0.1 := Real.exp_le_exp.mpr (by norm_num)
    _ = ‖(threshold : 𝓡)‖ := (by rw [threshold, norm_div, norm_ofNat_col, div_one, limit, norm_cpowN])
    _ ≤ _ := norm_mono threshold_pos.le lo.le

omit [MovingLoop.Tested] in
theorem paint_support (h : Tape g a) (hk : k ∈ modes)
    {j x} (hp : paint g k j x ≠ 0) : ReserveWindow x.1 := by
  have hn : voicing g k j (stream k j x.1) ≠ 0 := fun e => hp (by simp [paint, e])
  obtain ⟨hm, lo, hi⟩ := voicing_support h (stream_pos hk _ _) hn
  have low := sweep_floor lo
  rw [norm_stream hk] at low hi
  exact ⟨low, hi, selector_near spacing_pos hk (speed_pos _) j.val hm⟩

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Skyline] [SkylineLaw] in
theorem period_paint (hk : k ∈ modes) (j) :
    Periodic (paint g k j) (0, lap) := by
  intro x
  simp [paint, period_note hk]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem reg_paint (h : Tape g a) {k : X → 𝓡} {p : X → 𝓡 × 𝓡} (hk : RegularOn k S)
    (hm : MapsTo k S modes) (j) (hp : RegularOn p S) :
    RegularOn (fun x => paint g (k x) j (p x)) S :=
  (reg_pressure hk j hp.fst).smul
    ((reg_note hk j hp.snd).mul
      (reg_voicing h hk hm j (reg_stream hk j hp.fst)
        (fun _ hx => stream_pos (hm hx) _ _)))

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Skyline] [SkylineLaw] in
theorem disc_paint {γ : 𝓡 → Clip} (hd : Disc γ) (h : ∀ z, ‖z‖ < 1 → Tape (γ z) a)
    (k j x) : Disc (fun z => paint (γ z) k j x) :=
  (Disc.const _).smul ((Disc.const _).mul (disc_voicing hd h _ _ _))

theorem jet_paint (h : Tape g a) (hk : k ∈ modes) (j x) :
    JetBound (axis.prod axis).cap (paint g k j) x a := by
  by_cases hm : x.1 ∈ Icc 1 3
  · have hq : x.1 ∈ qBand.dom := qBand.Icc_dom
      (Icc_subset_Icc (show (1 : 𝓡) / 2 ≤ 1 by norm_num)
        (show (3 : 𝓡) ≤ 4 by norm_num) hm)
    have hp := stream_pos hk j x.1
    have js : JetBound {v | ‖v‖ ≤ 1} (stream k j) x.1 ‖stream k j x.1‖ :=
      ((JetBound.const _).mul (SkylineLaw.lab_cjet _ _ hq)).mono (by rw [stream, norm_mul])
    -- The Jacobian pays for the inverse frequency in the voicing estimate.
    have e : dirDerivWithin univ 1 (stream k j) = pressure k j := by
      rw [← deriv_as_dirDerivWithin]
      exact funext (fun q => (deriv_stream _ _ q).deriv)
    have jp := js.cd (v := 1) (by simp)
    rw [e] at jp
    refine ((jp.comp_fst (fun _ h => h.1)).smul
      (((jet_note hk j _).comp_snd (fun _ h => h.2)).mul
        (((jet_voicing h hk j hp).comp_ball js).comp_fst (fun _ h => h.1)))).mono ?_
    rw [one_mul, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hp.ne')]
  · have he : paint g k j =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_fst.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem hm)).mono
        (fun _ hy => not_ne_iff.mp fun hp => hy (paint_support h hk hp).mem)
    exact ((JetBound.const _).congr he).mono (by simpa using h.nonneg)

/-! ## Playback -/

/-- Convenient top of frequency integration. -/
def lid : 𝓡 := speed 3

abbrev spanFreq := uIcc threshold lid

section

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Capacity] [MovingLoop.Tested]

theorem lid_pos : 0 < lid := speed_pos _

theorem lid_large : ‖Slot.t0‖⁻¹ < ‖lid‖ :=
  SkylineLaw.reserve_end le_rfl

theorem span_pos : spanFreq ⊆ Ioi 0 :=
  ordConnected_Ioi.uIcc_subset threshold_pos lid_pos

end

def motion (f : 𝓡 × 𝓡 → 𝓒) (t s : 𝓡) : 𝓒 :=
  intervalIntegral qBand.lo qBand.hi (fun q => f (samplePoint t s q))

def response (f : 𝓡 × 𝓡 → 𝓒) (i : Channel) (t : 𝓡) : 𝓒 :=
  intervalIntegral 0 lap fun s => test curve i.val s • motion f t s

def toneAt (g : Clip) (k : 𝓡) (j : Channel) (t ξ : 𝓡) : 𝓒 :=
  wave (-t * ξ) * voicing g k j ξ

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] [SkylineLaw] in
theorem ni_toneAt (h : Tape g a) (hk : k ∈ modes) (j t) :
    NearlyInternalOn (toneAt g k j t) (Ioi 0) :=
  ((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave.mul
    (reg_voicing h (.const _) (fun _ _ => hk) j .id (mapsTo_id _)).ni

omit [MovingLoop.Tested] in
/-- Coverage of the assigned slice by the endpoints of the sweep. -/
theorem toneAt_support (h : Tape g a) (hk : k ∈ modes) {j t ξ} (p : 0 < ξ)
    (hx : toneAt g k j t ξ ≠ 0) :
    ξ ∈ Icc (stream k j qBand.lo) (stream k j qBand.hi) ∩ Icc threshold lid := by
  obtain ⟨_, lo, hi⟩ := voicing_support h p (mul_ne_zero_iff.mp hx).2
  refine ⟨⟨?_, ?_⟩, lo.le, ?_⟩
  · refine (col_lt p.le ?_).le
    rw [norm_stream hk]
    exact (SkylineLaw.reserve_start (show (1 : 𝓡) / 2 ≤ 1 by norm_num)).trans_le (sweep_floor lo)
  · refine (col_lt (stream_pos hk _ _).le ?_).le
    rw [norm_stream hk]
    exact hi.trans_lt (SkylineLaw.reserve_end (show (3 : 𝓡) ≤ 4 by norm_num))
  · exact (col_lt lid_pos.le (hi.trans_lt lid_large)).le

theorem motion_paint (h : Tape g a) (hk : k ∈ modes) (j t s) :
    motion (paint g k j) t s =
      note k j s * intervalIntegral threshold lid (toneAt g k j t) := by
  calc
    _ = intervalIntegral qBand.lo qBand.hi (fun q => pressure k j q •
        (note k j s * toneAt g k j t (stream k j q))) := by
      refine intervalIntegral_congr (fun q _ => ?_)
      dsimp only [paint, samplePoint]
      rw [note_flight, mul_assoc]; rfl
    _ = intervalIntegral (stream k j qBand.lo) (stream k j qBand.hi)
        (fun ξ => note k j s * toneAt g k j t ξ) :=
      intervalIntegral_substitution ordConnected_Ioi
        ((NearlyInternalOn.const _).mul (ni_toneAt h hk _ _))
        ((reg_stream (.const _) _ .id).ni) (fun _ _ => stream_pos hk _ _)
        (fun _ _ => (deriv_stream _ _ _).hasDerivWithinAt)
    _ = _ := by
      rw [← intervalIntegral_const_mul ((ni_toneAt h hk _ _).mono span_pos)]
      exact ((NearlyInternalOn.const _).mul (ni_toneAt h hk _ _)).intervalIntegral_eq_of_support
        ordConnected_Ioi (stream_pos hk _ _) (stream_pos hk _ _) threshold_pos lid_pos
        (fun _ hp hn => toneAt_support h hk hp (mul_ne_zero_iff.mp hn).2)

theorem response_paint (h : Tape g a) (hk : k ∈ modes) (j i t) :
    response (paint g k j) i t =
      intervalIntegral threshold lid (fun ξ => chords k i j * toneAt g k j t ξ) := by
  rw [intervalIntegral_const_mul ((ni_toneAt h hk _ _).mono span_pos), chords_eq,
    ← intervalIntegral_mul_const (((regular_test _).smul (reg_note (.const _) _ .id)).ni.onSet)]
  refine intervalIntegral_congr (fun s _ => ?_)
  rw [motion_paint h hk, smul_mul_assoc]

/-! ## Adding up the responses -/

def chord (g : Clip) (k : 𝓡) (p : 𝓡 × 𝓡) : 𝓒 := ∑ j, paint g k j p

def music (g : Clip) (p : 𝓡 × 𝓡) : 𝓒 := isum modeMin modeMax (fun k => chord g k p)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem reg_chord (h : Tape g a) {k : X → 𝓡} {p : X → 𝓡 × 𝓡} (hk : RegularOn k S)
    (hm : MapsTo k S modes) (hp : RegularOn p S) :
    RegularOn (fun x => chord g (k x) (p x)) S :=
  RegularOn.sum fun _ _ => reg_paint h hk hm _ hp

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Capacity] [MovingLoop.Tested] in
theorem ni_motion {f} (hf : Regular f) (t) : NearlyInternal (motion f t) :=
  NearlyInternalOn.intervalIntegral_const
    (hf.after (reg_point (.const _) RegularOn.id.fst RegularOn.id.snd)).ni

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem motion_chord (h : Tape g a) (hk : k ∈ modes) (t s) :
    motion (chord g k) t s = ∑ j, motion (paint g k j) t s :=
  intervalIntegral_sum fun j _ => (reg_paint h (.const _) (fun _ _ => hk) j
    (reg_point (.const _) (.const _) .id)).ni

theorem response_chord (h : Tape g a) (hk : k ∈ modes) (i t) :
    response (chord g k) i t = intervalIntegral threshold lid fun ξ =>
      selector spacing k ξ • (wave (-t * ξ) * treble g i ξ) := by
  calc
    _ = ∑ j, response (paint g k j) i t := by
      unfold response
      simp_rw [motion_chord h hk, Finset.smul_sum]
      exact intervalIntegral_sum fun j _ =>
        ((regular_test _).ni.smul
          (ni_motion (reg_paint h (.const _) (fun _ _ => hk) j .id) t)).onSet
    _ = _ := by
      simp_rw [response_paint h hk]
      rw [← intervalIntegral_sum (fun j _ => ((NearlyInternalOn.const (chords k i j)).mul
        (ni_toneAt h hk j t)).mono span_pos)]
      refine intervalIntegral_congr fun ξ _ => ?_
      simp_rw [toneAt, mul_left_comm _ (wave _), ← Finset.mul_sum]
      rw [chords_voicing hk, mul_smul_comm]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem motion_music (h : Tape g a) (t s) :
    motion (music g) t s = isum modeMin modeMax (fun k => motion (chord g k) t s) :=
  intervalIntegral_isum (g := fun q k => chord g k (samplePoint t s q))
    (reg_chord h RegularOn.id.snd (fun _ he => he.2)
      (reg_point (.const _) (.const _) RegularOn.id.fst)).ni

/-- Restoring the selector partition; exchange of integrals and the
subpower sum uses joint NI including the mode index. -/
theorem response_music (h : Tape g a) (i t) :
    response (music g) i t = intervalIntegral threshold lid fun ξ => wave
      (-t * ξ) * treble g i ξ := by
  calc
    _ = isum modeMin modeMax (fun k => response (chord g k) i t) := by
      have n : NearlyInternalOn (fun p => motion (chord g p.2) t p.1) (uIcc 0 lap ×ˢ modes) :=
        NearlyInternalOn.intervalIntegral_const (reg_chord h RegularOn.id.fst.snd (fun _ hp => hp.1.2)
          (reg_point (.const _) RegularOn.id.fst.fst RegularOn.id.snd)).ni
      refine Eq.trans ?_ (intervalIntegral_isum
        (g := fun s k => test curve i.val s • motion (chord g k) t s)
        (((regular_test _).ni.after NearlyInternalOn.id.fst).smul n))
      refine intervalIntegral_congr (fun s hs => ?_)
      rw [motion_music h, isum_smul (n.holdLeft hs)]
    _ = isum modeMin modeMax (fun k => intervalIntegral threshold lid fun ξ =>
        selector spacing k ξ • (wave (-t * ξ) * treble g i ξ)) :=
      isum_congr (fun _ hk => response_chord h hk i t)
    _ = _ := by
      have n : NearlyInternalOn (fun p => selector spacing p.2 p.1) (spanFreq ×ˢ modes) :=
        (reg_selector _ RegularOn.id.snd (fun _ hp => hp.2) RegularOn.id.fst
          (fun _ hp => span_pos hp.1)).ni
      refine (intervalIntegral_isum (g := fun ξ k => selector spacing k ξ •
        (wave (-t * ξ) * treble g i ξ)) (n.smul ?_)).symm.trans ?_
      · exact ((NearlyInternalOn.const _).mul NearlyInternalOn.id.fst).wave.mul
          ((regular_treble h _).ni.after NearlyInternalOn.id.fst)
      · refine intervalIntegral_congr (fun ξ hξ => ?_)
        refine (isum_linear (n.holdLeft hξ)
          (.toSpanSingleton _ _ (wave (-t * ξ) * treble g i ξ))).trans ?_
        simp [isum_selector]

/-! ## Regularity and analyticity of the programming -/

theorem jet_chord (h : Tape g a) (hk : k ∈ modes) (p) :
    JetBound (axis.prod axis).cap (chord g k) p a :=
  JetBound.sum h.nonneg (fun _ _ => jet_paint h hk _ _)

theorem good_music (h : Tape g a) :
    Regular (music g) ∧ ∀ p, JetBound (axis.prod axis).cap (music g) p a := by
  have hd : DiscRegion 𝓡 univ (axis.prod axis).cap :=
    ⟨(axis.prod axis).cap_mem, by intros; trivial⟩
  obtain ⟨hr, hj⟩ := regularOn_cjet_isum (f := fun p k => chord g k p)
    (a := modeMin) (b := modeMax) hd
    (reg_chord h RegularOn.id.snd (fun _ hp => hp.2) RegularOn.id.fst).ni
    (fun _ hk => reg_chord h (.const _) (fun _ _ => hk) .id)
    (fun _ hk p _ => jet_chord h hk p)
  exact ⟨hr, fun p => (hj p trivial).mono
    (mul_le_of_le_one_left h.nonneg norm_size)⟩

theorem disc_music {γ : 𝓡 → Clip} (hd : Disc γ) (h : ∀ z, ‖z‖ < 1 → Tape (γ z) a)
    (p) : Disc (fun z => music (γ z) p) := by
  unfold music
  refine (BDisc.isum (A := a) (fun k hk => Disc.bdisc ?_ ?_) (fun z hz =>
    (reg_chord (h z hz) .id (mapsTo_id modes) (.const p)).ni)).disc
  · exact Disc.sum _ (fun j _ => disc_paint hd h k j p)
  · exact fun z hz => (jet_chord (h z hz) hk p).norm

omit [MovingLoop.Wind] [MovingLoop.Room] [MovingLoop.Tested] [Skyline] [SkylineLaw] in
theorem period_music : Periodic (music g) (0, lap) :=
  fun p => isum_congr (fun _ hk => Finset.sum_congr rfl (fun j _ => period_paint hk j p))

omit [MovingLoop.Tested] in
theorem music_window (h : Tape g a) {p} (hp : music g p ≠ 0) :
    ReserveWindow p.1 := by
  by_contra hn
  refine hp ((isum_congr ?_).trans (isum_zero _ _))
  intro k hk
  exact Finset.sum_eq_zero fun j _ =>
    not_ne_iff.mp fun he => hn (paint_support h hk he)

/-- Realified programming from our complex music. -/
def encode (g : Clip) : Seed :=
  TrigonometricField.build _ (fun p => music g p + star (music g p))

theorem encode_eq (h : Tape g a) (p) : encode g p = music g p + star (music g p) := by
  obtain ⟨r, j⟩ := good_music h
  exact TrigonometricField.build_apply
    ⟨(r.add r.star).onSet, _, fun q _ => (j q).add (j q).star⟩ ⟨trivial, trivial⟩

theorem usable (h : Tape g a) : Usable (encode g) a where
  norm := by
    refine TrigonometricField.norm_le (fun p _ => ?_)
    rw [encode_eq h]
    have j := (good_music h).2 p
    exact (j.add j.star).norm.trans (max_le le_rfl le_rfl)
  period := fun p => by rw [encode_eq h, encode_eq h, period_music]
  window q X hp := music_window h (p := (q, X))
    (fun e => hp (by rw [encode_eq h, e, star_zero, add_zero]))

theorem rig_encode (a) : RigOn encode {g | Tape g a} := by
  intro γ hd h
  apply TrigonometricField.disc_iff.mpr
  intro p _
  have dm := disc_music hd h p
  exact (dm.add dm.star).congr fun z hz => (encode_eq (h z hz) p).symm

theorem realize (h : Tape g a) (i t) :
    sweep (encode g) i.val t = listen lid g i t := by
  rw [listen, ← response_music h]
  let L : 𝓒 →L[𝓡] 𝓡 := (2 : 𝓡) • cre
  have n := ((regular_test i.val).ni.smul (ni_motion (good_music h).1 t)).mono
    (subset_univ (uIcc 0 lap))
  change _ = L (intervalIntegral 0 lap _)
  rw [← intervalIntegral_clm n]
  refine intervalIntegral_congr fun s _ => ?_
  have nq : NearlyInternalOn (fun q => music g (samplePoint t s q)) (uIcc qBand.lo qBand.hi) :=
    ((good_music h).1.after (reg_point (.const _) (.const _) .id)).ni
  rw [map_smul, motion, ← intervalIntegral_clm nq, smul_eq_mul]
  refine congrArg (_ * ·) (intervalIntegral_congr (fun q _ => ?_))
  change cre (encode g (samplePoint t s q)) = 2 * cre (music g (samplePoint t s q))
  rw [encode_eq h, map_add, cre_star, two_mul]

theorem hushed (h : Tape g a) : Hushed g (encode g) a := by
  intro i t
  simp_rw [realize h i]
  exact jet_dropped h lid_pos lid_large i t

end Audio

end HarmonicTransfer.FreeFlightSignal

namespace HarmonicTransfer.FreeFlightSignal
open Audio Analysis.AsymptoticField

public theorem synthesize :
    WStep (MovingLoop.Room MovingLoop.Tested SkylineLaw) (Synth : SynthLaw) := by
  apply Filter.Eventually.of_forall
  intro p
  intros
  let s : Synth := ⟨encode⟩
  exact ⟨s, fun h => ⟨usable h, hushed h⟩, rig_encode⟩

end HarmonicTransfer.FreeFlightSignal

end

end OAI.MathematicalPhysics.NavierStokes
