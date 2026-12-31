module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Flare
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Playback
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CabinetEncore
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Summit
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.HarmonicSynthesis
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Assemble
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.DescendJet

/-! # Two station windows

Obtain a packet rental and book ascent synthesis, both with wave extraction.

The station rates can be read right after `Side`. They are powers
of the ambient base, with indices offset just a little from
`signal` (packet spacing exponent). The station funding calculation
(`establish`) uses the two expansion scales from synthesis; the
smaller, spatial one is also used for sharp motion in Minus.
Budget calculations are done on each side; note that synthesis
overhead with exponent (`synthExp`) costs only a factor `p.B 0`
on the exponents.

* `supply` sets up the lenses and packet administration.
  We included room to insert arbitrarily small seats (down to
  the margin requirement).
* `shine`: extract from a paid run. Criteria apply to stations on
  both sides; in Main they work also for the ascent booth. Then use:
  * `Aurora.vest`: guard protection in Main.
  * `Aurora.twirl`: in Minus use the extra purely-spatial station
    budget to protect by twists.
* Final steps `opening`, `small_rental`, `deploy`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Metric Set Filter

namespace StableCascade.Atlas
open Analysis.AsymptoticField ISynth LocalizedVorticity Lens
open Main MemoryGeometry

/-! ## Rates on each side -/

abbrev Side := ResponseSwitch.Phase

namespace Side

abbrev either {α} (s : Side) (a b : α) : α :=
  match s with
  | .late => a
  | .early => b

abbrev minus : Side := .late
abbrev main : Side := .early

variable (s : Side)

abbrev signal : ℚ := s.either 146 214
abbrev fee : ℚ := s.either 145.5 213.5

abbrev coreIndex : ℚ := s.either 219 219.5
abbrev rateIndex : ℚ := s.either 145.2 212

variable [p : Params]

-- Pocket budgets: geometric amplitude, geometric cost, optical,
-- then final payment.
abbrev span := p.S (s.signal - 0.05)
abbrev geom := p.S (s.signal - 0.1)
abbrev optic := p.S (s.signal - 0.3)
abbrev pulse := p.S s.fee

-- Station input and device costs. Purely spatial capability lies
-- strictly between input and joint expansion scales.
abbrev input := p.S (s.signal - 0.2)
abbrev space := p.S (s.either 145.76 213.76)
abbrev joint := p.S (s.either 145.75 213.75)

-- Inner exclusion exponent in the exterior sleeve.
abbrev garage := s.either (1e100 * (p.S 220 - p.S 1040)) (p.S 235)

-- Extraction: command core, compact support, radial precision, export price.
abbrev aperture := p.S s.coreIndex
abbrev cover := p.S 218.5
abbrev radial := p.S (s.either 145.75 216)
abbrev rate := p.S s.rateIndex

variable [Scale]

abbrev radius (i : ℕ) : ℝ := (Root.system i).outer s

abbrev period (i : ℕ) := (Root.system i).L
abbrev workspace := scalePower (p.S 219)

abbrev station (i : ℕ) (D : PotentialSynthesis.Device) : Lens.Station where
  device := D
  L := period i
  P := scalePower s.pulse i
  spatial := scalePower s.space i
  r := s.radius i
  W := workspace i
  N := scalePower s.input i
  H := scalePower s.joint i
  cost := scalePower (s.optic / 10 ^ 6) i

abbrev error (i : ℕ) (D : PotentialSynthesis.Device) := scalePower s.pulse i * D.ε

structure Keeps (D : RepresentativeSequence PotentialSynthesis.Device) : Prop where
  loss : (fun i => (D i).L) ≼ scalePower 0
  rapid : Rapid (fun i => s.error i (D i))
  funded : Ev i, (s.station i (D i)).Funded PotentialSynthesis.synthExp

/-! ## Setting up stations, supplying packet caps -/

variable [Separated p]

theorem scale {i : ℕ} [Funded i] :
    1 ≤ s.radius i ∧ s.radius i ≤ workspace i ∧ workspace i ≤ scalePower s.input i ∧
      scalePower s.input i ≤ scalePower s.joint i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases s <;> bank []

theorem establish (hd : PotentialSynthesis.synthExp ≤ p.B 0) :
    ∃ D, s.Keeps D := by
  have hc : Ev i, 1 ≤ s.radius i ∧ s.radius i ≤ workspace i ∧ s.radius i ≤ scalePower s.input i ∧
      workspace i ≤ scalePower s.joint i ∧ scalePower s.input i ≤ scalePower s.joint i := by
    filter_upwards [eventually_funded] with i hi
    obtain ⟨a, b, c, e⟩ := s.scale (i := i)
    exact ⟨a, b, b.trans c, c.trans e, e⟩
  obtain ⟨D, hL, he, hg⟩ := PotentialSynthesis.synthesis _ _ _ _ hc (polyGrowth_scalePower _)
  rw [← scalePower_zero] at hL
  refine ⟨D, hL, (polyGrowth_scalePower s.pulse).mul_rapid he, ?_⟩
  filter_upwards [eventually_funded, hg, hL.lt_scalePower (p.S_pos 219)] with i hi hg hl
  have pay (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 ≤ c) :
      c * ((D i).L * scalePower a i ^ PotentialSynthesis.synthExp) ^ 3 ≤
        c * (workspace i * scalePower (a * p.B 0) i) ^ 3 := by
    have hn := zero_le_one.trans hg.one_le
    have hp := scalePower_pos a i
    have hw : 0 < workspace i := scalePower_pos ..
    gcongr
    · exact (le_abs_self _).trans hl.le
    · simpa only [scalePower_mul_natCast, Pi.pow_apply] using
        scalePower_mono (mul_le_mul_of_nonneg_left hd ha) i
  obtain ⟨hr, hw, hn, hh⟩ := s.scale (i := i)
  refine ⟨hg, ⟨hr, hw, hr.trans (hw.trans hn), max_le hh (hn.trans hh)⟩,
    PotentialSynthesis.synthExp_pos.ne',
    ?_, ?_, ?_, ?_⟩
  · apply (pay _ (p.S_pos _).le _ (by norm_num)).trans
    cases s <;> bank []
  · rw [max_eq_left hn]
    apply (pay _ (p.S_pos _).le _ (by norm_num)).trans
    cases s <;> bank []
  · exact one_le_scalePower (p.S_pos _).le i
  · bank []

abbrev margin (i : ℕ) := (Root.system i).margin

abbrev payBase (i : ℕ) (D : PotentialSynthesis.Device) :=
  (s.station i D).budget 0 (closedBall 0 (s.radius i))

-- Capstan data for a single side. `caps` is written out to see
-- that the caps' N and payment uniformly use `signal` and `fee`,
-- anticipating the case split in `opening`.
abbrev caps (i : ℕ) (D : PotentialSynthesis.Device) (d : ℕ) : Caps where
  L := period i
  V := (Root.system i).V
  N := scalePower (p.S s.signal) i
  M := (Root.system i).M
  E0 := (Root.system i).E0
  depth := max 100 d
  outer := s.radius i
  proxyRad := (Root.system i).proxyRad s
  pay := s.payBase i D

abbrev reel (i : ℕ) (D : PotentialSynthesis.Device) : Reel where
  m := margin i
  raw z R :=
    -- Last parameters overwritten in Reel.rig
    (s.station i D).rig z (R * margin i ^ 10) 0 0 0 0

section Point
variable {i : ℕ} {D : PotentialSynthesis.Device}

omit [Separated p] in
theorem clean_pose {f g} (h : (s.payBase i D).pose f g) : (s.station i D).Snapshot f g := by
  simpa only [sub_zero, add_zero] using
    (show (s.station i D).Snapshot (fun x => f (x - 0) + 0) (fun x => g (x - 0) + 0) from h)

omit [Separated p] in
theorem sup {x} (hx : x ∈ (s.payBase i D).S) : ‖x‖ ≤ 8 * workspace i := by
  simpa using (show ‖x + 0‖ ≤ _ from hx)

variable [Funded i] (d : ℕ)

theorem core (h : (s.station i D).Good) : (s.caps i D d).Core where
  paid := h.pay ..
  L := rfl
  round := rfl
  supports := fun _ hx =>
    mem_closedBall_zero_iff.mpr ((s.sup hx).trans (by bank []))
  radial hh x := ((s.clean_pose hh).radial x).trans (inv_le_one_of_one_le₀
    (one_le_scalePower (p.S_pos _).le i))
  outer := by constructor <;> cases s <;> bank []
  space := by constructor <;> bank []
  pay := by
    rw [show (s.caps i D d).pay.P = (s.station i D).P from rfl]
    constructor <;> cases s <;> bank []
  proxy := by
    rw [show (s.caps i D d).pay.P = (s.station i D).P from rfl]
    constructor <;> cases s <;> bank []
  M := ⟨by bank [], by cases s <;> bank []⟩
  N := ⟨one_le_scalePower (p.S_pos _).le i, by cases s <;> bank []⟩
  E0 := by constructor <;> bank []
  V := by bank []
  min_depth := le_max_left ..

theorem nice : (s.reel i D).Good (s.caps i D d) where
  margin := ⟨by bank [], by cases s <;> bank []⟩
  outer := by cases s <;> bank []
  fits := ⟨le_rfl, by rw [norm_zero, zero_add]; cases s <;> bank []⟩
  shift {z R} _ _ h :=
    Station.translate (s := s.station i D) (c := z)
      (A := closedBall 0 ((s.reel i D).seat R)) h (add_zero _)
      (fun x hx => by simpa using hx)

variable {z : R3} {R E : ℝ} {B : Set R3}

theorem rig (h : (s.station i D).Good) (hc : (s.reel i D).Clears (s.caps i D d) z R E B) :
    let r := (s.reel i D).rig (s.caps i D d) z R
    r.Good ((s.caps i D d).cell E B) ∧
    r.Does (scalePower (100 * s.geom) i) (scalePower (s.optic / 10 ^ 6) i) ∧
    R ∈ Icc 1 (scalePower s.span i) ∧
    1 ≤ r.scope ∧ r.scope ≤ scalePower s.geom i ∧
      1 ≤ r.margin ∧ r.margin ≤ r.scope ∧ r.scope * r.margin ^ 9 ≤ r.seat := by
  intro r
  obtain ⟨hr, hz⟩ := hc.fits
  have hs : 1 ≤ (s.reel i D).seat R := by bank [hr]
  have hz' : (s.reel i D).seat R + ‖z‖ < (s.station i D).r := (add_comm ..).trans_lt hz
  have hw : (s.reel i D).work z R ≤ 10 * (s.station i D).W := by cases s <;> bank [hs, hz]
  refine ⟨?_, ?_, ⟨hr, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.valid rfl hs hz' le_rfl hw hc.badge
  · exact h.does (by cases s <;> bank []) le_rfl hz'
  all_goals cases s <;> bank [hr, hz]

end Point

/-- Extend a station at every finite request depth, provisioning rigs
for qualified seats. -/
theorem supply {D} (h : s.Keeps D) :
    ∀ d, ReelScale (fun i => s.caps i (D i) d) (fun i => s.reel i (D i))
      s.span s.geom s.optic s.pulse := by
  intro d
  have hg : Ev i, (s.station i (D i)).Good := h.funded.mono fun _ hi => ⟨_, hi⟩
  have mar : ∃ e, 0 < e ∧ Ev i, scalePower e i ≤ margin i := by
    refine ⟨p.S 1040, p.S_pos _, ?_⟩
    filter_upwards [eventually_funded] with i hi
    bank []
  refine
    { core := ?_
      grows_M := Grows.of_Npow (p.S_pos 265)
      poly := polyGrowth_scalePower Expo.visc
      depth := ⟨_, Eventually.of_forall fun _ => rfl⟩
      good := ?_
      pocket := ?_ }
  · filter_upwards [eventually_funded, hg] with i hi h using s.core d h
  · filter_upwards [eventually_funded] with i hi using s.nice d
  intro z R E B hc
  have hr := ((eventually_funded.and hg).and hc).mono fun i hi =>
    letI := hi.1.1
    s.rig d hi.1.2 hi.2
  have lo i : 1 ≤ scalePower (p.S s.signal) i := one_le_scalePower (p.S_pos _).le i
  have hi := scalePower_mono (show p.S s.signal ≤ s.span by cases s <;> separate)

  have gap : Ev i, scalePower (10 ^ 12 * s.pulse) i ≤ E i :=
    hc.mono fun i he => le_trans (scalePower_mono (by cases s <;> separate) i) he.allows.1
  refine
    { size := ?_
      large := ⟨_, by cases s <;> separate, gap⟩
      poly := polyGrowth_scalePower Expo.visc
      pos := p.S_pos _
      opt := by cases s <;> separate
      final := by cases s <;> separate
      gap := gap
      main := Eventually.of_forall fun i =>
        ⟨lo i, scalePower_mono (by cases s <;> separate) i⟩
      cell := ?_
      good := hr.mono fun _ hi => hi.1
      seat := hr.mono fun _ hi => hi.2.2.2
      margin := mar
      pay := Eventually.of_forall fun _ => rfl
      does := hr.mono fun _ hi => hi.2.1
      width := p.S_pos _
      base := Eventually.of_forall hi
      power_le_N := Grows.of_Npow (p.S_pos _)
      radius := hr.mono fun _ hi => hi.2.2.1
      within := Eventually.of_forall fun _ => le_rfl
      speed := Eventually.of_forall fun i => ⟨lo i, hi i⟩ }
  · filter_upwards [eventually_funded, hc] with i hf he
    have e : 1 ≤ E i :=
      (show 1 ≤ (s.caps i (D i) d).E0 by bank []).trans he.allows.1
    refine ⟨?_, ?_, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals bank [e, he.allows.1, he.allows.2]
  · filter_upwards [eventually_funded, hc] with i hf he
    constructor <;> cases s <;> bank [he.allows.1]

abbrev tab (D : RepresentativeSequence PotentialSynthesis.Device) (i : ℕ) := s.payBase i (D i)

end Side

/-! ## Emitting a wave

* Pay for the actual wave coefficients using the synthesis stencil:
  a fixed linear map times finitely many velocity time-series.
* Pass through to a wave, then to an exterior protecting motion
  on the sharp annulus. (We use unperiodized space here.)
* Two applications: immediate on the guard band; and, with an extra
  pose constraint (real twist), recovering sharp *twist jets*
  by interpolation. This one is used in Minus. To this end the
  pose carries an extra purely-spatial jet estimate, cheaper than
  the space-time one used in synthesis.
-/

namespace Extraction
open StableCascade Program
open scoped FastCol

/-! ### From a real wave to a command -/

theorem outside_represents [Scale] {a b : RepresentativeSequence ℝ} {a₀ b₀ t : 𝓡}
    (ha : Represents a a₀) (hb : Represents b b₀) (h : t ∉ Ioo a₀ b₀) :
    ∃ z, Represents z t ∧ ∀ i, z i ∉ Ioo (a i) (b i) := by
  rcases le_or_gt t a₀ with ht | ht
  · have hz := (represents_reprSeq t).min ha
    rw [min_eq_left ht] at hz
    exact ⟨_, hz, fun i hi => (min_le_right ..).not_gt hi.1⟩
  · have hz := (represents_reprSeq t).max hb
    rw [max_eq_left (not_lt.mp fun he => h ⟨ht, he⟩)] at hz
    exact ⟨_, hz, fun i hi => (le_max_right ..).not_gt hi.2⟩

/-- A real wave automatically produces a command.
Activity includes exact support on the open interval; no collars needed. -/
theorem emit [Scale] {w : RepresentativeSequence SeedWave}
    {a b r R : RepresentativeSequence ℝ} {c : ℝ} {a₀ b₀ : 𝓡}
    (hw : Ev i, (w i).Nice (r i) (R i) (scalePower c i) (a i) (b i))
    (ha : Represents a a₀) (hb : Represents b b₀) :
    ∃ u, Emits w u ∧ TwoRegionControl.Active a₀ b₀ u (Real.exp c) := by
  obtain ⟨u, hu, hj⟩ := jetNorm_descend 𝓡 (Col (VJet 2)) (g := fun i => (w i).P)
    (a := c) (r := -c) (σ := 2) (fun k => hw.mono fun i hi t => by
      rw [scalePower_neg]; exact hi.pjet k t)
  refine ⟨u, hu.repOn, hu.regOn, ?_, ?_⟩
  · simpa only [closedBall, dist_zero_right, Real.exp_neg] using hj
  intro t ne
  by_contra ht
  obtain ⟨z, hz, e⟩ := outside_represents ha hb ht
  apply ne
  exact ((hu.repOn trivial hz).congr (hw.mono fun i hi => (hi.quiet (e i)).2)).eq .zero

open AsymptoticSynthesis
open scoped FastVector FastVJet

/-- Ordinary prices: pulse bound, workspace, compact support,
seat radius (up to factor 10), radial precision. -/
structure Window (p : ControlBudget) (r R D H : ℝ) : Prop where
  pulse : 1 ≤ p.P
  harmonic : p.A ⊆ PotentialSynthesis.HarmOn (ball 0 r)
  compact : p.S ⊆ closedBall 0 R
  seat : p.seat ⊆ closedBall 0 (10 * D)
  radial {f g} : p.pose f g → ∀ x, |‖f x‖ - ‖x‖| ≤ H⁻¹

section Real

/-! ### At one scale -/

variable {p : ControlBudget} {a b r R D H : ℝ} {u w : ℝ → R3 → R3}

def overhead (σ : RealStencil) := max 2 (‖σ.K‖ * Fintype.card σ.ι * 2)

def seed (σ : RealStencil) (w : ℝ → R3 → R3) : SeedWave :=
  ⟨w, fun t => σ.K (fun a => w t (σ.point a))⟩

theorem seed_nice (σ : RealStencil) (h : p.PaidBy a b u w) (hp : Window p r R D H)
    (hr : 1 ≤ r) (he : p.ε ≤ 1) {Q} (hq : overhead σ * p.P ≤ Q) :
    (seed σ w).Nice r R Q a b := by
  have hw := h.wave_field
  have pp : 0 < p.P := zero_lt_one.trans_le hp.pulse
  rw [overhead, max_mul_of_nonneg _ _ pp.le, max_le_iff, mul_assoc, mul_assoc] at hq
  obtain ⟨hj, hq⟩ := hq
  have hq' : Q⁻¹ ≤ p.P⁻¹ := inv_anti₀ pp (by linarith)
  have jet (k z) : JetBoundAt k 2 Q⁻¹ (Function.uncurry w) z (2 * p.P) :=
    ((hw.jet k z).shrink hq').weaken (by linarith [hp.pulse])
  refine ⟨fun k z => (jet k z).weaken hj, ?_, hw.div,
    fun t => σ.read hr (hp.harmonic (h.wave_score.allowed t)), ?_, ?_⟩
  · intro k t
    have slices (i : σ.ι) :
        JetBoundAt k 2 Q⁻¹ (fun s => w s (σ.point i)) t (2 * p.P) :=
      (jet k (t, _)).slice_left
    refine ((JetBoundAt.pi slices).map σ.K).weaken ?_
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · exact fun _ _ hx => hw.supp _ _ fun hm => hx.not_ge (by simpa using hp.compact hm)
  · intro t ht
    have h0 := hw.rest t ht
    refine ⟨h0, ?_⟩
    change σ.K (fun _ => w t _) = 0
    rw [h0]
    exact σ.K.map_zero

/-- One-scale witnesses: the paid wave, the extracting tether (and
its promises for descent via sharp synthesis), and velocity agreement. -/
structure Kit (p : ControlBudget) (a b r R D H Q : ℝ) (u : ℝ → R3 → R3)
    (w : SeedWave) (F : Motion) : Prop where
  fee : p.PaidBy a b u w.V
  nice : w.Nice r R Q a b
  chord : p.Tether a b F
  input : PotentialSynthesis.Device.Input R p.P F
  radial (t x) : |‖F t x‖ - ‖x‖| ≤ H⁻¹
  close (t) {x} : 20 * D < ‖x‖ → ‖x‖ < r →
    ‖F.velocity t x - (w.P t).eval x‖ ≤ p.ε

theorem kit {Q}
    (hp : Window p r R D H) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : p.Paid a b u) (σ : RealStencil)
    (hr : 1 ≤ r) (hd : 1 ≤ D) (hh : 1 ≤ H) (he : p.ε ≤ 1)
    (hq : overhead σ * p.P ≤ Q) :
    ∃ w F, Kit p a b r R D H Q u w F := by
  obtain ⟨w, f⟩ := h
  obtain ⟨F, c, tr⟩ := f.tether
  have nice := seed_nice σ f hp hr he hq
  have start : ∀ t ≤ 0, F t = id :=
    fun t ht => c.rest t (fun h => h.1.not_ge (ht.trans ha))
  have stop : ∀ t, 1 ≤ t → F t = id :=
    fun t ht => c.rest t (fun h => h.2.not_ge (hb.trans ht))
  have move : F.IsMove := ⟨start, fun t h => (stop t h).trans (stop _ le_rfl).symm⟩
  refine ⟨seed σ w, F, f, nice, c, ⟨move, (c.supp.mono hp.compact).ball_of_closedBall, c.bound⟩,
    fun t => hp.radial (c.pose t), ?_⟩
  -- The tether sees the reference velocity off the seat; here we
  -- strike out the label exception on a slightly smaller annulus.
  intro t x hx hx'
  have ns : F.symm t x ∉ p.seat := by
    intro h
    have hs : ‖F.symm t x‖ ≤ 10 * D := by simpa using hp.seat h
    have h' := le_of_abs_le (hp.radial (c.pose t) (F.symm t x))
    rw [Motion.apply_symm_apply] at h'
    linarith [inv_le_one_of_one_le₀ hh]
  have e := tr t _ ns
  rw [Motion.apply_symm_apply] at e
  rw [e, ← nice.core _ hx']
  exact (f.error.jet 0 (t, x)).norm_le

end Real

/-! ### Extraction -/

open Side hiding joint

variable [Scale] {seat core : ℝ}

abbrev shell (seat core : ℝ) : Set AsymptoticVector3 :=
  {x | Real.exp seat < ‖x‖ ∧ ‖x‖ < Real.exp core}

theorem shell_bounds {x : AsymptoticVector3} {y : RepresentativeSequence R3}
    (hy : VRep y x) (hx : x ∈ shell seat core) :
    Ev i, 20 * scalePower seat i < ‖y i‖ ∧ ‖y i‖ < scalePower core i := by
  have lo : scalePower seat ≺ mag y :=
    smaller_iff_not_growth.mpr (fun h => hx.1.not_ge
      (hy.norm_le_exp_iff.mpr (growth_mag.mp h)))
  have lo' := (growth_const (20 : ℝ)).mul_scalePower (Growth.refl (scalePower seat))
  rw [zero_add] at lo'
  filter_upwards [(lo'.trans_smaller lo).lt, (hy.norm_lt_exp_iff.mp hx.2).lt] with i h h'
  exact ⟨(le_abs_self _).trans_lt
    (by simpa using h), by simpa [abs_of_pos (scalePower_pos ..)] using h'⟩

section

variable [P : Params]

/-- Extraction criteria: from a payment through the window,
we'll obtain the wave and a sharp protecting motion. -/
structure Sky (s : Side) (p : RepresentativeSequence ControlBudget) : Prop where
  fee : (fun i => (p i).P) ≼ scalePower s.pulse
  open_ : Ev i, Window (p i) (scalePower s.aperture i) (scalePower cover i)
    (scalePower s.garage i) (scalePower s.radial i)
  rapid : Rapid (fun i => (p i).ε)

/-- Transfer to the sharp shell and witness by real protecting poses.
We retain the representatives to transfer *extra* features on Minus. -/
structure Aurora (s : Side) (p : RepresentativeSequence ControlBudget)
    (a₀ b₀ : 𝓡) (v₀ : Wave 2) (F : RepresentativeSequence Motion) (m : Travel) : Prop
    extends Request s.rate (cpowN cover) m, Projects F m where
  poses : Ev i, ∀ t, (p i).pose (F i t) ((F i).symm t)
  rest {t} : t ∉ Ioo a₀ b₀ → m.f t = id
  fwd : joint s.rate m.f
  bwd : joint s.rate m.b
  wave (t) : ∀ x ∈ shell s.garage s.aperture, VJet.ceval (v₀ t) x = m.v t x
  radial_le (t x) : ‖clen (m.f t x) - clen x‖ ≤ Real.exp (-s.radial)

variable [Separated P] {s : Side} {p : RepresentativeSequence ControlBudget}

/-- Station prices meet the criteria. -/
theorem sky {D} (h : s.Keeps D) : Sky s (s.tab D) := by
  refine ⟨Growth.refl _, ?_, h.rapid⟩
  filter_upwards [eventually_funded] with i hi
  have sup : (s.tab D i).S ⊆ closedBall 0 (scalePower cover i) := fun _ hx =>
    mem_closedBall_zero_iff.mpr ((s.sup hx).trans (by bank []))
  refine ⟨one_le_scalePower (P.S_pos _).le i, ?_, sup,
    closedBall_subset_closedBall (by cases s <;> bank []),
    fun hx x => ((s.clean_pose hx).radial x).trans (by cases s <;> bank [])⟩
  exact Station.allowed_subset_HarmOn (by cases s <;> bank [])

/-- Read the wave and get protection on the sharp shell;
this gives a flare with any output specification we can certify
from that data. -/
theorem shine [HarmTheory] [HarmCol] (sky : Sky s p)
    {protect : 𝓡 → 𝓡 → Wave 2 → Prop}
    (finish : ∀ {a b v F m}, Aurora s p a b v F m → protect a b v) :
    Flare s.coreIndex s.rateIndex protect p := by
  intro a b a₀ b₀ u ha hb hu
  have garage : 0 ≤ s.garage := by cases s <;> separate
  have pos : 0 ≤ s.pulse := (P.S_pos _).le
  have slack : 3 * s.pulse < s.rate := by cases s <;> separate
  obtain ⟨σ⟩ := real_stencil_exists
  have hg := ((growth_const (overhead σ)).mul_scalePower sky.fee).lt_scalePower
    (show 0 + s.pulse < s.rate by linarith only [slack, pos])
  have hex : Ev i, ∃ w F, Kit (p i) (a i) (b i) (scalePower s.aperture i) (scalePower cover i)
      (scalePower s.garage i) (scalePower s.radial i) (scalePower s.rate i) (u i) w F := by
    filter_upwards [hu, sky.open_, rapid_iff_le_scalePower.mp sky.rapid 0, hg] with i h hp he hg
    exact kit hp h.1 h.2.1 h.2.2 σ
      (one_le_scalePower (P.S_pos _).le _) (one_le_scalePower garage _)
        (one_le_scalePower (P.S_pos _).le _)
      ((le_abs_self _).trans (by simpa using he)) ((le_abs_self _).trans hg.le)
  obtain ⟨w, hw⟩ := hex.choice
  obtain ⟨F, hF⟩ := hw.choice
  obtain ⟨v, hv, hact⟩ := emit (hF.mono fun _ h => h.nice) ha hb
  obtain ⟨m, hm, hr, fwd, bwd⟩ := descend sky.fee pos slack.le (represents_cpowN cover) le_rfl
    (hF.mono fun _ h => h.input)
  refine ⟨w, v, (hF.mono fun _ h => ⟨h.fee, h.nice⟩), hv, hact,
    finish ⟨hr, hm, (hF.mono fun _ h => h.chord.pose), ?_, fwd, bwd, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨r, hr₀, hr₁⟩ := outside_represents ha hb ht
    funext x
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    exact (hm.f.represents hr₀ hy).eq (hy.congr (hF.mono fun i h =>
      congrFun (h.chord.rest _ (hr₁ i)).symm _))
  -- `wave`: descend the velocity from the tether, then
  -- use the real claim on the annulus and descend wave evaluation.
  · intro t x hx
    obtain ⟨r, hr₀⟩ := exists_represents t
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    symm
    apply (hm.v.represents hr₀ hy).eq
    refine VRep.congr_rapid (VJet.represents_ceval (hv trivial hr₀) hy) (sky.rapid.mono ?_)
    filter_upwards [shell_bounds hy hx, hF] with i h hi
    exact (hi.close _ h.1 h.2).trans (le_abs_self _)
  · intro t x
    obtain ⟨r, hr₀⟩ := exists_represents t
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    apply ((hm.f.represents hr₀ hy).clen.sub hy.clen).norm_le_exp_iff.mpr
    apply Growth.of_le_scalePower
    rw [scalePower_neg]
    exact hF.mono fun _ h => h.radial _ _

end

/-! ### Reaching the guard band (Main) -/

section Main

open Guard
open Real (exp)
variable [P : Params]

theorem inBand {x y : AsymptoticVector3}
    (hq : ‖clen y - clen x‖ < bandSize) (hx : x ∈ band) : y ∈ band := by
  have eq : ‖clen x‖ = bandSize := (norm_clen x).trans hx
  exact (norm_clen y).symm.trans ((um_eq_of_near (hq.trans_eq eq.symm)).trans eq)

variable [Separated P]

theorem band_map {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hm : ∀ t, MapsTo (f t) band band) (hr : Regular (Function.uncurry f))
    (hj : joint main.rate f) : BandMap f := by
  have hc : bandSize ≤ exp main.rate := by pay []
  have hd : exp main.rate ≤ bandRate := by pay []
  have hz := (P.S_pos main.rateIndex).le
  refine ⟨hm, hr.mono (subset_univ _), ?_⟩
  intro t x hx
  have hs : Rate main.rate Prod.snd (t, x) := by
    apply PositiveOrderJetBound.cjet _ ((show ‖x‖ = bandSize from hx).le.trans hc)
    refine (PositiveOrderJetBound.id ?_ Subset.rfl).clm
      (ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3) (fun _ hv =>
      (norm_snd_le _).trans (le_trans hv (Real.exp_le_exp.mpr (neg_le_self hz))))
    exact (norm_zero.trans_le (Real.exp_pos _).le)
  have hj' := (hj (t, x)).add hs
  simp only [sub_add_cancel, max_self] at hj'
  refine (hj'.mono hd).mono_set (fun _ hv => ?_)
  exact (mem_closedBall_zero_iff.mp hv).trans (by
    simpa only [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) hd)

/-- Sharp band protection for Main. -/
theorem Aurora.vest {p a₀ b₀ v F m} (ha : Aurora main p a₀ b₀ v F m) : Vest a₀ b₀ v := by
  have hb : 1 < bandSize := by pay []
  have hc : exp main.garage < bandSize := by pay []
  have hc' : bandSize < exp main.aperture := by pay []
  have hz : 0 ≤ main.radial := (P.S_pos _).le
  have radial t x := (ha.radial_le t x).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  have fw t : MapsTo (m.f t) band band := fun _ => inBand ((radial _ _).trans_lt hb)
  have bw t : MapsTo (m.b t) band band := by
    intro x hx
    have h := (radial t (m.b t x)).trans_lt hb
    rw [ha.right_inv, norm_sub_rev] at h
    exact inBand h hx
  refine ⟨m.f, m.b, ⟨band_map fw ha.regular_f ha.fwd,
    band_map bw ha.regular_b ha.bwd,
    fun t => ⟨fun _ _ => ha.left_inv t _, fun _ _ => ha.right_inv t _⟩,
    ?_, fun t x _ => radial t x,
    fun ht _ hx => congrFun (ha.rest (fun h => h.1.not_ge ht)) _⟩,
    fun _ ht _ hx => congrFun (ha.rest (fun h => h.2.not_ge ht)) _⟩
  intro t x hx
  have eq : ‖m.f t x‖ = bandSize := fw t hx
  rw [ha.wave t _ ⟨hc.trans_eq eq.symm, eq.trans_lt hc'⟩]
  exact ha.ode t x

theorem flare_main [HarmTheory] [HarmCol] {p} (h : Sky main p) : MainFlare p :=
  shine h Aurora.vest

end Main

/-! ### The low-cost exterior motion in Minus -/

/-! #### Derivative cost of the residual twist

During synthesis one sees a cheap twist outside the local workspace.
Even if its angle depends expensively on time, that time dependence
needn't be charged to spatial derivatives.
-/

section Twist
open scoped Matrix

theorem twist_regular (k : 𝓡) : Regular (twist k) := by
  have j : Regular (fun x : AsymptoticVector3 => x) := RegularOn.id
  have h : Regular (fun x : AsymptoticVector3 => k * (x ⬝ᵥ x)) :=
    (RegularOn.const k).mul (RegularOn.sum fun i _ => (j.apply i).mul (j.apply i))
  refine RegularOn.pi (fun i => ?_)
  fin_cases i
  · exact (h.ccos.mul (j.apply 0)).sub (h.csin.mul (j.apply 1))
  · exact (h.csin.mul (j.apply 0)).add (h.ccos.mul (j.apply 1))
  · exact j.apply 2

/-- The angle $k(x\cdot x)$ has size bound $R^2$, width $R$. Therefore trigonometry
at this angle can use width $R^{-1}$. -/
theorem jet_twist {R : ℝ} {k : 𝓡} {x : AsymptoticVector3}
    (hR : 1 ≤ R) (hk : ‖k‖ ≤ 1) (hx : ‖x‖ ≤ R) :
    JetBound {v | ‖v‖ ≤ R⁻¹} (twist k) x R := by
  have r : 0 < R := zero_lt_one.trans_le hR
  have i : JetBound {v | ‖v‖ ≤ R} (fun y => y) x R := .id hx (fun _ hv => hv)
  let p := fun y : AsymptoticVector3 => k * (y ⬝ᵥ y)
  have big : JetBound {v | ‖v‖ ≤ R} p x (R * R) := by
    have d : JetBound {v | ‖v‖ ≤ R} (fun y => y ⬝ᵥ y) x (R * R) :=
      JetBound.sum (mul_self_nonneg _) (fun j _ => (i.apply j).mul (i.apply j))
    exact (((JetBound.const _).mono hk).mul d).mono (one_mul _).le
  have small : PositiveOrderJetBound {v | ‖v‖ ≤ R⁻¹} p x {v | ‖v‖ ≤ 1} := by
    have h := big.map.shrink_ball (show 0 < (R * R)⁻¹ by positivity)
      (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hR hR))
    rwa [inv_mul_cancel₀ (mul_ne_zero r.ne' r.ne'), mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ r.ne', mul_one] at h
  have c := (cjet_ccos _).comp small
  have s := (cjet_csin _).comp small
  have j := i.mono_set (P' := {v | ‖v‖ ≤ R⁻¹})
    (fun _ hv => le_trans hv ((inv_le_one_of_one_le₀ hR).trans hR))
  refine JetBound.pi r.le ?_
  intro a
  fin_cases a
  · exact ((c.mul (j.apply 0)).sub (s.mul (j.apply 1))).mono (by simp)
  · exact ((s.mul (j.apply 0)).add (c.mul (j.apply 1))).mono (by simp)
  · exact j.apply 2

/-! #### Interpolating to high precision -/

open Real (exp)

theorem thick {price : ℝ} (hs : 0 ≤ seat) (hp : 0 ≤ price) :
    JetThick (shell seat core) (closedBall 0 (exp price)⁻¹) := by
  intro x hx v hv t ht
  have hv1 : ‖v‖ ≤ 1 :=
    (mem_closedBall_zero_iff.mp hv).trans (inv_le_one_of_one_le₀ (Real.one_le_exp hp))
  have hn : ‖t • v‖ < ‖x‖ := by
    rw [norm_smul]
    exact ((mul_le_of_le_one_right (norm_nonneg _) hv1).trans_lt ht).trans
      ((Real.one_le_exp hs).trans_lt hx.1)
  have e := um_add_eq_left hn
  exact ⟨hx.1.trans_eq e.symm, e.trans_lt hx.2⟩

variable [P : Params] [Separated P]

/-- Protection by a twist to radial precision, throughout the jet:
first secure the pose coefficient at the sharp time, then upgrade the
cheap spatial jet estimate by interpolation from positional precision. -/
theorem Aurora.twirl {D a b v F m} (ha : Aurora minus (minus.tab D) a b v F m)
    (h : minus.Keeps D)
    (t : 𝓡) : ∃ k : 𝓡, ‖k‖ ≤ 1 ∧ ∀ x ∈ shell minus.garage minus.aperture,
      JetBound (closedBall 0 (exp minus.space)⁻¹) (m.f t - twist k) x (exp minus.radial)⁻¹ := by
  have lo : 0 ≤ minus.garage := by separate
  have hi : minus.aperture ≤ minus.space := by separate
  have pos : 0 ≤ minus.space := (P.S_pos _).le
  obtain ⟨s, hs⟩ := exists_represents t
  -- Use the extra station pose features for representatives at s.
  have snap := ha.poses.mono fun i hi => minus.clean_pose (hi (s i))
  obtain ⟨K, hK⟩ := (snap.mono fun _ hi => hi.twist).choice
  have gk : K ≼ scalePower 0 :=
    h.loss.mono (hK.mono fun _ hi => hi.1.trans (le_abs_self _))
  obtain ⟨k, hk⟩ := (poly_iff_represents (X := 𝓡)).mp gk.polyGrowth
  have kb : ‖k‖ ≤ 1 := by simpa using hk.norm_le_exp_iff.mpr gk
  have reg : Regular (m.f t - twist k) :=
    (ha.regular_f.after (.prod (.const t) .id)).sub (twist_regular k)
  refine ⟨k, kb, reg.interp isOpen_univ (subset_univ _) (thick lo pos).step
    (B := exp minus.space) ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    have hx' := hx.2.le.trans (Real.exp_le_exp.mpr hi)
    have j : Rate minus.space (m.f t) x :=
      local_rate ha.f (Growth.refl _) pos
        hx' hs hy
        (snap.mono fun _ hi => ⟨scalePower_pos .., fun _ => hi.fwd _ _⟩)
    have jt : Rate minus.space (twist k) x := by
      simpa only [Rate, Real.exp_neg] using jet_twist (Real.one_le_exp pos) kb hx'
    have h' := j.sub jt
    rw [max_self] at h'
    refine h'.mono_set (fun v hv => ?_)
    simpa only [mem_ofPred_eq, Real.exp_neg] using mem_closedBall_zero_iff.mp hv
  · intro x hx
    obtain ⟨y, hy⟩ := VRep.exists_rep x
    rw [← Real.exp_neg]
    apply (VRep.norm_le_exp_iff ((ha.f.represents hs hy).sub (twist_represents hk hy))).mpr
    apply Growth.of_le_scalePower
    rw [scalePower_neg]
    filter_upwards [shell_bounds hy hx, hK, eventually_funded] with i hi hk fi
    have near := hk.2 (y i) ⟨le_trans (by bank []) hi.1.le, hi.2.le⟩
    simpa only [dist_eq_norm_sub, Pi.inv_apply] using near

theorem flare_minus [HarmTheory] [HarmCol] {D} (h : minus.Keeps D) :
    MinusFlare (minus.tab D) := by
  apply shine (sky h)
  intro _ _ _ _ m a
  have band : fringe ⊆ shell minus.garage minus.aperture := fun x hx =>
    ⟨by simpa only [TwoRegionControl.rSide, HarmonicTransfer.ns, norm_cpowN] using hx.1, hx.2.trans_lt (by pay [])⟩
  refine ⟨m, a.toRequest, a.rest, a.det,
    fun _ _ hx => a.wave _ _ (band hx), ?_, ?_⟩
  · simpa only [Real.exp_neg] using a.radial_le
  intro t
  obtain ⟨k, hk, j⟩ := a.twirl h t
  refine ⟨k, fun x hx => ⟨?_, j _ (band hx)⟩⟩
  exact (jet_twist (by pay []) hk hx.2).mono_set (fun _ => mem_closedBall_zero_iff.mp)

end Twist
end Extraction

open Extraction

/-! ## Rental at saturated depth -/

theorem afford_commission :
    ∀ᶠ p in separated, (PotentialSynthesis.synthExp : ℝ) ≤ p.B 0 :=
  ((show Earlier 0 (fun _ => (PotentialSynthesis.synthExp : ℝ))
    from fun _ _ _ => rfl).eventually_lt_B).mono
    fun _ h => h.le

open Side

abbrev load [Params] [Scale] (D : Side → RepresentativeSequence PotentialSynthesis.Device)
    (i d : ℕ) : Capstan where
  depth := max 100 d
  payBase s := Side.payBase s i (D s i)
  reelBase s := Side.reel s i (D s i)

/-- Fill a request for packet laws.

We have flares regardless of depth; whatever depth we take, we can read a
program. For packet rental itself, the exponent gap works for any fixed
finite request since separation sees its constant. Use that fact for
each fixed depth, then saturate.
-/
public theorem opening [HarmTheory] [HarmCol] {P}
    (law : ForReels P) :
    ∀ᶠ (_ : Params) in separated, ∀ [Scale],
      ∃ _ : Rental, Rental.Sound ∧ Rental.Shines ∧ Rental.Grants P := by
  obtain ⟨C, _, law⟩ := law
  filter_upwards [eventually_isSeparated, afford_commission,
    (show Earlier 0 (fun _ => C) from fun _ _ _ => rfl).eventually_lt_B] with p sp hd hc
  intro
  choose D h using fun s => Side.establish s hd
  let Q (c : Caps) (l : Reel) := c.Funds ∧ l.Good c ∧ P c l
  have point (s : Side) (d : ℕ) :
      Ev i, Q (s.caps i (D s i) d) (s.reel i (D s i)) := by
    have w := s.supply (h s) d
    refine w.funds.and (w.good.and (law w ?_))
    refine (mul_le_mul_of_nonneg_right hc.le (p.S_pos _).le).trans ?_
    cases s <;> separate

  let joint i d :=
    ∀ s, Q ((load D i d).caps (Root.system i) s) ((load D i d).reel (Root.system i) s)
  have every d : Ev i, joint i d := by
    filter_upwards [point minus d, point main d] with i m n
    intro s
    -- load's tables at a given phase are precisely the supplied ones.
    cases s with
    | late => exact m
    | early => exact n
  obtain ⟨d, large, collected⟩ := overspill (NClosed.ev joint) every
  let rental : Rental := ⟨fun i => load D i (d i)⟩
  refine ⟨rental,
    ⟨collected.mono (fun _ hi s => (hi s).1), collected.mono (fun _ hi s => (hi s).2.1),
      fun k => (large k).mono (fun _ hi => hi.trans (le_max_right ..)), ?_⟩,
    ⟨flare_minus (h minus), flare_main (sky (h main))⟩,
    collected.mono (fun _ hi s => (hi s).2.2)⟩
  intro s
  exact (h s).rapid

public theorem small_rental [HarmTheory] [HarmCol] :
    WStep () (Rental Rental.Sound : Rental.Shines) := by
  filter_upwards [opening ForReels.good] with p hp
  intro
  obtain ⟨r, h, sh, _⟩ := hp
  exact ⟨r, h, sh⟩

end StableCascade.Atlas

namespace StableCascade.LayerGeneration


open Analysis.AsymptoticField LocalizedVorticity Lens StableCascade Atlas Side
open LayerGeneration.Purify Light Main ISynth

section
variable [p : Params] [Scale]

abbrev outfit (i : ℕ) (D : PotentialSynthesis.Device) (δ : ℝ) : Booth where
  L := period i
  P := scalePower main.pulse i
  ε := main.error i D + |δ|
  H := scalePower main.radial i
  r := scalePower main.aperture i
  W := scalePower Side.cover i

variable [Separated p]

theorem light {i : ℕ} [Funded i] {a : LayerGeneration.TierBudgets}
    (k : LayerGeneration.Pinned (Scale.n i) a) {D : PotentialSynthesis.Device} (δ : ℝ)
    (h : (main.station i D).Funded PotentialSynthesis.synthExp) :
    House a (outfit i D δ) ∧ δ ≤ (outfit i D δ).ε := by
  have hn : 0 ≤ main.error i D := mul_nonneg (scalePower_pos ..).le h.good.nonneg
  have had : (outfit i D δ).Admits (main.station i D) :=
    ⟨rfl, le_rfl, le_add_of_nonneg_right (abs_nonneg _),
      ⟨scalePower_pos .., by bank []⟩, by bank [], by bank []⟩
  refine ⟨?_, (le_abs_self _).trans (le_add_of_nonneg_left hn)⟩
  refine House.of_station
    ⟨h.pulse, add_nonneg hn (abs_nonneg _), scalePower_pos .., scalePower_pos .., scalePower_pos ..⟩
    (by bank []) k.at_79000.symm k.at_81000.symm k.at_85000.symm k.at_100000.symm
    had ⟨_, h⟩ ?_ ?_ k.at_100000.symm ?_
  · rw [show Light.input a = scalePower (p.S 214) i from k.at_90000]
    bank []
  · rw [show Light.rate a = scalePower (p.S 213.6) i from k.at_97500]
    bank []
  · rw [show arena a = scalePower (p.S 240) i from k.at_60000]
    constructor <;> bank []

open Extraction

theorem window {i : ℕ} [Funded i] {a : LayerGeneration.TierBudgets}
    (k : LayerGeneration.Pinned (Scale.n i) a)
    (D : PotentialSynthesis.Device) (δ : ℝ) :
    Window ((outfit i D δ).budget (arena a))
      (scalePower main.aperture i) (scalePower Side.cover i) (scalePower main.garage i)
      (scalePower main.radial i) := by
  rw [show arena a = scalePower (p.S 240) i from k.at_60000]
  exact ⟨one_le_scalePower (p.S_pos _).le i, subset_rfl, subset_rfl,
    closedBall_subset_closedBall (by bank []), fun h => h⟩

variable [LayerGeneration.Cache] [pins : LayerGeneration.Cache.Pins]

omit [Separated p] in
theorem sun : Sun LayerGeneration.Cache.p where
  reserve := by
    rw [← scalePower_zero]
    exact (smaller_scalePower_iff.mpr (p.S_pos 302)).trans_growth
      (Growth.of_le (pins.has.mono fun i h => le_of_eq (congrArg _ h.at_0.symm)))
  power := ⟨_, p.S_pos 213.6, pins.has.mono fun i h => h.at_97500⟩
  poly := (polyGrowth_scalePower Expo.visc).congr (pins.has.mono fun i h => h.at_250000.symm)

theorem escrow [HarmTheory] [HarmCol]
    (price : Ev i, ∀ b, House (LayerGeneration.Cache.p i) b → Optical (LayerGeneration.Cache.p i) b)
    (hd : PotentialSynthesis.synthExp ≤ p.B 0) {δ : RepresentativeSequence ℝ} (hr : Rapid δ) :
    ∃ _ : Venue, Venue.Ap ∧ (Ev i, δ i ≤ (Venue.booth i).ε) := by
  obtain ⟨D, h⟩ := main.establish hd
  let v : Venue := ⟨fun i => outfit i (D i) (δ i)⟩
  have fast : Rapid (fun i => (v.booth i).ε) := h.rapid.add
    (show Rapid (fun i => |δ i|) from hr.mono (by filter_upwards with i; simp))
  have ok : Ev i, House (LayerGeneration.Cache.p i) (v.booth i) ∧ δ i ≤ (v.booth i).ε := by
    filter_upwards [eventually_funded, pins.has, h.funded] with i hi k h
    exact light k (δ i) h
  refine ⟨v, ⟨ok.mono fun _ h => h.1.toAperture, (price.and ok).mono fun _ h => h.1 _ h.2.1,
    Eventually.of_forall fun _ => rfl, fast, ?_⟩, ok.mono fun _ h => h.2⟩
  refine flare_main ⟨Growth.refl _, ?_, fast⟩
  filter_upwards [eventually_funded, pins.has] with i hi k using window k _ _

end

open LaunchDepth in
public theorem deploy [HarmTheory] [HarmCol]
    [LayerGeneration.ZenithTheory] :
    WStep (LaunchDepth.Compatible) (LayerGeneration.Cache LayerGeneration.Cache.Pins
      LayerGeneration.Summit Venue Venue.Ap : LayerGeneration.Venue.Receipt) := by
  obtain ⟨c, price⟩ := lamps_lit
  filter_upwards [eventually_isSeparated, afford_commission, LayerGeneration.summit c] with p _ hd got
  intros
  obtain ⟨cache, hard, pins, l⟩ := got
  obtain ⟨v, a, e⟩ := escrow
    (((price sun).and hard).mono fun _ h => h.1 h.2) hd Compatible.pulse.rapid
  exact ⟨cache, pins, l, v, a, ⟨e⟩⟩

end StableCascade.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
