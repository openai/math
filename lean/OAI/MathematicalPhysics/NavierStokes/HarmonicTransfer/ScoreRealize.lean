module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RelativeGratingBoundsInCoreBank
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingTone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WindowsAndMomentsInQuietIteration

/-!
# Building ordinary stripe data

Use a shutter on incoming axial label to prepare the bulk and add a fine
grating. Verify the symbolic and spectral estimates and realize these
data as packets (`exists_authentic`). This file follows Paper II A6
and A14.2; for the specific choice of fast stripes see also
`AxisymmetricTransport.window`.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Spectral estimates for attested gratings

Used both on charging dials here and on handoff geometry in
`CylinderCoordinates.Boost`.
-/

namespace HarmonicTransfer.Attested
open AsymptoticField
open scoped FastPack

variable [Scale] {p q : 𝓡} {i : Label}

/-- In short phase window, near a peaked speed (threshold as in
`FocusingFixedPoint.Peaked`), detuning licensed on the wide weight test. -/
structure Burst (p q : 𝓡) (i : Label) : Prop where
  short : Itin.HotPhase p
  peak : ‖q - 1‖ ≤ Real.exp (-0.139) ∨ ‖q - 2‖ ≤ Real.exp (-0.139)
  license : Itin.License q i

theorem Burst.heat (h : Burst p q i) : Itin.heat .core .rc q p :=
  have k : Real.exp (-0.139) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  ⟨rfl, h.peak.imp (·.trans_lt k) (·.trans_lt k), h.short⟩

variable [Capacity] [GratingSpectrum] [LaunchLaw] {g : Skt} (h : Attested .wide g)
include h

theorem burst (hq : q ∈ qBand.dom) (hne : spectra g i (-p, q) ≠ 0) :
    Burst p q i :=
  have b := LaunchLaw.bounds h.toGrateShape
  have hs := b.speed _ _ _ hq hne
  have hi : g i ≠ 0 := fun hz => hne (by rw [LaunchLaw.zero _ _ hz]; rfl)
  ⟨.of_le (((abs_neg p).symm.trans_le (b.width h.window _ _ _ hq hne)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (cpowN_pos _).le)),
    (h.toGrateShape.k_or_d hi).imp (fun hk => (hs.nearK hk).trans (by trop []))
      (fun hd => (hs.nearD hd).trans (by trop [])),
    hs.le⟩

theorem spectral (hq : q ∈ qBand.dom) (a i) :
    JetBound (GratingSpectrum.profileCap .wide) (spectra g i) (a, q)
      (Real.exp (-0.275) * (rampWeight a).eval i) := by
  refine ((LaunchLaw.bounds h.toGrateShape).jets h.small h.size i _ _ hq).mono ?_
  rw [mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Wt.nonneg_eval ..)
  unfold Cost.eval
  split
  · split <;> trop []
  · trop []

end HarmonicTransfer.Attested

/-!
## Periodic pulses in the angular variable

Although a chosen representative for the frame is singular at half
a period, the pulses are supported well away from that cut. We record
the gluing and local constancy principles used for both the base pulse
and the grating addition.
-/

namespace HarmonicTransfer.LayerCharging.Seed
open AsymptoticField Slot AxisymmetricTransport Set Filter Topology
open scoped FastPack

variable [Scale] [Params] [FarApart]

open SeedWidth

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable (d : Dial) {φ : EchoPt → 𝓡} {f : EchoPt → Y}

def safe (d : Dial) (φ : EchoPt → 𝓡) : Set EchoPt :=
  drum.dom ∩ {x | |cbar d.period (φ x)| < d.period / 2}

private theorem beat_small {α} (h : ‖d.beat α‖ ≤ ‖L0‖) :
    |cbar d.period α| < d.period / 4 := by
  unfold Dial.beat at h
  by_contra! hn
  have := AsymptoticField.norm_mono (div_nonneg d.period_pos.le (by norm_num)) hn
  trop [this, d.norm_period, h]

/-- To get regularity, work in the region away from the cut
and in the zero region, with a buffer of overlap. -/
theorem reg_wrap (hφ : RegularOn φ drum.dom)
    (hs : ∀ x ∈ drum.dom, f x ≠ 0 → ‖d.beat (φ x)‖ ≤ ‖L0‖)
    (hf : RegularOn f (safe d φ)) : RegularOn f drum.dom := by
  let g := fun x => |cbar d.period (φ x)|
  have hg : NearlyInternalOn g drum.dom := (ni_abs_cbar _).comp hφ.ni (mapsTo_univ ..)
  refine regularOn_split drum.isOpen.uniqueDiffOn hg hg.continuousOn
    (show d.period / 4 < d.period / 2 by linarith [d.period_pos]) hf ?_
  refine (RegularOn.const (0 : Y)).congr fun x hx => ?_
  exact not_not.mp fun hn => hx.2.not_gt (beat_small d (hs x hx.1 hn))

omit [NormedSpace 𝓡 Y] in
theorem zero_far {M : ℝ} (hφ : RegularOn φ drum.dom)
    (hs : ∀ x ∈ drum.dom, f x ≠ 0 → ‖d.beat (φ x)‖ ≤ M)
    {x} (hx : x ∈ drum.dom) (hl : M < ‖d.beat (φ x)‖) :
    ∀ᶠ z in 𝓝 x, f z = 0 := by
  have hg : NearlyInternalOn (fun x => |cbar d.period (φ x)|) drum.dom :=
    (ni_abs_cbar _).comp hφ.ni (mapsTo_univ ..)
  have cont : ContinuousOn (fun x => ‖d.beat (φ x)‖) drum.dom := by
    simpa only [Dial.beat, norm_div, norm_abs_eq_norm] using hg.continuousOn.norm.div_const ‖rStar‖
  filter_upwards [drum.isOpen.mem_nhds hx,
    (cont.continuousAt (drum.isOpen.mem_nhds hx)).eventually (lt_mem_nhds hl)] with z hz hz'
  exact not_not.mp fun hn => hz'.not_ge (hs z hz hn)

theorem beat_local {α} (h : ‖d.beat α‖ ≤ ‖L0‖) :
    ∀ᶠ β in 𝓝 α, d.beat β = d.beat α + (β - α) / rStar := by
  have : |cbar d.period α| < d.period / 2 :=
    (beat_small d h).trans (by linarith [d.period_pos])
  unfold Dial.beat
  filter_upwards [cbar_local this] with β hb
  change _ = β + _ at hb
  rw [hb]; ring

theorem reg_beat (hφ : RegularOn φ drum.dom) : RegularOn (fun x => d.beat (φ x)) (safe d φ) := by
  simp only [Dial.beat, div_eq_mul_inv]
  exact ((regularOn_cbar _).comp (hφ.mono inter_subset_left)
    (fun _ hx => hx.2)).mul (RegularOn.const _)

end

/-!
## Ordinary collimated and fast stripes without gratings

Our angle-varying base is the population times a shutter in the
axial phase. We prove relative jets on the dial's caps, so that its norm
is locally constant with the required anisotropic radii, even at zeros.

Worth noting the two different profiles: the banked stripe opens with
a long plateau, while the fast stripe has a designed shape. There the
available derivative scale in axial phase is the larger of the intrinsic
opening length and the current phase magnitude, as needed for the variable
rate of a cooling dial.
-/

section
open Forge
local instance : Challenge := ⟨.wide⟩

variable [KPop] [DPop] [PadPop]
variable {b : Block} {s : Strip} {d : Dial}

/-- The angular profile without area conversion or grating. -/
def ground (b : Block) (s : Strip) (d : Dial) (x : EchoPt) : 𝓡 :=
  base b s x.1.1.2 x.1.2 (d.axial x.1.2 x.2)

variable [FilmPopBounds]

omit [FarApart] in
theorem ground_nonneg (b s d x) : 0 ≤ ground b s d x := by
  refine mul_nonneg (FilmPopBounds.nonneg ..) ?_
  unfold curtain window
  split
  · exact taper_nonneg _
  split
  · exact fastProfile_nonneg _
  exact zero_le_one

theorem ground_norm (b s d) {x} (hx : x ∈ drum.dom) : ‖ground b s d x‖ ≤ ‖L0‖ := by
  rw [ground, base, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    ((FilmPopBounds.norm_le _ _ hx.1.1.2 _).trans (by trop []))
  exact norm_window ..

omit [FarApart] in
theorem ground_stripe {x} (hn : ground b s d x ≠ 0) : x.1.2 ∈ Itin.stripe b s := by
  have := left_ne_zero_of_mul hn
  exact ⟨FilmPopBounds.sites this,
    Icc_subset_Icc (by norm_num) (by norm_num) (FilmPopBounds.support this)⟩

theorem ground_supp (x) (hx : x ∈ drum.dom) (hn : ground b s d x ≠ 0) :
    ‖d.axial x.1.2 x.2‖ ≤ ‖L0‖ := by
  have h := window_lands rfl (ground_stripe hn).1 (norm_of_mem_qBand hx.1.2)
    (right_ne_zero_of_mul hn)
  exact h.elim And.right fun hp => hp.2.trans (by trop [])

def theta (d : Dial) (x : EchoPt) := d.chi x.1.2 x.2

omit [KPop] [DPop] [PadPop] [FilmPopBounds] in
theorem reg_theta (d : Dial) : RegularOn (theta d) drum.dom := by
  exact RegularOn.id.snd.add (d.reg_shift.comp (RegularOn.id.fst.snd.prod RegularOn.id.snd)
    (fun _ hx => ⟨hx.1.2, trivial⟩))

theorem reg_ground (b s d) : RegularOn (ground b s d) drum.dom := by
  apply reg_wrap d (reg_theta d) ground_supp
  have h : RegularOn (fun x => d.axial x.1.2 x.2) (safe d (theta d)) :=
    reg_beat _ (reg_theta _)
  refine ((FilmPopBounds.reg b s).comp (RegularOn.id.fst.fst.snd.prod RegularOn.id.fst.snd)
    (mapsTo_univ ..)).mul ?_
  exact regularOn_window b s RegularOn.id.fst.snd h (fun _ hx => norm_of_mem_qBand hx.1.1.2)

open ContinuousLinearMap

abbrev qcoord : EchoPt →L[𝓡] 𝓡 := (snd ..).comp (fst _ PlainPt _)
abbrev ycoord : EchoPt →L[𝓡] 𝓡 := ((snd ..).comp (fst ..)).comp (fst _ PlainPt _)

variable [MovingLoop] {slow : Bool} {x : EchoPt}

private theorem jet_film (hx : x ∈ drum.dom) (hd : Pitch b s d)
    (hb : banked b s ∨ padded b s) :
    JetBound (d.cap slow x) (fun z => filmPop b s z.1.1.2 z.1.2) x
      ‖filmPop b s x.1.1.2 x.1.2‖ := by
  refine (FilmPopBounds.cjet b s hx.1.1.2 x.1.2).comp_linear (ycoord.prod qcoord) ?_
  intro v hv
  refine ⟨?_, ?_⟩
  · change ‖v.1.1.2‖ ≤ _
    trop [show ‖v.1.1.2‖ ≤ Real.exp (-1e26) from hv.1.1.2]
  · change ‖v.1.2‖ * _ ≤ _
    trop [show ‖v.1.2‖ ≤ d.qRate⁻¹ from hv.1.2, hd.qRate hb]

section
omit [KPop] [DPop] [PadPop] [FilmPopBounds]

omit [FarApart] in
private theorem small_q (d : Dial) (v : EchoPt) (hv : v ∈ d.cap slow x) : ‖v.1.2‖ ≤ 1 :=
  le_trans hv.1.2 (inv_le_one_of_one_le₀ d.one_le_qRate)

omit [FarApart] in
/-- Angular increment in envelope directions. -/
theorem inc (d : Dial) (x : EchoPt) :
    JetBound (d.cap slow x) (fun z => -x.2 + z.2) x (d.rate x.1.2 x.2)⁻¹ := by
  refine (JetBound.id ?_ (P := {v | ‖v‖ ≤ (d.rate x.1.2 x.2)⁻¹}) (fun _ h => h)).comp_affine
    (-x.2) (snd _ PlainPt _) (fun _ hv => hv.2)
  change ‖-x.2 + x.2‖ ≤ _
  rw [neg_add_cancel, norm_zero]
  exact inv_nonneg.mpr (zero_le_one.trans (d.one_le_rate ..))

private theorem inc_theta (d : Dial) (hx : x ∈ drum.dom) :
    JetBound (d.cap slow x) (fun z => theta d z - theta d x) x
      (max (d.rate x.1.2 x.2)⁻¹ stretch) := by
  have hj : JetBound (d.cap slow x) (fun z => d.shift (z.1.2, z.2)) x stretch :=
    (d.jet_shift hx.1.2).comp_linear (qcoord.prod (snd ..)) (fun v hv =>
      ⟨small_q d v hv, show ‖v.2‖ ≤ max stretch (d.rate x.1.2 x.2)⁻¹ from
        le_max_of_le_right hv.2⟩)
  refine ((inc d x).add ((hj.sub (JetBound.const _)).mono
    (max_le le_rfl hj.norm))).congr (Eventually.of_forall fun z => ?_)
  unfold theta Dial.chi
  ring

/-- Crucial rate budget, feeding the Bed profile its allowed increments. -/
private theorem jet_curtain (hx : x ∈ drum.dom) (hd : Pitch b s d)
    (hb : banked b s ∨ padded b s) (hl : ‖d.axial x.1.2 x.2‖ ≤ ‖L0‖) :
    JetBound (d.cap slow x) (fun z => curtain b s z.1.2 (d.axial z.1.2 z.2)) x
      ‖curtain b s x.1.2 (d.axial x.1.2 x.2)‖ := by
  have hq := norm_of_mem_qBand hx.1.2
  have hj : JetBound (d.cap slow x) (fun z => z.1.2) x 1 :=
    (JetBound.id hq.le (P := {v | ‖v‖ ≤ 1}) (fun _ h => h)).comp_linear qcoord (small_q d)
  refine window_path b s (q := fun z : EchoPt => z.1.2)
    (z := fun z => d.axial z.1.2 z.2) hq hj ?_
  have he := ((reg_theta d).ni.continuousOn.continuousAt (drum.isOpen.mem_nhds hx)).eventually
    (beat_local d (α := theta d x) hl)
  refine (((JetBound.const _).add ((inc_theta d hx).div (JetBound.const rStar)
    rStar_pos.ne' le_rfl)).mono (max_le (le_max_right ..) ?_)).congr he
  have ha : ‖d.beat x.2‖ = ‖d.axial x.1.2 x.2‖ := (hd.beat_chi_norm _ hx.1.2).symm
  have hr := hd.rate_ge x.1.2 x.2 hb
  unfold Itin.slope at hr
  unfold run
  unfold Dial.beat at ha
  by_cases hp : padded b s
  · rw [ite_eq_left hp] at hr ⊢
    trop [hr, ha]
  rw [ite_eq_right hp] at hr ⊢
  trop [hr, ha]

end

theorem jet_ground (hx : x ∈ drum.dom) (hd : Pitch b s d) :
    JetBound (d.cap slow x) (ground b s d) x ‖ground b s d x‖ := by
  by_cases hb : banked b s ∨ padded b s
  · rcases le_or_gt ‖d.axial x.1.2 x.2‖ ‖L0‖ with hl | hl
    · exact (jet_film hx hd hb).rel_mul (jet_curtain hx hd hb hl)
    have hz := zero_far d (reg_theta d) (f := ground b s d) ground_supp hx hl
    rw [hz.self_of_nhds]
    exact (JetBound.const 0).congr hz
  · have : ground b s d = fun _ => 0 := funext fun z =>
      not_not.mp fun hn => hb (ground_stripe hn).1
    rw [this]
    exact JetBound.const _

end

/-!
## Programmed high addition in the ordinary bank

Each spectral component here lives only at hot angles and narrowly
detuned speeds. On this support the angular coordinate of a dial
is precisely the reparametrization which straightens out ω-times-angle
into the carrier: after demodulation our degree of control of both
angular and speed derivatives is as needed in charging.
-/

section

variable {p : 𝓡}

omit [Params] [FarApart] in
private theorem tiny (hp : Itin.HotPhase p) : ‖p‖ < ‖L0‖ := by
  trop [AsymptoticField.norm_mono (abs_nonneg p) hp.le]

variable [GratingSpectrum]
variable {g : Skt} {d : Dial} {i : Label} {q : 𝓡}

abbrev Tuned (d : Dial) := Pitch .core .rc d

/-- Grating term with phase straightened (`peal_eq`). -/
def peal (g : Skt) (d : Dial) (i : Label) (x : EchoPt) : 𝓒 :=
  wave (Label.ω i * d.beat x.2) * spectra g i (-d.beat x.2, x.1.2)

omit [FarApart] in
theorem peal_norm (g d i x) : ‖peal g d i x‖ ≤ ‖spectra g i‖ := by
  rw [peal, norm_mul, norm_wave, one_mul]
  exact (spectra g i).norm_apply_le _

variable [Capacity] [LaunchLaw]

omit [FarApart] in
theorem peal_zero (h : Attested .wide g) (d x) : peal g d 0 x = 0 := by
  have hz : g 0 = 0 := by
    by_contra hn
    simpa using h.toGrateShape.k_or_d hn
  simp [peal, LaunchLaw.zero _ _ hz]

omit [FarApart] in
theorem peal_star (h : Attested .wide g) (d i x) :
    star (peal g d (-i) x) = peal g d i x := by
  unfold peal
  rw [star_mul', star_wave, map_neg, neg_mul, neg_neg, ← TrigonometricField.star_apply,
    ← Pack.star_apply, ← LaunchLaw.star, h.real]

theorem peal_eq (h : Attested .wide g) (hd : Tuned d) {x} (hx : x ∈ drum.dom) :
    peal g d i x = ping g .core .rc x.1.2 (d.axial x.1.2 x.2) i := by
  rw [peal, ping, ite_eq_left ⟨rfl, rfl⟩]
  by_cases hs : Itin.HotPhase (d.beat x.2) ∨ Itin.HotPhase (d.axial x.1.2 x.2 / x.1.2)
  · have : d.axial x.1.2 x.2 / x.1.2 = d.beat x.2 := hd.beat_chi rfl hx.1.2 hs
    rw [this]
  · have hz {p} (hp : ¬ Itin.HotPhase p) : spectra g i (-p, x.1.2) = 0 :=
      not_not.mp fun hn => hp (h.burst hx.1.2 hn).short
    rw [hz (not_or.mp hs).1, hz (not_or.mp hs).2, mul_zero, mul_zero]

theorem peal_supp (h : Attested .wide g) (x) (hx : x ∈ drum.dom)
    (hn : peal g d i x ≠ 0) : ‖d.beat x.2‖ < ‖L0‖ :=
  tiny (h.burst hx.1.2 (right_ne_zero_of_mul hn)).short

theorem reg_peal (h : Attested .wide g) (d i) : RegularOn (peal g d i) drum.dom := by
  apply reg_wrap d RegularOn.id.snd (fun x hx hn => (peal_supp h x hx hn).le)
  have hb := reg_beat d RegularOn.id.snd
  exact ((RegularOn.const _).mul hb).wave.mul
    ((spectra g i).reg.comp (hb.neg.prod RegularOn.id.fst.snd) (fun _ hx => ⟨trivial, hx.1.1.2⟩))

theorem peal_license (h : Attested .wide g) (hd : Tuned d) {x} (hx : x ∈ drum.dom)
    (hn : peal g d i x ≠ 0) : i ∈ d.license x.1.2 x.2 := by
  have hs := right_ne_zero_of_mul hn
  exact hd.license_of_matchstick (h.burst hx.1.2 hs).heat (h.shift hx.1.2 hs)

omit [FarApart] in
private theorem jet_spectra (h : Attested .wide g) (hd : Tuned d) (hq : q ∈ qBand.dom)
    (α i) :
    JetBound (GratingSpectrum.profileCap .wide) (spectra g i) (-d.beat α, q)
      (‖L0‖ * (d.weight α).w i) := by
  refine (h.spectral hq _ i).mono ?_
  rw [← hd.weight]
  exact mul_le_mul_of_nonneg_right (by trop []) ((d.weight α).nonneg _)

theorem peal_weight (h : Attested .wide g) (hd : Tuned d) {x} (hx : x ∈ drum.dom) :
    ‖peal g d i x‖ ≤ ‖L0‖ * (d.weight x.2).w i := by
  rw [peal, norm_mul, norm_wave, one_mul]
  exact (jet_spectra h hd hx.1.2 _ _).norm

variable [MovingLoop] {slow : Bool} {x : EchoPt}

private theorem jet_beat (h : Attested .wide g) (hd : Tuned d) (hx : x ∈ drum.dom)
    (hh : Itin.heat .core .rc x.1.2 (d.beat x.2)) (i) :
    JetBound (d.cap slow x) (fun y => spectra g i (-d.beat y.2, y.1.2)) x ‖L0‖ := by
  let M := ((-rStar⁻¹) • ContinuousLinearMap.snd _ PlainPt 𝓡).prod qcoord
  let a := (-d.beat x.2 + rStar⁻¹ * x.2, (0 : 𝓡))
  have eq : ∀ᶠ y in 𝓝 x, (-d.beat y.2, y.1.2) = a + M y := by
    filter_upwards [(continuous_snd.tendsto x).eventually
      (beat_local d (tiny hh.2.2).le)] with y hy
    rw [hy]
    refine Prod.ext ?_ (zero_add _).symm
    change -(_ + _) = -_ + _ + -rStar⁻¹ * y.2
    ring
  have hm : MapsTo M (d.cap slow x) (GratingSpectrum.profileCap .wide) := by
    intro v hv
    constructor
    · change ‖-rStar⁻¹ * v.2‖ ≤ ‖Om‖⁻¹
      trop [hd.rate_hot hh, show ‖v.2‖ ≤ (d.rate x.1.2 x.2)⁻¹ from hv.2]
    · change ‖v.1.2‖ ≤ ‖Bf‖⁻¹
      rw [← hd.qRate (.inl rfl)]
      exact hv.1.2
  have j := jet_spectra h hd hx.1.2 x.2 i
  rw [eq.self_of_nhds] at j
  refine ((j.comp_affine a M hm).mono (mul_le_of_le_one_right
    (norm_nonneg _) ((d.weight x.2).le i))).congr ?_
  exact eq.mono fun _ e => congrArg (spectra g i) e

/-- Envelope jet: on license use the jet of the spectrum and cancel
the phase to a locally constant factor; off license the germ is zero. -/
theorem jet_peal (h : Attested .wide g) (hd : Tuned d) (hx : x ∈ drum.dom) (hi : i ≠ 0) :
    JetBound (d.cap slow x) (fun y => wave (-(freq i * y.2)) * peal g d i y) x ‖L0‖ := by
  by_cases hl : i ∈ d.license x.1.2 x.2
  · have hh := hd.license_hot hl hi
    let phase := -(freq i * x.2) + Label.ω i * d.beat x.2
    refine (((JetBound.const (wave phase)).mul (jet_beat h hd hx hh i)).mono
      (by rw [norm_wave, one_mul])).congr ?_
    filter_upwards [(continuous_snd.tendsto x).eventually
      (beat_local d (tiny hh.2.2).le)] with y hy
    rw [peal, ← mul_assoc, ← wave_add]
    congr 2
    rw [hy]
    unfold phase freq
    ring
  · refine ((JetBound.const (0 : 𝓒)).mono (by rw [norm_zero]; exact norm_nonneg _)).congr ?_
    have ev : ∀ᶠ y in 𝓝 x, i ∉ d.license y.1.2 y.2 :=
      ((continuous_fst.snd.prodMk continuous_snd).tendsto x).eventually
        ((d.license_closed i).isOpen_compl.mem_nhds hl)
    filter_upwards [ev, drum.isOpen.mem_nhds hx] with y hy hy'
    have : peal g d i y = 0 := not_not.mp fun hn => hy (peal_license h hd hy' hn)
    rw [this, mul_zero]

end

/-!
## Ordinary density Echo

Componentwise construction, realizing the exact straight-coordinate
incoming formula in the packet space used for charging. The zero mode
is precisely ground times rStar²; the nonzero modes tend to zero because the ideal
grating spectra form a packet.
-/

variable {g : Skt} {b : Block} {s : Strip} {i : Label} {x : EchoPt}

abbrev μ := (rStar : 𝓒) ^ 2
abbrev volume := ‖rStar‖ ^ 2 * ‖L0‖

omit [FarApart] in
theorem norm_mu : ‖μ‖ = ‖rStar‖ ^ 2 := by simp [μ]

section

omit [FarApart]

omit [Params] in
theorem stripe_front {q} (h : q ∈ Itin.stripe b s) : b < .reserve := by
  have := h.1
  rw [banked_iff, padded_iff] at this
  rcases this with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> decide

private theorem axial_period (d : Dial) (q α) :
    d.axial q (α + d.period) = d.axial q α := by
  have hs := d.period_shift (q, α)
  simp only [Prod.mk_add_mk, add_zero] at hs
  unfold Dial.axial Dial.chi
  rw [hs, add_right_comm, cbar_periodic d.period_pos.le]

variable [MovingLoop] [Skyline] [Choir] [Choir.Law]
  [Layout] [ChargingGeometry.Selected] [SkylineLaw]

theorem stripe_ang {q} (h : q ∈ Itin.stripe b s) : q ∈ (dial b s).ang := by
  rw [Choir.Law.ang, SkylineLaw.ang_strip h.1]
  exact h.2

end

variable [KPop] [DPop] [PadPop] [Choir] [GratingSpectrum]

open Classical in
/-- A single component in slot units, with the straightened formula. -/
def line (g : Skt) (b : Block) (s : Strip) (i : Label) (x : EchoPt) : 𝓒 :=
  μ * (if i = 0 then (ground b s (dial b s) x : 𝓒)
    else if b = .core ∧ s = .rc then peal g (dial b s) i x else 0)

omit [FarApart] in
theorem line_zero (g b s x) :
    line g b s 0 x = μ * ground b s (dial b s) x := by simp [line]

variable [Capacity] [LaunchLaw]

omit [FarApart] in
theorem line_star (h : Attested .wide g) (b s i x) :
    star (line g b s (-i) x) = line g b s i x := by
  simp only [line, μ, neg_eq_zero, star_mul', star_pow]
  split
  · simp
  split
  · rw [peal_star h]; simp
  · simp

section

variable [FilmPopBounds]

private theorem line_reg (h : Attested .wide g) (b s i) :
    RegularOn (line g b s i) drum.dom := by
  refine (RegularOn.const _).mul ?_
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact (reg_ground b s _).ofReal
  simp only [ite_eq_right hi]
  by_cases hb : b = .core ∧ s = .rc
  · simp only [ite_eq_left hb]
    exact reg_peal h _ _
  · simp only [ite_eq_right hb]; exact RegularOn.const _

end

variable [MovingLoop] [Skyline] [Choir.Law]

theorem line_data (h : Attested .wide g) (hx : x ∈ drum.dom) :
    line g b s i x =
      μ * data g b s x.1.1.2 x.1.2 ((dial b s).axial x.1.2 x.2) i := by
  by_cases hb : b = .core ∧ s = .rc
  · obtain ⟨rfl, rfl⟩ := hb
    rw [line, data, ← peal_eq h (pitch .core .rc) hx]
    by_cases hi : i = 0
    · subst i; rw [peal_zero h, ite_eq_left rfl, ite_eq_left rfl, add_zero]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add, ite_eq_left ⟨rfl, rfl⟩]
  · rw [line, data, ping, ite_eq_right hb, ite_eq_right hb, add_zero]; rfl

variable [FilmPopBounds]

theorem line_weight (h : Attested .wide g) (hx : x ∈ drum.dom) :
    ‖line g b s i x‖ ≤ volume * ((dial b s).weight x.2).w i := by
  rw [line, volume, norm_mul, norm_mu, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · subst i
    rw [LWeight.zero, mul_one]
    simpa using ground_norm b s (dial b s) hx
  by_cases hb : b = .core ∧ s = .rc
  · rw [ite_eq_left hb]
    obtain ⟨rfl, rfl⟩ := hb
    exact peal_weight h (pitch _ _) hx
  rw [ite_eq_right hb, norm_zero]
  exact mul_nonneg (norm_nonneg _) (LWeight.nonneg ..)

theorem line_support (h : Attested .wide g) (hx : x ∈ drum.dom) (hn : line g b s i x ≠ 0) :
    i ∈ (dial b s).license x.1.2 x.2 ∧ x.1.2 ∈ Itin.stripe b s ∧
      ‖(dial b s).axial x.1.2 x.2‖ ≤ ‖L0‖ := by
  have hl := right_ne_zero_of_mul hn
  split at hl
  · subst i
    have hz : ground b s (dial b s) x ≠ 0 := by simpa using hl
    exact ⟨AddSubgroup.zero_mem _, ground_stripe hz, ground_supp x hx hz⟩
  rename_i hi
  split at hl
  · rename_i hb
    obtain ⟨rfl, rfl⟩ := hb
    have hd := pitch .core .rc
    have hm := peal_license h hd hx hl
    exact ⟨hm, ⟨.inl rfl, (hd.license_hot hm hi).2.1.mem⟩,
      (hd.beat_chi_norm _ hx.1.2).le.trans (peal_supp h _ hx hl).le⟩
  · exact (hl rfl).elim

private theorem line_jet (h : Attested .wide g) (hx : x ∈ drum.dom) (slow : Bool) :
    JetBound ((dial b s).cap slow x)
      (fun y => unspin i y * line g b s i y) x volume := by
  by_cases hi : i = 0
  · subst i
    refine (((JetBound.const μ).mul
      (jet_ground (slow := slow) hx (pitch b s)).ofReal).mono ?_).congr ?_
    · rw [norm_mu]
      exact mul_le_mul_of_nonneg_left (ground_norm _ _ _ hx) (sq_nonneg _)
    · filter_upwards [drum.isOpen.mem_nhds hx] with y hy
      rw [line_zero, unspin_apply _ hy]; simp [freq]
  by_cases hb : b = .core ∧ s = .rc
  · obtain ⟨rfl, rfl⟩ := hb
    rw [volume, ← norm_mu]
    refine ((JetBound.const μ).mul (jet_peal h (pitch _ _) hx hi)).congr ?_
    filter_upwards [drum.isOpen.mem_nhds hx] with y hy
    rw [unspin_apply _ hy, line, ite_eq_right hi, ite_eq_left ⟨rfl, rfl⟩, mul_left_comm]
  simp only [line, ite_eq_right hi, ite_eq_right hb, mul_zero]
  exact (JetBound.const 0).mono (by rw [norm_zero]; unfold volume; positivity)

variable [MovingLoop.Wind] [MovingLoop.Room]

private theorem tone (h : Attested .wide g) (slow : Bool) (b s i) :
    drum.Fits (line g b s i) ∧ Tone slow (dial b s) i
      (TrigonometricField.build drum (line g b s i)) := by
  refine build_drum (line_reg h b s i) ?_ ?_
    (fun _ hx hn => (line_support h hx hn).1) (fun _ hx => line_jet h hx slow)
  · rintro ⟨⟨⟨p, y⟩, q⟩, α⟩ _
    change line _ _ _ _ (((p + Frame.ez, y + 0), q + 0), α + 0) = _
    simp only [add_zero]
    rfl
  · rintro ⟨x, α⟩ hx
    change line _ _ _ _ (x + 0, α + _) = _
    rw [add_zero, line_data h (by exact ⟨hx.1, trivial⟩), line_data h hx]
    simp only [axial_period]

/-- The construction specification for checking our `Score` against `ScoreSpec`. -/
structure Authentic [Score] : Prop where
  eq {g : Skt} (h : Attested .wide g) (b : Block) (s : Strip) (i : Label)
    {x : EchoPt} (hx : x ∈ drum.dom) : ordinary g b s i x = line g b s i x
  trunk_eq (b : Block) (s : Strip) : trunk b s = call ((dial b s).avg (ordinary 0 b s))

private theorem exists_chorus (g : Skt) :
    ∃ f : Chorus, Attested .wide g → ∀ b s i x, x ∈ drum.dom → f b s i x = line g b s i x := by
  by_cases h : Attested .wide g
  · refine ⟨fun b s => ⟨fun i => TrigonometricField.build drum (line g b s i), ?_⟩,
      fun _ b s i _ hx => TrigonometricField.build_apply (tone h false b s i).1 hx⟩
    apply squeeze_zero_norm' (a := fun i => ‖μ‖ * ‖spectra g i‖)
    · filter_upwards [eventually_cofinite_ne 0] with i hi
      apply TrigonometricField.norm_le
      intro x hx
      rw [TrigonometricField.build_apply (tone h false b s i).1 hx, line, ite_eq_right hi, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      split
      · exact peal_norm ..
      · rw [norm_zero]; exact norm_nonneg _
    · simpa only [norm_zero, mul_zero] using! (spectra g).tendsto.norm.const_mul ‖μ‖
  · exact ⟨0, fun k => (h k).elim⟩

theorem exists_authentic : ∃ _ : Score, Authentic := by
  choose f hf using exists_chorus
  let u : Score := ⟨f, fun b s => call ((dial b s).avg (f 0 b s))⟩
  exact ⟨u, fun h b s i _ hx => hf _ h b s i _ hx, fun _ _ => rfl⟩

namespace Authentic
variable [Score] [Layout] [ChargingGeometry.Selected] [SkylineLaw]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem off (H : Authentic) (h : Attested .wide g) (hx : x ∈ drum.dom)
    (ha : x.1.2 ∉ (dial b s).ang) : ordinary g b s i x = 0 := by
  rw [H.eq h _ _ _ hx]
  by_contra hn
  exact ha (stripe_ang (line_support h hx hn).2.1)

theorem clear (H : Authentic) (h : Attested .wide g) (slow b s) :
    ClearEcho slow (dial b s) (ordinary g b s) where
  tone i := by
    have hh := tone h slow b s i
    have he : ordinary g b s i = TrigonometricField.build drum (line g b s i) :=
      TrigonometricField.ext fun _ hx => by rw [H.eq h _ _ _ hx,
        TrigonometricField.build_apply hh.1 hx]
    rw [he]
    exact hh.2
  real := Pack.ext fun i => TrigonometricField.ext fun x hx => by
    rw [Pack.star_apply, TrigonometricField.star_apply, H.eq h _ _ _ hx, H.eq h _ _ _ hx, line_star h]
  flat hx ha i α β := (H.off h ⟨hx, trivial⟩ ha).trans (H.off h ⟨hx, trivial⟩ ha).symm

end Authentic
end HarmonicTransfer.LayerCharging.Seed

end

end OAI.MathematicalPhysics.NavierStokes
