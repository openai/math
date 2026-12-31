module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.LiftingToModelOperators
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Main.Phrasing
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.AsymptoticField.GevreyRepresentatives

/-!
# Opening phrase

In either chamber we start out with a prescribed degree-two pulse
and a real velocity (`SeedWave`). This file relates it to the regular
vent data we will subtract in that chamber. The quantity to subtract
(real, before any ledger corrections) is precisely the emitted wave,
re-encoded at the appropriate aperture.

* `Down`, `Pre`: Main resp. Minus pulse. `V` = the velocity,
  `per` = periodization, `Q` = velocity polynomial at the aperture;
  `q` is that polynomial in Col.
* `play`: real, downbeat in the chamber spaces.
  `wind`: DCol, low-budget.
* `pulse`: bounded-support version in Col.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Function
open Main
open FrameRegistration (FieldsAt HighJet)

section

namespace Aperture

variable (a : Aperture)

/-- Encode a degree-two wave. Input at unit radius. -/
def encode : Col (VJet 2) →L[𝓡] FieldsAt :=
  (VJet.ccut _).comp (VJet.cscale a.radius)

lemma resize_encode [HarmColAlgebra] [HarmColShift] (k) :
    VJet.cscale (a.radius / HarmonicTransfer.Rc) (wide.encode k) = a.encode k := by
  change VJet.cscale _ (VJet.ccut _ (VJet.cscale HarmonicTransfer.Rc k)) = _
  rw [← VJet.ccut_cscale, VJet.cscale_cscale, mul_div_cancel₀ _ (cpowN_pos _).ne']
  rfl

lemma norm_encode [HarmColShift] [HarmonicTransfer.FarApart] : ‖a.encode‖ ≤ cap 219 := by
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  apply (mul_le_mul (VJet.norm_ccut_le ..) (VJet.norm_cscale_le ..) (norm_nonneg _)
    zero_le_one).trans
  rw [one_mul, max_eq_right (show 1 ≤ ‖a.radius‖ by cases a <;> tfast)]
  cases a <;> tfast

open Raw (aperture)

def encodeRaw (i : ℕ) : VJet 2 →L[ℝ] HighJet :=
  (VJet.cut _).comp (VJet.scale (aperture i a))

lemma encode_represents [HarmColShift] {K k} (h : Represents K k) :
    Represents (fun i => a.encodeRaw i (K i)) (a.encode k) :=
  VJet.represents_ccut _ (VJet.represents_cscale a.radius_represents h)

private lemma eval_encode [HarmonicTransfer.FarApart] (i) (k) (x) :
    (a.encodeRaw i k).eval ((aperture i a)⁻¹ • x) = k.eval x := by
  have high : 2 ≤ p.K 1070 := by
    exact_mod_cast (show (2 : ℝ) ≤ p.K 1070 by separate)
  rw [encodeRaw, ContinuousLinearMap.comp_apply, VJet.eval_cut _ high, VJet.eval_scale,
    smul_inv_smul₀ (a.aperture_pos i).ne']

end Aperture

namespace Pulse

open Raw (aperture rim casing Casts)

/-- Receipt through the rim, for the periodized seed. -/
structure Band (i : ℕ) (a : Aperture) (w : SeedWave) (q : ℝ → HighJet) (C : ℝ) : Prop where
  spool : Spool (P i) C⁻¹ w.V C
  casts (t) : Casts i (w.V t) (periodize (P i) (w.V t))
  cad : IsCad q
  near : rim i * aperture i a < P i / 2
  core (t) {x} : ‖x‖ ≤ rim i * aperture i a →
    periodize (P i) (w.V t) x = (q t).eval ((aperture i a)⁻¹ • x)

lemma band [HarmonicTransfer.FarApart] {w : RepresentativeSequence SeedWave}
    {b e R : RepresentativeSequence ℝ} {c : ℝ} (a : Aperture)
    (hn : Ev i, (w i).Nice (R i) (casing i) (scalePower c i) (b i) (e i))
    (hr : Ev i, rim i * aperture i a < R i) :
    Ev i, Band i a (w i) (fun t => a.encodeRaw i ((w i).P t)) (scalePower c i) := by
  have fit : Ev i, casing i < P i / 4 := by growth
  have near : Ev i, rim i * aperture i a < P i / 2 := by cases a <;> growth
  internal i
  have casts (t) : Casts i ((w i).V t) (periodize (P i) ((w i).V t)) :=
    ⟨hn.div t, fun _ hx => mem_closedBall_zero_iff.mpr
      (le_of_not_gt fun h => hx (hn.supp t h)), rfl⟩
  have hc := continuous_iff_continuousAt.mpr fun x => (hn.pjet 0 x).smooth.continuousAt
  have hq := IsCad.of_quiet hc (fun _ ht => (hn.quiet ht).2)
  have hs : Spool (P i) (scalePower c i)⁻¹ (w i).V (scalePower c i) :=
    ⟨inv_pos.mpr (scalePower_pos ..), scalePower_pos .., fun t =>
      (casts t).supp.trans (Metric.closedBall_subset_closedBall fit.le), hn.div,
      fun k z _ => hn.jet k z⟩
  refine ⟨hs, casts, hq.map (a.encodeRaw i).continuous, near, ?_⟩
  intro t x hx
  rw [hs.near _ (hx.trans_lt near), hn.core _ (hx.trans_lt hr), a.eval_encode]

end Pulse

open TwoRegionControl (Active)
open Aperture

namespace Down
open Downbeat
variable [Downbeat]

def Q (i : ℕ) (t) := narrow.encodeRaw i ((seed i).P t)
def q (t) := narrow.encode (brief t)

abbrev V (i : ℕ) := (seed i).V
abbrev per (i : ℕ) (t) := periodize (P i) (V i t)
abbrev price := scalePower (p.S 211.6)

variable [Ready]

lemma band [HarmonicTransfer.FarApart] : Ev i, Pulse.Band i narrow (seed i) (Q i) (price i) :=
  Pulse.band _ (b := fun _ => 0.130) Ready.nice (by growth)

variable [HarmColShift]

lemma q_represents {T t} (h : Represents T t) : Represents (fun i => Q i (T i)) (q t) :=
  narrow.encode_represents (Ready.emits trivial h)

lemma active [HarmonicTransfer.FarApart] : TwoRegionControl.Active 0.130 mark q (cap 211.5) :=
  Ready.active.clm _ (by tfast)
    ((mul_le_mul_of_nonneg_right narrow.norm_encode (by tfast)).trans (by tfast))

end Down

namespace Pre
open PacketTravel
open Prelude (w)

def Q [Prelude] (i : ℕ) (t) := minus.encodeRaw i ((w i).P t)
def q [Minus] (t) := minus.encode (Minus.wave t)

abbrev V [Prelude] (i : ℕ) := (w i).V
abbrev per [Prelude] (i : ℕ) (t) := periodize (P i) (V i t)
abbrev price := scalePower (p.S 145.2)

variable [Minus]

lemma band [Prelude] [Prelude.Notes] [HarmonicTransfer.FarApart] :
    Ev i, Pulse.Band i minus (w i) (Q i) (price i) :=
  Pulse.band _ (b := fun _ => 0.020) (e := fun _ => 0.055) Prelude.Notes.nice (by growth)

variable [HarmColShift]

lemma q_represents [Prelude] [Prelude.Notes] {T t}
    (h : Represents T t) : Represents (fun i => Q i (T i)) (q t) :=
  minus.encode_represents (Prelude.Notes.emits trivial h)

lemma q_norm [GoodMinus] [HarmonicTransfer.FarApart] (t) : ‖q t‖ ≤ cap 145.1 :=
  (minus.encode.le_opNorm _).trans
    ((mul_le_mul minus.norm_encode (GoodMinus.active.norm_le t) (norm_nonneg _)
      (by tfast)).trans (by tfast))

end Pre

/-! ### Playing the downbeat in the chamber -/

namespace Spool
omit [Scale] p

variable {L r s A a b : ℝ} {u : ℝ → R3 → R3}

/-- Play a spool in the cadence space using a little width. -/
structure Playing (g : ℝ → R3 → R3) (A a b : ℝ) (w : Cad (SolG s L)) : Prop where
  note (t) : ⇑(w t) = g t
  smooth : ContDiff ℝ 1 w
  norm : ‖w‖ ≤ A
  quiet : EqOn w 0 (Ioo a b)ᶜ

lemma play (h : Spool L r u A) (hq : EqOn u 0 (Ioo a b)ᶜ)
    (hs : 0 < s) (hr : s ≤ r / 16) :
    ∃ w : Cad (SolG s L), Playing (fun t => periodize L (u t)) A a b w := by
  have hw := hr.trans (div_le_self h.width.le (by norm_num))
  let f := h.lift hs hw
  have hf : ContDiff ℝ 1 f := (SolX.of_joint h.per_jet hs hr).1
  have quiet : EqOn f 0 (Ioo a b)ᶜ :=
    fun _ ht => SolX.ext (congrFun ((congrArg _ (hq ht)).trans (periodize_zero L)))
  exact ⟨Cad.mk f (.of_quiet hf.continuous quiet), fun _ => rfl, hf,
    Cad.norm_le (h.norm_lift hs hw), quiet⟩

end Spool

namespace Down
open Downbeat Basin

variable [Downbeat]

abbrev Playing (b : Basin) (i : ℕ) (w : Cad (b.Raw i)) : Prop :=
  Spool.Playing (per i) (price i) 0.13 (stop i) w

def play (b : Basin) (i : ℕ) : Cad (b.Raw i) :=
  Classical.epsilon (Playing b i)

def wind : low.Wind := MCad.lift (play low)

variable [Ready]

lemma silent : Ev i, ∀ t ∉ Ioo 0.13 (stop i), V i t = 0 ∧ Q i t = 0 := by
  filter_upwards [Ready.nice] with i hi t ht
  obtain ⟨hv, hp⟩ := hi.quiet (t := t) (by rwa [show (0.130 : ℝ) = 0.13 by norm_num])
  exact ⟨hv, by rw [Q, hp, map_zero]⟩

variable [HarmonicTransfer.FarApart]

private lemma plays (b : Basin)
    (h : Ev i, b.radius i ≤ (price i)⁻¹ / 16) :
    Ev i, Playing b i (play b i) := by
  filter_upwards [h, band, silent] with i hi hd hz
  exact Classical.epsilon_spec (p := Playing b i)
    (hd.spool.play (fun _ ht => (hz _ ht).1) (scalePower_pos ..) hi)

lemma plays_low : Ev i, Playing low i (play low i) :=
  plays _ (by growth)

lemma plays_high : Ev i, Playing high i (play high i) :=
  plays _ (by growth)

private lemma growth_play : play low ≼ price :=
  Growth.of_le_scalePower (plays_low.mono fun _ hi => hi.norm)

lemma wind_represents : Represents (play low) wind :=
  MCad.represents_lift growth_play.polyGrowth

lemma wind_norm : ‖wind‖ ≤ cap 211.6 :=
  wind_represents.norm_le_exp_iff.mpr growth_play

end Down

/-! ### Correspondence of fields -/

abbrev Movie := 𝓡 → AsymptoticVector3 → AsymptoticVector3
abbrev Reels := RepresentativeSequence (ℝ → R3 → R3)

abbrev FieldRep (u : Reels) (w : Movie) :=
  SMRep (fun i => uncurry (u i))
    (uncurry fun t (x : Ear) => CEu.ofVc (w t x.toVc))

namespace FieldRep
omit p
variable {u : Reels} {w : Movie}

lemma plays (h : FieldRep u w) {T t X x} (ht : Represents T t) (hx : VRep X x) :
    VRep (fun i => u i (T i) (X i)) (w t x) :=
  h.repOn trivial (ht.prod (show Represents _ (CEu.ofVc x) from hx))

lemma reg (h : FieldRep u w) : Regular (uncurry w) :=
  (SMRepOn.euclidean_joint.mp h).regOn

lemma sol (h : FieldRep u w) (hu : Ev i, ∀ t, coordDivergence (u i t) = 0) (t) :
    cdiv univ (w t) = 0 := by
  funext x
  obtain ⟨z, hz⟩ := exists_represents (t, CEu.ofVc x)
  refine ((h.coordDivergence_snd fun _ => isOpen_univ).repOn trivial hz).eq_of_eq Represents.zero ?_
  exact hu.mono fun _ hi => congrFun (hi _) _

def Cheap (u : Reels) (A : ℝ) (w : Movie) : Prop :=
  FieldRep u w ∧ ∀ z, JetBound {v | ‖v‖ ≤ A⁻¹} (uncurry w) z A

lemma exists_cheap {c : ℝ} (h : Ev i, G2 (scalePower c i)⁻¹ (uncurry (u i)) (scalePower c i)) :
    ∃ w, Cheap u (Real.exp c) w := by
  unfold Cheap
  rw [← Real.exp_neg]
  obtain ⟨w, r, j⟩ := jetNorm_descend (𝓡 × Ear) Ear
    (r := -c) (a := c) (σ := 2) (g := fun i => uncurry (u i)) (fun k => by
      rw [scalePower_neg]
      exact h.mono fun _ hi z => hi k z trivial)
  have h' : FieldRep u (fun t x => (w (t, CEu.ofVc x)).toVc) := r
  exact ⟨_, h', fun z => ⟨h'.reg.regAt univ_mem, (j (z.1, CEu.ofVc z.2)).bound⟩⟩

end FieldRep

namespace Down
open Downbeat
variable [Downbeat]

/-- Sharp bounded-support velocity. -/
def pulse : Movie := Classical.epsilon (FieldRep.Cheap V (cap 211.6))

variable [Ready] [HarmonicTransfer.FarApart]

lemma cheap : FieldRep.Cheap V (cap 211.6) pulse :=
  Classical.epsilon_spec (FieldRep.exists_cheap (band.mono fun _ hi => hi.spool.jet))

lemma core [HarmCol] [HarmColShift] (t) {x} (hx : ‖x‖ ≤ ‖FrameRegistration.rm‖) :
    pulse t x = VJet.ceval (q t) (FrameRegistration.rm⁻¹ • x) := by
  obtain ⟨_, ht⟩ := exists_represents t
  obtain ⟨_, hr⟩ := VRep.exists_rep x
  have he : VRep _ _ := VJet.represents_ceval (q_represents ht)
    (hr.smul (narrow.radius_represents.inv narrow.positive.ne'))
  refine (cheap.1.plays ht hr).eq (he.congr ?_)
  filter_upwards [band, narrow.inside hr hx] with i hi hnear
  rw [← hi.core _ hnear.le, hi.spool.near _ (hnear.trans hi.near)]

include p in
lemma after {t} (h : mark ≤ t) : pulse t = 0 := by
  obtain ⟨T, ht⟩ := exists_represents t
  have ht' := Ready.end_represents.max ht
  rw [max_eq_right h] at ht'
  funext x
  obtain ⟨_, hr⟩ := VRep.exists_rep x
  refine ((cheap.1.plays ht' hr).congr ?_).eq VRep.zero
  filter_upwards [silent] with i hi
  exact congrFun (hi _ (fun h => (le_max_left (stop i) _).not_gt h.2)).1 _

end Down

end

/-!
# The rest of the opening phrase

After the downbeat we need to complete the slot pulse. There the sharp
wave suffices for programming. But for PDE trials we must choose an
actual representative with *literal* Gevrey bounds and *literal* seam
agreement with what's already played. For this we use:

* genuine Gevrey lifting with slack (`exists_gevRep`, Synth);
* the collar implied by sharp activity (`supp_ball`); a little
  further slack lets us preserve both cost and support.

`Theme` is the continuation polynomial, alone (additive; encoding at
the narrow aperture); quiet through hand-off at `mark`. Nothing in
this choice depends on the reader's trial.
-/

open StableCascade Program

/-! ### Upgrading an active wave without disturbing seams -/

namespace Upgrade
omit p
open TwoRegionControl
open Real (exp)

variable {d : ℕ}

variable {a b : 𝓡} {A B : RepresentativeSequence ℝ} {u : Wave d} {x y : ℝ}

lemma active_represents (ha : Represents A a) (hb : Represents B b)
    (hu : Active a b u (exp x)) (slack : x < y) :
    ∃ V, SMRep V u ∧
    (Ev i, support (V i) ⊆ Ioo (A i) (B i) ∧ G2 (scalePower y i)⁻¹ (V i) (scalePower y i)) := by
  unfold G2
  simp_rw [show ∀ i, (scalePower y i)⁻¹ = scalePower (-y) i from fun i => by rw [scalePower_neg]; rfl]
  refine hu.reg.exists_gevRep (fun t => (hu.jet t).mono_set (by
      intro v hv
      simpa [Real.exp_neg] using hv))
    (neg_lt_neg slack) slack ?_ ?_
  · intro t ht Z z hz hz'
    rw [Real.exp_neg, ← dist_eq_norm] at hz'
    have h := hu.supp_ball ht hz'
    exact (ha.lt hz h.1).and (hz.lt hb h.2)
  intro T h
  have hm : Hyper.mk A ≤ Hyper.mk T ∧ Hyper.mk T ≤ Hyper.mk B := by
    transfer i [h]
    exact ⟨h.1.le, h.2.le⟩
  rw [← Hyper.moderate_mk]
  exact (Hyper.moderate_mk.mpr ha.poly).between (Hyper.moderate_mk.mpr hb.poly) hm.1 hm.2

end Upgrade

/-! ### Continuation -/

open Downbeat Aperture BufferedCylinder

class Theme where
  line : 𝓡 → FieldsAt
  reel : RepresentativeSequence (ℝ → HighJet)

namespace Theme
abbrev price := PhysicalCascade.cash 209.9

variable [Theme] [Downbeat]

class Schedule : Prop where
  smooth : SMRep reel line
  paid : Ev i, support (reel i) ⊆ Ioo (stop i) 0.30 ∧ G2 (price i)⁻¹ (reel i) (price i)
  early : Ev i, stop i < untilTime i

class Song [Capacity] [NominalLaunch.Early] [Transfer.Nominal] : Prop where
  plays {t} : 0.13 ≤ t → narrow.encode (NominalLaunch.plans.main t) = Down.q t + line t

end Theme

abbrev margin := (TwoRegionControl.power 208)⁻¹

abbrev untilMark := 0.30 - 0.5 * margin

lemma margin_pos : 0 < margin := inv_pos.mpr (cpowN_pos _)

lemma margin_represents : Represents (fun i => (PhysicalCascade.cash 208 i)⁻¹) margin :=
  (represents_cpowN _).inv (cpowN_pos _).ne'

lemma until_represents : Represents untilTime untilMark :=
  (Represents.ofScientific ..).sub ((Represents.ofScientific ..).mul margin_represents)

private lemma before [FarApart] [Signal] [SignalOK] : Signal.launch < untilMark := by
  refine SignalOK.launch_hi.trans_lt (sub_lt_sub_left ?_ _)
  have h : margin ≤ (TwoRegionControl.power 213)⁻¹ :=
    inv_anti₀ (cpowN_pos _) (cpowN_le.mpr (by separate))
  exact lt_of_lt_of_le (mul_lt_of_lt_one_left margin_pos (by norm_num)) h

omit [Scale] p in
theorem issueTheme [HarmColShift] :
    WStep (FarApart NominalLaunch.Fits Ready Carries AppointmentOK SignalOK Reference)
      (Theme Theme.Schedule : Theme.Song) := by
  filter_upwards with p
  intros
  obtain ⟨w, hw, pulse⟩ := Carries.remaining
  have tail := SignalOK.before
  rw [AppointmentOK.launch] at tail
  have l : Day.launch < TwoRegionControl.tReset := by
    rw [← AppointmentOK.launch]
    exact SignalOK.launch_lt.trans (sub_lt_self _ BufferedCylinder.gap_pos)
  have full := (hw.weaken (L' := TwoRegionControl.e 211) (by tfast)).join
    (tail.widen le_rfl (sub_le_self _ BufferedCylinder.gap_pos.le)) Carries.before_launch l.le
  have active := full.clm (L' := cap 210) narrow.encode (by tfast)
    ((mul_le_mul_of_nonneg_right narrow.norm_encode full.nonneg).trans (by tfast))
  obtain ⟨v, hv, paid⟩ := Upgrade.active_represents Ready.end_represents (Represents.ofScientific ..)
    active (y := p.S 209.9) (by separate)
  let th : Theme := ⟨fun t => narrow.encode ((w + Signal.before) t), v⟩
  refine ⟨th, ⟨hv, paid, Ready.end_represents.lt until_represents
    (Carries.before_launch.trans_lt (AppointmentOK.launch ▸ before))⟩, ⟨?_⟩⟩
  intro t ht
  have ht' : t ∈ Ici 0.130 := by rwa [show (0.130 : 𝓡) = 0.13 by norm_num]
  change narrow.encode (NominalLaunch.Early.base.main t + Transfer.Nominal.main t) = _
  rw [NominalLaunch.Fits.main, Reference.main, pulse ht', Pi.add_apply, add_assoc, map_add]
  rfl

/-! ### Playing the whole phrase -/

open Louver Basin
variable [Louver]

namespace Theme
variable [Downbeat] [Theme]

/-- Global cheap opening phrase; per, not flat. -/
def phrase : Reels := fun i t => Down.per i t + perKey narrow high i (reel i t)

variable [Schedule]

lemma handoff : Ev i, ∀ t ≤ stop i, phrase i t = Down.per i t := by
  filter_upwards [Schedule.paid] with i hi t ht
  have h : reel i t = 0 := of_not_not fun hn => (hi.1 hn).1.not_ge ht
  rw [phrase, h, map_zero, add_zero]

open Raw (vaneCost)

lemma mild [FarApart] [Ready] [Oiled] :
    Ev i, G2 (PhysicalCascade.cash 209.8 i)⁻¹ (uncurry (phrase i))
      (PhysicalCascade.cash 209.8 i) := by
  have cost : Ev i, Down.price i + Rack.overhead HighJet * (price i * vaneCost i)
      ≤ PhysicalCascade.cash 209.8 i := by growth
  have widths : Ev i, Down.price i ≤ PhysicalCascade.cash 209.8 i ∧
      price i ≤ PhysicalCascade.cash 209.8 i ∧ vaneCost i ≤ PhysicalCascade.cash 209.8 i := by
    rw [holds_and, holds_and]
    refine ⟨?_, ?_, ?_⟩ <;> growth
  filter_upwards [Down.band, Schedule.paid, Oiled.good, cost, widths] with i hd hp hv c w
  have hj := hd.spool.per_jet.mono (inv_anti₀ (scalePower_pos ..) w.1) le_rfl
  have ht := hp.2.mono (inv_anti₀ (scalePower_pos ..) w.2.1) le_rfl
  have hr (j) : G2 (vaneCost i)⁻¹ (perKey narrow high i j) (vaneCost i * ‖j‖) :=
    (hv.per_reg _ _ _).jet
  have hs := Rack.fee (perKey narrow high i)
    (fun j => (hr j).mono (inv_anti₀ (scalePower_pos ..) w.2.2) le_rfl)
    ht (inv_nonneg.mpr (scalePower_pos ..).le)
  exact fun k => ((hj k).add (hs k)).weaken c

end Theme

open Cage

class Theme.Prologue [Downbeat] [Theme] [Cloud] : Prop where
  plays : Ev i, ∀ t ≤ untilTime i, Cloud.sky i =ᶠ[𝓝 t] Theme.phrase i

omit [Scale] p [Louver] in
theorem issueSunroof :
    WStep (FarApart Ready Oiled Theme.Schedule Theme.Prologue) (: Sunroof) := by
  filter_upwards with p
  intros
  constructor
  · filter_upwards [Theme.Prologue.plays, Theme.Schedule.early, Theme.handoff] with i hp he h t ht
    exact (hp _ (ht.trans he.le)).eq_of_nhds.trans (h _ ht)
  · filter_upwards [Theme.Prologue.plays, Theme.mild] with i hp hj t ht x k
    refine ((hj k).everywhere (t, x)).congr ?_
    filter_upwards [continuousAt_fst (hp _ ht)] with z hz
    exact congrFun hz _

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
