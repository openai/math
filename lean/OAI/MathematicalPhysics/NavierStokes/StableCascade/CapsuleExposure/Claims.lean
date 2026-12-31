module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Gouache
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Booth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Private
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Program
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Entrance
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.ReplayTest

/-!
# Chamber receipts and their action on plays

Paper IV §GM; also §§CA, GI.

* Export the collected chamber operator laws.
* Get Prints and Portrait on plays.
* And the sharp prices Payola on invisible plays,
  given just pose and arrival prices.

See Performance for Drums.Authority
(the actual chamber using the operators).
See Booth for earlier steps: Canonical and Funding.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open scoped FastCol

/-! ## Exporting the chamber laws -/

namespace Opera
open MemoryGeometry

variable [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Grimoire] [Funding]
attribute [local instance] gates PrivateTest.tests

private lemma medley : Medley where
  mintNI := mint_ni
  mint := mint_lane
  ni := PrivateTest.ni
  locality _ {_ _ _ _ _} h g e := PrivateTest.locality h g e
  zero _ := PrivateTest.zero
  replay _ := PrivateTest.replay

open scoped Arrow.RawVS RawVS

private lemma regular : Regular where
  enter a := (enter_quote a).allowance (whisper_neg.trans counter_pos)
  survey := survey_allow
  flash a s := (flash_quote a s).allowance (whisper_neg.trans counter_pos)
  tray a := (tray_quote a).allowance counter_pos
  dial a s := (dial_quote a s).allowance counter_pos
  read := meter_allow true
  expose := expose_quote.allowance exitCost_lt
  mint a k s := (mint_quote a k s).allowance exitCost_lt
  wand s := (wand_quote s).allowance counter_pos

private lemma award : Award where
  enter {a _} h := whisper_of ((enter_quote a).price h)
  flash := flash_bound
  expose := expose_bound
  dr h := (gains h).1
  dv h := (gains h).2
  flash_lip := flash_lip
  tray {a _} h := ((tray_quote a).price h).trans Real.exp_zero.le
  dial {a s _} h := ((dial_quote a s).price h).trans Real.exp_zero.le
  wand := wand_close

private lemma hush : Hush where
  enter := enter_dark
  expose := expose_zero
  lane := expose_lane
  blank := expose_blank
  rest := leading_rest

private lemma returnLaw : Return where
  flash := flash_return
  tray h := tray_return _ h
  dial h := dial_return _ _ h
  wand h := wand_return _ h
  mint := mint_return

private lemma ear : Aura.Ear where
  door := enters .late
  arch := enters .early
  cape _ := plays_exit
  forge := forges

private lemma shots : Shots where
  enter {a _ _ _} h d p := (enter_quote a).shot h ⟨d, p⟩
  flash {a s _ _ _} h d p := (flash_quote a s).shot h ⟨d, p⟩
  tray {a _ _ _} h d p := (tray_quote a).shot_zero_charge h ⟨d, p⟩
  dial {a s _ _ _} h d p := (dial_quote a s).shot_zero_charge h ⟨d, p⟩
  wand {s _ _ _} h d p := (wand_quote s).shot_zero_charge h ⟨d, p⟩
  mint := mint_price
  sign := sign_price
  quiet := quiet

end Opera

/-! ### Wiring the operator receipts

All given Canonical and Funding, phrased as several steps to
contain assembly costs per step. -/

public theorem basic : WStep (Canonical Funding) (Regular Award DeskLaw : Legacy) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  exact ⟨Opera.regular, Opera.award, Opera.deskLaw, Opera.legacy⟩

public theorem apertures : WStep (Canonical Funding) (Credit Hush Return : Shots) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  exact ⟨Opera.credit, Opera.hush, Opera.returnLaw, Opera.shots⟩

public theorem privateTests : WStep (Canonical Funding) (Private Publisher : Medley) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  exact ⟨PrivateTest.tests, Opera.publish, Opera.medley⟩

public theorem actual : WStep (Canonical Funding) (: Aura.Ear) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  exact Opera.ear

/-! ## Calibration receipts on plays -/

public theorem presses :
    WStep (Tests.Instrument FrameRegistration.Ops AmbientField.Glints
      CascadeTransport.Express CascadeTransport.Fleet
      WakeConstruction.Palette Activation.Engine PortObservation.Op Publisher) (: Prints) := by
  filter_upwards
  intros
  constructor
  · intro m f h
    exact Publisher.mint (x := f.exit) h.mintMic ⟨_, h.exit⟩
      (AmbientField.Glints.mist h.fog)
  · intro m f h hv
    exact Publisher.sign h.exit ((AmbientField.Glints.visible h.fog).trans hv)
      (AmbientField.Glints.mist h.fog)

public theorem pictures :
    WStep (Tests.Instrument FrameRegistration.Ops AmbientField.Glints
      CascadeTransport.Express CascadeTransport.Fleet
      WakeConstruction.Palette Activation.Engine PortObservation.Op Canonical Funding)
        (: Portrait) := by
  filter_upwards
  intros
  rw [Canonical.eqn]
  let := Opera.gates
  constructor
  · intro m f h j p hp ε hε
    have v : Velvet f.mintIn.val.1.1 := AmbientField.Glints.velvet h.fog
    rw [← h.mintMic.val] at hp
    exact Opera.picture_mic h.mintMic.ok
      (ControllerOperation.polish h v) j hp hε
  · intro m f h hv j p hp r hr ε hε
    have zero : f.fog.r = 0 := (AmbientField.Glints.visible h.fog).trans hv
    rw [show f.exit.r.val = _ from (congrArg Prod.snd h.exit.val).symm] at hp
    exact Opera.picture_sign h.exit.ok (congrArg Prod.fst zero)
      (AmbientField.Glints.velvet h.fog) j hp hr hε
  · intro m f h x j p y hp hy n ε hε
    have k := h.micRead.ok
    exact Opera.picture_read true (x := (f.fog.val, f.enter.val, f.flash.val))
      ⟨k.1, k.2.1, k.2.2.1⟩ hp hy n hε


open Cost
open AssayBounds (cargo)

section

variable [Params]

private abbrev price := cargo 4.15

/-! ### Survey

Survey tangent (through packet read) is allowed to be as
expensive as (even slightly more expensive than) arrival.
-/

section

wvariable Bid Legacy HarmonicTransfer.FarApart

private lemma survey {k} {w : Dot Fog.X} {g : Dot Fax.X} {x y}
    (G : Glint price w) (E : ProxyFee price g.vel)
    (h : (Gates.survey .late k).At ⦗w, g, x⦘ y)
    (hx : ‖x.vel‖ ≤ cargo 6.2) :
    ‖y.vel‖ ≤ cargo 6.4 * P⁻¹ := by
  obtain ⟨b, e, c⟩ := Bid.survey.mp h.ok
  rw [← h.run]
  refine ((Legacy.survey (a := .late) (w := w) (g := g) k b e).vary G.pos.le ⟨G.fog, E⟩ x).trans ?_
  apply max_le
  · refine (mul_le_mul_of_nonneg_left ((Pkt.viewAll_le _ _).trans hx)
      (Real.exp_pos _).le).trans ?_
    trop
  · refine (mul_le_mul_of_nonneg_left ((Pkt.viewAll_le _ _).trans c)
      (mul_nonneg G.pos.le (Real.exp_pos _).le)).trans ?_
    trop

end

/-! ### Invisibility and glint -/

wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
  CascadeTransport.Express CascadeTransport.Fleet Gates
    WakeConstruction.Palette Activation.Engine PortObservation.Op

variable {m : Mode} {f : Film}

variable [HarmonicTransfer.FarApart]

private lemma glint [AmbientField.Glints] (h : Valid m f) (vis : f.vis = 0)
    (hp : ‖f.pose.vel‖ ≤ FrameRegistration.stepFee 695) :
    Glint price f.fog := by
  apply AmbientField.Glints.glint h.fog (Real.exp_pos _)
  · exact (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hp).2).1).1.trans (by trop)
  · change ‖f.vis.vel‖ ≤ _; rw [vis]; change ‖(0 : 𝓡)‖ ≤ _; trop

/-! ### Flash

Use a temporarily larger fee, exploiting cheap proxy output to get
right back to the glint fee when accounting for firmware and departure.
-/

variable [Shots]

private lemma flash [Bid] [Legacy] (h : Valid m f)
    (G : Glint price f.fog) (E : ProxyFee price f.enter.vel)
    (hl : ‖f.land.vel‖ ≤ cargo 6.2) :
    ProxyFee price f.flash.vel := by
  obtain ⟨l, r⟩ := max_le_iff.mp (max_le_iff.mp hl).1
  have cup := max_le (survey G E h.surveyL l)
    (max_le (survey G E h.surveyE (max_le_iff.mp r).1)
      (survey G E h.surveyD (max_le_iff.mp r).2))
  have less : price ≤ cargo 6.4 := by trop
  have fog : FogFee (cargo 6.4) f.fog.vel :=
    ⟨G.fog.velocity.trans (mul_le_mul_of_nonneg_right less (Real.exp_pos _).le),
      G.fog.visibility.trans (mul_le_mul_of_nonneg_right less (Real.exp_pos _).le)⟩
  exact (Shots.flash h.flash fog cup).trans (by trop)

end

/-! ### Outgoing cargo -/

section

wvariable Activation.Screens Shots HarmonicTransfer.FarApart

private lemma mint {f : Film} {a k s y}
    (G : Glint price f.fog) (F : ProxyFee price f.flash.vel) (ex : f.exit.l = 0)
    (h : (Gates.mint a k s).At f.mintIn y) :
    ‖y.vel‖ ≤ cargo 5.2 :=
  (Shots.mint h G F ex).trans (by trop)

end

/-! ### Pigment

The knob selection and pigment extraction do not increase the norm.
-/

section

private lemma inks [Scale] {d : ℕ → ResponseSwitch.Dim}
    (k : ControllerOperation.Knobs d) {C : ℝ}
      {t : ResponseSwitch.Table .late d} {x : (ControllerOperation.Late d).X}
    (a : ‖t‖ ≤ C) (b : ‖x‖ ≤ C) :
    ‖ControllerOperation.pigment d ((ControllerOperation.choose d k).out (t, x))‖ ≤ C := by
  refine ((ControllerOperation.pigment_desc d).bound _).trans ?_
  cases k with
  | none => exact b
  | some s =>
    exact ((ResponseSwitch.select s).le_of_opNorm_le_of_le
      (ResponseSwitch.select_norm _) a).trans (one_mul _).le

wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
  CascadeTransport.Express CascadeTransport.Fleet Gates
    WakeConstruction.Palette Activation.Engine PortObservation.Op
  Shots Award

private lemma pigment {m f} (h : Valid m f)
    (G : Glint price f.fog) (F : ProxyFee price f.flash.vel) :
    ‖f.tray.vel‖ ≤ price ∧ ‖f.pigment.val‖ ≤ 1 ∧ ‖f.pigment.vel‖ ≤ price := by
  have t : ‖f.tray.val‖ ≤ 1 := by rw [← h.tray.val]; exact Award.tray h.tray.ok
  have d : ‖f.dial.val‖ ≤ 1 := by rw [← h.dial.val]; exact Award.dial h.dial.ok
  have u := Shots.tray h.tray G.fog F
  have e := Shots.dial h.dial G.fog F
  rw [← h.pigment.run, ← h.lit.run]
  exact ⟨u, inks m.knobs (max_le_iff.mp (max_le_iff.mp t).1).1 (max_le_iff.mp d).1,
    inks m.knobs (max_le_iff.mp (max_le_iff.mp u).1).1 (max_le_iff.mp e).1⟩

end

/-! ### Issue stub -/

public theorem issue_stub :
    WStep (Activation.Screens Tests.Instrument FrameRegistration.Ops
      CascadeTransport.Express CascadeTransport.Fleet
      WakeConstruction.Palette Activation.Engine PortObservation.Op HarmonicTransfer.FarApart
      AmbientField.Glints Bid Award Legacy Hush Credit Shots PortObservation.Reads) (: Payola) := by
  filter_upwards
  intros
  constructor
  intro m f h vis hp hl
  have z := (AmbientField.Glints.visible h.fog).trans vis
  have en := Hush.enter h.enter z
  have ex := Hush.expose h.exit z
  have G := glint h vis hp
  have E : ProxyFee price f.enter.vel := by
    rw [show f.enter.vel = 0 from congrArg Dot.vel en]
    exact norm_zero.trans_le (mul_nonneg G.pos.le (Real.exp_pos _).le)
  have F := flash h G E hl
  obtain ⟨tray, ink, ink'⟩ := pigment h G F
  obtain ⟨sign, sign'⟩ := Shots.sign h.exit z G ink ink'
  refine ⟨G, E, F, tray, (ControllerOperation.aboard h.mintMic
    (ControllerOperation.polish h G.base)).small, sign, ?_, ?_, ?_⟩
  · have bits := max_le (mint G F ex h.mintL)
      (max_le (mint G F ex h.mintE) (mint G F ex h.mintD))
    have sensed : max ‖f.mintMic.vel‖ ‖f.exit.r.vel‖ ≤ cargo 5.2 :=
      max_le (mint G F ex h.mintMic) (sign'.trans (by trop))
    exact max_le (max_le bits sensed) (mint G F ex h.mintQ)
  · exact max_le (max_le (mint G F ex h.mintE2) (mint G F ex h.mintD2))
      (max_le (mint G F ex h.mintA) (mint G F ex h.mintSeed))
  · intro t
    refine (PortObservation.Reads.out_norm_le _ _).trans ((MCad.norm_apply_le _ _).trans ?_)
    rw [SmTime.norm_trace, ← h.minus.run]
    change ‖f.enter.vel + f.flash.vel + f.exit.l.vel‖ ≤ _
    rw [show f.enter.vel = 0 from congrArg Dot.vel en,
      show f.exit.l.vel = 0 from congrArg Dot.vel ex, zero_add, add_zero]
    exact le_trans F (by trop)

end StableCascade.CapsuleExposure

end

end OAI.MathematicalPhysics.NavierStokes
