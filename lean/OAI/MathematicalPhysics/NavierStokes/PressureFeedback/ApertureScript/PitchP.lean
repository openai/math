module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GatesP
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Renderer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Counter
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Pitch the P islands, both calendars

Paper III §RP. The two P islands:
* I has one pair of clock and probe;
* O receives the two-step clearance ahead of its clock and probe;
  all four slots listened to.

We use the *same* score and axis and launch words on both renderings.
Even the booth clearance voices, though depending on the actual Ghost
signal, agree after yaw.

We pair horizontally with `staffP`. In each lane-specific frame
`(x, y, d)`, the horizontal vector A is exactly x − α y: dual
to the probe to leading order by the slope bound on the mesh,
and after scalar adjustment exactly dual to the strong pitches.
Passing from one lane to another changes the frame but does not
require changing this axis field.

Static obligations here; dynamics and sales use the resulting tickets.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open NonlinearStack LeadingFrame PolarPhase
open Material
open scoped Matrix

section
variable [p : Params]

/-- Two renderings of the six slots. -/
structure Folio (I : Type) (J : ℕ) where
  i : Angles I 1
  o : Angles I 3
  slot : PS → Slot J
  mode : (KP → 𝓡) → I → 𝓡

def folioEP : Folio PolarPhase.K 16 := ⟨pad angI, pad angO, embP, pAngles⟩
def folioRP : Folio KP 5 := ⟨angI, angO, id, id⟩

/-- A vector close to dual. -/
def staffP (q : Cue) (x : AsymptoticVector3) :=
  if q = .probe then P.A x else (-P.α⁻¹) • P.A x

section
wvariable Lamp HarmonicTransfer.FarApart

private lemma marginP {fee : ℝ} (h : fee ≤ price 353.1) :
    Renderer.Margin (p.B 362.4) .ghost P.α P.α⁻¹ spreadP fee
      (‖csqrt (εP * meshP.step)‖ * ‖meshP.J‖) (price 361) where
  normalize := mul_inv_cancel₀ (inv_ne_zero (pow_ne_zero _ P.B_pos.ne'))
  one := by trop
  probe := by
    rw [Source.probePrice, norm_csqrt (mul_pos Lamp.epsP.1 Lamp.gridP.step).le]
    constructor <;> trop [Lamp.epsP.2, Lamp.gridP.width, Lamp.gridP.norm]
  loud := by trop [h, P.norm_B]
  contrast := by change _ ≤ piScale (-2.35); trop [h]
  chirp := by trop

end

namespace Folio

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} (f : Folio I J)

def focus [Farm] [Badge] : Renderer I 1 J :=
  ⟨rigI, f.i, f.slot ∘ pitchI, 0, staffP, price 353.1, broad, spreadP, price 361⟩

def halo [Farm] (w : Banner.Z I → AsymptoticVector3) : Renderer I 3 J :=
  ⟨rigO, f.o, f.slot ∘ pitchO, w, staffP, price 348, broad, spreadP, price 361⟩

/-- Requirements on a rendering and its banner at the pitch step. -/
structure Reads [Farm] [Badge] (B : Banner I J) : Prop where
  panel : PanelP B f.slot f.i f.o
  focus (t) : f.i.mode t = f.mode (angI.mode t)
  halo (t) : f.o.mode t = f.mode (angO.mode t)
  run (k) : (f.slot k).val = (f.slot 0).val + k.val
  zone : B.W ⊆ Polar.zone
  core : yard 6.28 ⊆ B.core
  ok : B.OK
  pitch (i j c) : ∀ x ∈ B.W,
    LayerMatching.pitch B (f.slot i) (f.mode (P.mode i j c)) x = P.signal i j c x
  da (i k) : B.slot k = f.slot i → B.da k = P.rate

open Polar

/-! ## Geometry -/

section
variable [HarmonicTransfer.FarApart] [Kit]

private lemma frame {x} (hx : x ∈ zone) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    let t := P.frame c x
    t.kx ⬝ᵥ P.A x = 1 ∧ t.ky ⬝ᵥ P.A x = -P.α ∧
    ‖t.kx‖ ≤ pr 291 ∧ ‖t.ky‖ ≤ 1 := by
  intro t
  obtain ⟨h, ha, hb, hd⟩ := Kit.axes.frameP x hx c
  have hv : t.Valid := by simp [GramTriple.Valid, t, h]
  have e : P.A x = t.x - P.α • t.y := (add_sub_cancel_right _ _).symm
  have hnx : ‖t.kx‖ ≤ pr 291 := by
    rw [ha, hd]
    trop [hc, (Kit.axes.dr_price.jet x hx).norm, (Kit.axes.phi_price.jet x hx).norm]
  refine ⟨?_, ?_, hnx, ?_⟩
  · rw [e, dotProduct_sub, dotProduct_smul, hv.kx_x, t.kx_y, smul_zero, sub_zero]
  · rw [e, dotProduct_sub, dotProduct_smul, t.ky_x, hv.ky_y, smul_eq_mul, mul_one, zero_sub]
  · rw [hb]
    have hz : ‖Z‖ = 1 := norm_asymptoticUnitVec _
    trop [P.norm_B, hnx, hz]

private lemma strong {x} (hx : x ∈ zone) {q : Cue} (hq : q ≠ .probe)
    {c} (hc : ‖c‖ ≤ 1) :
    Renderer.Spot (P.frame c x).ky (P.frame c x).ky (staffP q x) (price 361) := by
  obtain ⟨_, hy, _, hn⟩ := frame hx hc
  refine ⟨rfl, ?_, hn.trans (by trop)⟩
  have hα : P.α ≠ 0 := inv_ne_zero (pow_ne_zero _ P.B_pos.ne')
  rw [staffP, ite_eq_right hq, dotProduct_smul, hy, smul_eq_mul, neg_mul_neg,
    inv_mul_cancel₀ hα, sub_self, norm_zero]
  exact zero_lt_one

private lemma probe [Farm] [Badge] [Lamp] {x} (hx : x ∈ zone)
    {c} (hc : ‖c‖ ≤ 1) {j} (hj : j ∈ meshP.keys) :
    Renderer.Spot (RegistrationParameters.probeK (meshP.slope j) (P.frame c x))
      (RegistrationParameters.probeK (meshP.slope j) (P.frame c x)) (staffP .probe x) (price 361) := by
  obtain ⟨ha, hb, h₁, h₂⟩ := frame hx hc
  refine ⟨rfl, ?_, ?_⟩
  · rw [staffP, ite_eq_left rfl, RegistrationParameters.probeK, add_dotProduct, smul_dotProduct, ha, hb]
    simpa [mul_comm] using Lamp.gridP.tilt _ hj
  unfold RegistrationParameters.probeK
  trop [h₁, h₂, Lamp.gridP.max _ hj]

end

omit p in
set_option backward.isDefEq.respectTransparency false in
private lemma single (i : PS) : Pi.single (KP.main i) 1 = P.mode i 0 0 := by
  funext k
  cases k <;> simp [P.mode, Pi.single_apply]

variable [Farm] [Badge]
variable [HarmonicTransfer.FarApart]

namespace Reads
variable {f} {B : Banner I J} (h : Reads f B)
include h

lemma spotI [Kit] [Lamp] {t} (ht : scoreI.OKTag t) {x} (hx : x ∈ B.W) :
    Renderer.Spot (LayerMatching.pitch B (f.slot (pitchI t.cue)) (f.i.mode t) x)
      (rigI.freq t x) (staffP t.cue x) (price 361) := by
  rw [h.focus]
  have hc : ‖(0 : 𝓡)‖ ≤ 1 := by simp
  cases t with
  | one | two => cases ht
  | clock i =>
    erw [h.pitch 0 0 0 x hx]
    change Renderer.Spot _ ((1 : 𝓡) • _) _ _
    rw [one_smul]
    exact strong (q := .clock) (h.zone hx) (by decide) hc
  | probe i b j =>
    erw [h.pitch 1 j 0 x hx]
    exact probe (h.zone hx) hc ht.2

lemma spotO [Kit] [Lamp] {t} (ht : scoreO.OKTag t) {x} (hx : x ∈ B.W) :
    Renderer.Spot (LayerMatching.pitch B (f.slot (pitchO t.cue)) (f.o.mode t) x)
      (rigO.freq t x) (staffP t.cue x) (price 361) := by
  rw [h.halo]
  cases t with
  | one =>
    erw [Angles.mode, single 2, h.pitch 2 0 0 x hx]
    change Renderer.Spot (P.frame 0 x).ky ((1 : 𝓡) • (frameO 0 x).ky) _ _
    rw [one_smul, frameO, Fin.val_zero, Nat.cast_zero, neg_zero]
    exact strong (q := .one) (h.zone hx) (by decide) (by simp)
  | two =>
    erw [Angles.mode, single 3, h.pitch 3 0 0 x hx]
    change Renderer.Spot (P.frame (-1) x).ky ((1 : 𝓡) • (frameO 1 x).ky) _ _
    rw [one_smul, frameO, Fin.val_one, Nat.cast_one]
    exact strong (q := .two) (h.zone hx) (by decide) (by simp)
  | clock i =>
    erw [h.pitch 4 0 (-i.val) x hx]
    change Renderer.Spot _ ((1 : 𝓡) • _) _ _
    rw [one_smul]
    exact strong (q := .clock) (h.zone hx) (by decide) (selectorO i).2
  | probe i b j =>
    erw [h.pitch 5 j (-i.val) x hx]
    exact probe (h.zone hx) (selectorO i).2 ht.2

lemma axis [Kit] (q) : Renderer.Axis B (staffP q) (price 361) := by
  have sub : B.xdirs ⊆ elbow := fun x hx =>
    Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (show ‖x‖ ≤ (price 300)⁻¹ from h.panel.focus.canopy.rooms hx).trans (by trop))
  have hr : RegularOn P.A B.W :=
    (Kit.axes.R_price.reg.add Kit.axes.D_price.reg).mono h.zone
  have hj x (hx : x ∈ B.W) : JetBound B.xdirs P.A x (price 291) :=
    (((Kit.axes.R_price.jet _ (h.zone hx)).add (Kit.axes.D_price.jet _ (h.zone hx))).mono_set
      sub).mono (max_le le_rfl le_rfl)
  have hv x : P.A x 2 = 0 := by
    simp [P.A, Polar.R, dr]
  unfold staffP
  split_ifs
  · exact ⟨hr, fun x hx => (hj x hx).mono (by trop), fun _ _ => hv _⟩
  · exact ⟨(RegularOn.const _).smul hr,
      fun x hx => ((JetBound.const _).smul (hj x hx)).mono (by trop [P.norm_B]),
      fun x _ => by simp [hv]⟩

lemma tuning {w v} (ht : Tuning B (f.slot 0) w v) : (f.halo w).Tuning B (p.B 362.5) v := by
  have hs (i) : f.slot 0 ≤ f.slot i := by
    change (f.slot 0).val ≤ _
    exact (h.run i).ge.trans' (Nat.le_add_right _ _)
  constructor
  · refine ⟨?_, ?_, fun z hz =>
      ⟨(ht.price z hz).1.trans ?_, (ht.price z hz).2.trans ?_⟩⟩
    · erw [h.panel.slotO .one]
      exact ht.first _ (hs _)
    · erw [h.panel.slotO .two]
      exact ht.second _ (hs _)
    all_goals change _ ≤ price 348; trop
  · exact ht.price
  · intro z hz z' hz' hd hv
    have ⟨h₁, h₂⟩ := ht.pair z' hz' z hz hd hv
    have hn : (price 363)⁻¹ ≤ price 348 * ‖spreadP‖⁻¹ := by trop
    exact ⟨h₁.trans hn, h₂.trans hn⟩
  · exact ht.tiny _ (hs _)
  · exact fun z hz => (ht.skew z hz).trans (by trop)
  · exact ht.block

variable [Lamp] [Kit]

lemma priceI [RoomsP] (v) : f.focus.Price B (p.B 362.4) (p.B 362.5) v where
  stand := h.panel.focus
  order := ⟨(fun hr => by cases hr), (h.run 1).symm⟩
  slot := h.panel.slotI
  usage q hq := by
    have e := h.panel.uses (pitchI q)
    rw [pennants, sheet_pitchI _ _ hq] at e
    exact e
  ok := h.ok
  core := fun _ hx => h.core (yard_mono (by norm_num) hx.1)
  zone _ := RoomsP.coversI
  tuning hr := by cases hr
  margin := marginP le_rfl
  da q _ := by erw [h.da _ _ (h.panel.slotI q)]; trop
  axis q _ := h.axis q
  spot _ ht _ hx _ := h.spotI ht hx

lemma priceO {w v} (ht : Tuning B (f.slot 0) w v) :
    (f.halo w).Price B (p.B 362.4) (p.B 362.5) v where
  stand := h.panel.halo
  order := by
    have step {i j} (e : i.val + 1 = j.val) : (f.slot i).val + 1 = (f.slot j).val := by
      rw [h.run i, h.run j, Nat.add_assoc, e]
    exact ⟨fun _ => ⟨step rfl, step rfl⟩, step rfl⟩
  slot := h.panel.slotO
  usage q _ := by
    have e := h.panel.uses (pitchO q)
    rw [pennants, sheet_pitchO] at e
    exact e
  ok := h.ok
  core := (yard_mono (by norm_num)).trans h.core
  zone _ := fun _ _ => trivial
  tuning _ := h.tuning ht
  margin := marginP (fee := price 348) (by trop)
  da q _ := by erw [h.da _ _ (h.panel.slotO q)]; trop
  axis q _ := h.axis q
  spot _ ht _ hx _ := h.spotO ht hx

end Reads
end Folio

/-! ## Both calendars -/

wvariable FlagsP

private lemma readsEP [CoupledStages.HasStageBounds] : folioEP.Reads CoupledStages.banner where
  panel := FlagsP.ep
  focus := mode_pad _
  halo := mode_pad _
  run _ := rfl
  zone := CoupledStages.HasStageBounds.surface.annulus.zone
  core := CoupledStages.HasStageBounds.core.symm.subset
  ok := CoupledStages.HasStageBounds.facts.ok
  pitch := CoupledStages.HasStageBounds.facts.signalP
  da i k := by
    rw [CoupledStages.HasStageBounds.surface.uses.slot, CoupledStages.HasStageBounds.surface.uses.da]
    cases k with
    | inr _ => exact fun _ => rfl
    | inl k =>
      intro h
      have he : (E.slot k).val = 11 + i.val := congrArg Fin.val h
      have hb : (E.slot k).val < 11 := (E.slot k).isLt
      omega

private lemma readsRP [RP.Ink] : folioRP.Reads RP.banner where
  panel := FlagsP.rp
  focus _ := rfl
  halo _ := rfl
  run _ := (Nat.zero_add _).symm
  zone := RP.Ink.surface.annulus.zone
  core := by rw [RP.Ink.core]; exact yard_mono (by norm_num)
  ok := RP.Ink.facts.ok
  pitch := RP.Ink.facts.signalP
  da i k _ := by rw [RP.Ink.surface.uses.da]; rfl

end

section

wvariable CoupledStages.Harp RP.Harp CoupledStages.StageGeometry RP.BannerID
  Farm Badge Params

/-- Renderings on the slots used later for sales. -/
class PlaybackP : Prop where
  ie : scoreI.Plays (pad angI) CoupledStages.banner CoupledStages.focus.isle 11 12
  ir : scoreI.Plays angI RP.banner RP.focus.isle 0 1
  ore : scoreO.Plays angO RP.banner RP.halo.isle 4 5

end

open Playbill.GhostID

omit [Scale] in
theorem pitchPDeck [Kit] :
    WStep (HarmonicTransfer.FarApart YardLaws Lamp RoomsP FlagsP Forks
      CoupledStages.HasStageBounds CoupledStages.Voucher RP.Ink RP.Calendar)
      (CoupledStages.Harp CoupledStages.CastTicket RP.Harp
        RP.CastTicket RungP PlaybackP : HarpReplay) := by
  filter_upwards with p
  intros
  let ie := folioEP.focus
  let oe := folioEP.halo g.spin
  let ir := folioRP.focus
  let o := folioRP.halo g.spinP
  let _ : CoupledStages.Harp := ⟨ie.deck CoupledStages.banner CoupledStages.A,
    oe.deck CoupledStages.banner CoupledStages.G⟩
  let _ : RP.Harp := ⟨ir.deck RP.banner RP.A, o.deck RP.banner RP.A⟩
  have pe := readsEP.priceI (price 423)⁻¹
  have qe := readsEP.priceO Forks.ep
  have pr := readsRP.priceI (price 440)⁻¹
  have qr := readsRP.priceO Forks.rp
  refine ⟨‹CoupledStages.Harp›, ⟨rfl, rfl, rfl, rfl, rfl, rfl, pe.ticket _, qe.ticket _⟩,
    ‹RP.Harp›, ⟨rfl, rfl, rfl, rfl, rfl, rfl, pr.ticket _, qr.ticket _⟩,
    ⟨pe.grip, qe.grip, pr.grip, qr.grip, ?_, ?_, ?_⟩,
    ⟨pe.plays _, pr.plays _, qr.plays _⟩, ⟨?_, ?_⟩⟩
  · intro x hx hw
    exact qr.both_zero ⟨hw, trivial⟩ rfl ((RoomsP.fullO x hx).trans_ne one_ne_zero) rfl
  · intro q
    cases q <;> rfl
  · intro q
    cases q <;> rfl
  · intro i hi
    induction i using sheet_cases with
    | halo q => exact False.elim ((ge_pitchO q).not_gt hi)
    | focus q hq =>
      change replay (folioEP.focus.bo CoupledStages.banner q).reed (folioRP.focus.bo RP.banner q).reed
      rw [pe.order.bo hq, pr.order.bo hq]
      refine ⟨rfl, funext fun z => ?_⟩
      exact (scoreI.voice_pad angI q z (w := ie.pins) (v := ir.pins) rfl rfl).symm
  · intro i hi
    induction i using sheet_cases with
    | focus q => exact False.elim ((lt_pitchI q).not_ge hi)
    | halo q =>
      change replay ((folioEP.halo g.spin).bo CoupledStages.banner q).reed
        ((folioRP.halo g.spinP).bo RP.banner q).reed
      rw [qe.order.bo (useO q), qr.order.bo (useO q)]
      refine ⟨rfl, funext fun z => ?_⟩
      exact (scoreO.voice_pad angO q z (w := oe.pins) (v := o.pins) rfl rfl).symm

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
