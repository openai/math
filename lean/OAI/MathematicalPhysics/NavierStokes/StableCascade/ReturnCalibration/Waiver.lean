module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Projection
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Deployment
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paper IV RC — Waiving the suffix

Return to absolute aperture equations. Until the truncation, the
maneuver's final relative price is good enough; we pay the baseline
bias (itself a far finer error). To extend to the end of the slot,
use Lipschitz variation over a short suffix.

Notably, the exterior discrepancy uses the requested trail of
values on the **warped** slot clock. On the checked times the
warp is identity; the warped trail is still Lipschitz over
the suffix, which is plenty.

The warp in transmitting a child's field remains in force
throughout.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set Coupon Home Slot
open scoped FastCol

section

variable [Scale] [p : Params] [Width] [Home] [Repinning.Base] [MainWind] [MinusWind]

abbrev issuedPack := address.1
abbrev mainWind := MainWind.get address
abbrev minusWind := MinusWind.get address

def inwardError : Line := fun t =>
  receive (Slot.phi t) (mainWind (Slot.phi t)) +
  (inward issuedPack.H t - issuedPack.H t) +
  receive (Slot.phi t) (fun _ => Slot.boost)

def outwardError : Line := fun t =>
  send (mainWind t) +
  (outward issuedPack.J t - issuedPack.J (Slot.warp t)) +
  send (minusWind t)

/-- Sharp residual through the entire spent interval. -/
structure Waiver : Prop where
  inwardError {t} : t ∈ spent → ‖inwardError t‖ ≤ finalBill
  outwardError {t} : t ∈ spent → ‖outwardError t‖ ≤ finalBill

end

section

variable [Scale] [p : Params]

/-- Tail of the slot. -/
abbrev cut := Slot.phi^[Ex.depth] 0
abbrev tip := Icc cut Slot.last

lemma cut_spent : cut ∈ spent :=
  ⟨zero_le_one.trans Slot.one_le_depth_zero,
    ((Slot.phi_mono.iterate Ex.depth) Slot.last_pos.le).trans_eq (Slot.phi_iter_last _)⟩

lemma cut_tip : cut ∈ tip :=
  ⟨le_rfl, cut_spent.2⟩

lemma tip_one : tip ⊆ Icc 1 Slot.last :=
  Icc_subset_Icc_left Slot.one_le_depth_zero

lemma tip_spent : tip ⊆ spent :=
  Icc_subset_Icc_left cut_spent.1

lemma tip_phi {t} (ht : t ∈ tip) : Slot.phi t ∈ tip :=
  ⟨ht.1.trans (Slot.le_phi ht.2), (Slot.phi_mono ht.2).trans_eq Slot.phi_last⟩

lemma tip_fee [FarApart] {t} (ht : t ∈ tip) :
    tier 1001 * ‖t - cut‖ ≤ finalBill := by
  have k := (hours_norm_sub (Icc_subset_hours (tip_spent ht)) ht.1).trans_eq
    (reach_origin depth_le_suffix)
  apply (mul_le_mul_of_nonneg_left k (Real.exp_pos _).le).trans
  rw [Slot.norm_beat_exp]
  trop

variable {x y : Ports.Jet}

private lemma tiny_add (hx : ‖x‖ ≤ finalBill) (hy : ‖y‖ ≤ finalBill) :
    ‖x + y‖ ≤ finalBill :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

/-- Moving a reading in the short suffix. -/
def Flick (f : Line) := ∀ t ∈ tip, ‖f t - f cut‖ ≤ finalBill

/-- End of the calculation with a moving body reading `f`,
a historical transaction `g` (transmitted minus requested port)
and a companion `c`, constant on the suffix. -/
lemma Flick.finish [FarApart] [Coupon] [Pillar]
    {f g c : Line} (hf : Flick f) (hg : MovingDomain.PathExtensionBound dial.clock g (tier 1001))
    (k) (hc : ∀ t ∈ tip, c t = k)
    (h : ∀ t ∈ check, ‖f t + g t + c t‖ ≤ finalBill)
    {t} (ht : t ∈ spent) :
    ‖f t + g t + c t‖ ≤ finalBill := by
  rcases le_total t cut with e | e
  · exact h t ⟨ht.1, e⟩
  have ht' : t ∈ tip := ⟨e, ht.2⟩
  rw [← sub_add_cancel (f t + g t + c t) (f cut + g cut + c cut)]
  apply tiny_add _ (h _ ⟨cut_spent.1, le_rfl⟩)
  rw [hc _ ht', hc _ cut_tip, add_sub_add_right_eq_sub, add_sub_add_comm]
  apply tiny_add (hf t ht')
  have hs := (uIcc_subset_Icc cut_spent ht).trans Icc_subset_hours
  refine ((hg.val.ni.mono hs).norm_sub_le'
    (fun x hx => (hg.diff Pillar.dial_ok.clock (hs hx)).hasDerivAt.hasDerivWithinAt)
    (fun x hx => hg.dot.bound (hs hx))).trans ?_
  rw [mul_comm]
  exact tip_fee ht'

open VJet

lemma gain_reduce [HarmFrame] (s : Reader) {L : Ports.Jet →L[𝓡] Ports.Jet} (hL : ‖L‖ ≤ 1)
    {v w} (hv : NearlyInternalOn v s.domain) (hw : NearlyInternalOn w s.domain) {A}
    (h : ∀ x ∈ s.domain, ‖v x - w x‖ ≤ A) :
    ‖L (s.apply Slot.highPort v) - L (s.apply Slot.highPort w)‖ ≤ A := by
  rw [← map_sub, ← s.apply_sub _ hv hw]
  exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
    (s.norm_apply_le _ (hv.sub hw) h))

end

section

open VJet

variable [Scale] [p : Params] [FarApart] [Marker] [Verge]
variable [Return.Baseline] [HarmFrame] [HarmColShift]

lemma flick_final {f} (hf : FinalLip Marker.level f) :
    Flick (fun t => send (land f t)) ∧
      Flick (fun t => receive (Slot.phi t) (land f (Slot.phi t))) := by
  obtain ⟨b, desc, lip⟩ := hf
  -- Late agreement and slope bound on observations.
  have agree {t} (ht : t ∈ tip) : EqOn (land f t) (b t) (watch t) :=
    desc.land_eq (tip_spent ht)
      (.le (Verge.range.2.trans (le_trans (by norm_num) (tip_one ht).1)))
  have move {t s x y} (ht : t ∈ tip) (hs : s ∈ tip)
      (hx : x ∈ watch t) (hy : y ∈ watch s) :
      ‖land f t x - land f s y‖ ≤ tier 1001 * max ‖t - s‖ ‖x - y‖ := by
    rw [agree ht hx, agree hs hy]
    exact lip (tip_one ht) (tip_one hs) hx hy

  have hours' {s} (hs : s ∈ tip) := Icc_subset_hours (tip_spent hs)
  have phi' {s} (hs : s ∈ tip) := mem_image_of_mem Slot.phi (hours' hs)
  have visible := visible_land f
  have hc := cut_tip
  constructor
  · intro t ht
    refine (gain_reduce Reader.shell norm_sendScale (visible.send _ (hours' ht))
      (visible.send _ (hours' hc)) ?_).trans (tip_fee ht)
    intro x hx
    have hw {s} : sendAt x ∈ watch s := Or.inl ⟨x, hx, rfl⟩
    refine (move ht hc hw hw).trans ?_
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  · intro t ht
    refine (gain_reduce Reader.ball norm_receiveScale (visible.receive _ (phi' ht))
      (visible.receive _ (phi' hc)) ?_).trans (tip_fee ht)
    intro x hx
    have hw {s} (hs : s ∈ tip) : receiveAt (Slot.phi s) x ∈ watch (Slot.phi s) :=
      Or.inr (Or.inl ⟨phi' hs, x, hx, rfl⟩)
    refine (move (tip_phi ht) (tip_phi hc) (hw ht) (hw hc)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [receiveAt, receiveAt, add_sub_add_right_eq_sub,
      Slot.center_sub_center, norm_smul, Slot.norm_boost,
      norm_sub_rev (Slot.phi cut), Slot.phi_sub_phi, norm_div, div_eq_mul_inv, mul_assoc]
    exact max_le (mul_le_of_le_one_right (norm_nonneg _) (by trop []))
      (mul_le_of_le_one_right (norm_nonneg _) (by trop []))

end

section

wvariable Daybreak Moonlight MinusProjection

lemma minusWind_off {t} (ht : t ∈ spent) (h : 1 ≤ t) : minusWind t = 0 := by
  rw [minusWind, MinusProjection.source]
  exact off_land (Moonlight.off Daybreak.held) ht (lt_of_lt_of_le (by norm_num) h)

variable [FarApart] [Biases] [HarmFrame]

lemma on_check {t} (ht : t ∈ check) :
    ‖inwardError t‖ ≤ finalBill ∧ ‖outwardError t‖ ≤ finalBill := by
  have h : t ∈ spent := ⟨ht.1, ht.2.trans cut_spent.2⟩
  have r : minusWind (Slot.phi t) = 0 := by
    have hp : 1 ≤ Slot.phi t := (Slot.phi_zero.symm.trans_le (Slot.phi_mono ht.1))
    exact minusWind_off ⟨zero_le_one.trans hp, (Slot.phi_mono h.2).trans_eq Slot.phi_last⟩ hp
  have k := Icc_subset_hours h
  obtain ⟨e, a, d⟩ := Daybreak.accurate
  have l : ‖(account address).1 t‖ ≤ finalBill :=
    (congrArg norm (a.left ht)).trans_le (d.h.val.bound k)
  have m : ‖(account address).2 t‖ ≤ finalBill :=
    (congrArg norm (a.right ht)).trans_le (d.j.val.bound k)
  constructor
  · refine le_of_eq_of_le (congrArg norm ?_)
      (tiny_add ((Biases.inward t h).trans (by trop)) l)
    simp only [inwardError, account, balance, due, extra, emit, funds, Bill.trim, request,
      Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, indicator_of_mem k]
    unfold minusWind at r
    rw [r, receive_zero, Pack.H, inward_add, Pi.add_apply, Pi.add_apply]
    abel
  · refine le_of_eq_of_le (congrArg norm ?_)
      (tiny_add ((Biases.outward t h).trans (by trop)) m)
    simp only [outwardError, account, balance, due, extra, emit, funds, Bill.trim, request,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, indicator_of_mem k]
    rw [Slot.warp_through ht.2, Pack.J, outward_add, Pi.add_apply, Pi.add_apply]
    abel

wvariable Slate Pillar Verge Sunlight MainProjection

theorem waive [HarmColShift] : Waiver := by
  have hv := Daybreak.held.ready
  have hf : MovingDomain.PathExtensionBound dial.clock issuedPack.H
    (tier 299) := (Slate.h hv.pack).hist
  obtain ⟨hj, hs⟩ := Slate.exterior hv.pack
  have hd := Pillar.dial_ok
  obtain ⟨out, inn⟩ :
      Flick (fun t => send (mainWind t)) ∧
      Flick (fun t => receive (Slot.phi t) (mainWind (Slot.phi t))) := by
    rw [mainWind, MainProjection.source]
    exact flick_final (Sunlight.play hv).endures
  constructor
  · intro t ht
    refine inn.finish (((hd.transfers.inward_pathExtensionBound hf).sub hf hd.clock).mono (by trop))
      (receive 0 (fun _ => Slot.boost)) (fun _ _ => rfl) (fun _ h => (on_check h).1) ht
  · intro t ht
    have k := (hd.transfers.outward_pathExtensionBound hj hs).sub_same (Slate.j hv.pack).hist hd.clock
    refine out.finish (k.mono (by trop)) (send 0) ?_ (fun _ h => (on_check h).2) ht
    intro t' ht'
    rw [minusWind_off (tip_spent ht') (tip_one ht').1]

end

end StableCascade.ReturnCalibration

/-!
## Answer to the aperture ports

Playback at the issued apertures. On this unposed spool, the
two answers returned by Beam are the absolute aperture discrepancies.
Velocity agreement is used at aperture points only. Beam's
transmissions agree with the ones in `inwardError` and `outwardError`. The waiver applies,
resolving through the short suffix.
-/

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports Repinning Set FrameRegistration Score Home Slot
open PortObservation
open scoped FastCol

section
wvariable Script Sun Moon

/-- Virtual slot read stage inputs, with its reports. -/
def spool : PortObservation.Payload.X :=
  ((((post address.1).1.2.1, (dispatch address.1).2.2.2.1), 0),
    Sun.program address, Moon.program address)

open PortObservation.Op

/-- Unposed clock reset and the final reading error on the spent slot. -/
class Playback [PortObservation.Op] : Prop where
  zero : (post address.1).1.1.1.2 = 0
  admissible : send.Ok spool
  residual : ‖send.out spool‖ ≤ Real.exp (-Budget.vp 936)

variable [Rest.Law]

lemma straight : Straight spool :=
  straight_rest Script.rest_eq.symm _ rfl rfl

lemma shot_post [Reads] {t} (ht : t ∈ Age.life) :
    shot (focus spool t) =
      (PortObservation.interior (placement spool t) (mainTape spool t) +
        plunge (placement spool t) (PortObservation.regular spool t),
      PortObservation.exterior (mainTape spool t) +
        rise (placement spool t) (beacon spool t)) := by
  rw [focus, straight.fixed t ht]
  exact shot_front (straight.placed t ht) ..

end

section
wvariable Daybreak Script Rest.Law Sun Moon Slate

lemma rise_post {t} (ht : t ∈ Age.life) :
    rise (placement spool t) (beacon spool t) = outward issuedPack.J t.col := by
  rw [outward]
  rcases lt_or_ge t 1 with h | h
  · -- Corner: although the Hyper time is pre-cavity, its shadow could be one.
    have e := (during ht).le Age.projectsTo_one h.le
    have s : t.col ≤ Slot.phi startup :=
      e.trans (Slot.phi_zero.symm.trans_le (Slot.phi_mono startup_pos.le))
    have m := (Slate.exterior Daybreak.held.ready.pack).2
    rw [straight.pre t ⟨ht.1, h⟩, map_zero, m.child_eq_zero s, map_zero]
  · have hc : t ∈ cavity := ⟨h, ht.2⟩
    rw [straight.pole t hc, straight.beacon t hc, (Script.reads (child_mem hc)).2.1,
      shadow, Function.comp_apply, during_child ht, child_after (one_le_col hc)]
    rfl

wvariable Reads MainProjection MinusProjection
variable [HarmFrame]

lemma answer_norm (w : Waiver) {y} (r : Readout (.rest spool) y) : ‖y.val‖ ≤ finalBill := by
  have h : 0 ≤ finalBill := inv_nonneg.mpr (Real.exp_pos _).le
  have main := MainProjection.light Daybreak.held.ready
  refine max_le (MCad.norm_le (fun t => ?_)) (MCad.norm_le (fun t => ?_))
  · by_cases ht : t ∈ Age.life
    swap
    · rw [(r.idle ht).1, norm_zero]; exact h
    have hc := dn_mem ht
    have hs := cavity_subset hc
    have in_seen : PortObservation.interior (pole (Age.dn t)) (mainTape spool (Age.dn t)) =
        receive (Age.dn t).col (mainWind (Age.dn t).col) :=
      receive_congr (fun _ hx => main _ hs (Or.inr (Or.inl ⟨
        ⟨_, Icc_subset_hours (during_slot ht), (during_parent ht).symm⟩, hx⟩)))
    rw [r.k ht, RegularStages.Dot.rest_val, straight.warp t ht, zero_smul, sub_zero, shot_post hs]
    dsimp only
    rw [straight.pole _ hc, in_seen, straight.regular _ hc, (Script.reads hs).1,
      (Script.reads ht).1, pole, during_parent ht, add_sub_right_comm, add_sub_assoc]
    exact w.inwardError (during_slot ht)
  · by_cases ht : t ∈ Age.life
    swap
    · rw [(r.idle ht).2.1, norm_zero]; exact h
    have side := MinusProjection.light Daybreak.held
    have m : PortObservation.exterior (mainTape spool t) = send (mainWind t.col) :=
      send_congr (fun _ hx => main _ ht (Or.inl hx))
    have s : PortObservation.exterior (sideTape spool t) = send (minusWind t.col) :=
      send_congr (fun _ hx => side _ ht (Or.inl hx))
    rw [r.j ht, RegularStages.Dot.rest_val, shot_post ht]
    dsimp only
    rw [rise_post ht, m, s, (Script.reads ht).2.1, add_sub_right_comm, add_sub_assoc]
    exact w.outwardError (during_slot ht)

end

open RegularStages

theorem answer [HarmFrame] [HarmColShift] :
    WStep (FarApart Daybreak Script Rest.Law Slate Reads Op.Law
      Biases Pillar Verge Sunlight MainProjection MinusProjection
      Sunfare Moonlight) (: Playback) := by
  filter_upwards
  intros
  have v := Daybreak.held
  have size : ‖spool‖ ≤ cap := by
    have p : ‖post issuedPack‖ ≤ cap := (Slate.norm v.ready.pack).trans (by trop)
    have z : ‖(0 : MCad 𝓡)‖ ≤ cap := norm_zero.trans_le (Real.exp_pos _).le
    have L {a b : ℝ} (h : max a b ≤ cap) : a ≤ cap := (le_max_left ..).trans h
    have R {a b : ℝ} (h : max a b ≤ cap) : b ≤ cap := (le_max_right ..).trans h
    refine max_le (max_le (max_le ?_ ?_) z) (max_le ?_ ?_)
    · exact L (R (L p))
    · exact L (R (R (R (R (L (L p))))))
    · exact (Sunfare.breeze v.ready).trans (by trop)
    · exact (Moonlight.norm v).trans (by trop)
  have ready : PortObservation.Ready spool := by
    refine ⟨size, fun t ht => ?_, straight.placed⟩
    rw [straight.fixed t ht, sub_self, norm_zero]
    exact inv_nonneg.mpr (Real.exp_pos _).le
  have h := (Op.Law.ok spool).mpr ready
  have r := Op.Law.read (Op.Law.reg.at_rest h)
  refine ⟨?_, h, (answer_norm waive r).trans (by trop)⟩
  rw [← Script.rest_eq]
  have pair := rateReads.pair rateReads
  apply pair.ext
  intro t
  exact (congrArg (·.1.1.1.2) (Rest.Law.look H J t)).trans (map_zero (pair.lin t)).symm

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
