module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.PayAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.PostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.SlotLink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstCPAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.ThirdPacketBurstMoor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRoster -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Sender -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineStem -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.Stitch -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# P delivery theorem

Combine

* sender and mail equation (`Fifth.Delivery.Sender`),
* sharp comparison of mail with slot prescription, per packet
  (`Fifth.Line.Stem`),

via packet summation and the slot identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

noncomputable section
open scoped Accelerate FastAdditive

namespace Del
open scoped Price
open Fifth ER Packet Line

variable [Epoch]

namespace Express
open scoped Dominance

/-! ## Packet roll to field bounds, applied to posted waves -/

theorem swellBounds [Ladder] [Kit] [IsChorale] : SwellBounds where
  light hi h d := by
    obtain ⟨h₁, h₂⟩ := verse_band hi (by
        evt [h.swell_supp, seg_flight hi] with h hs
        intro x hx
        exact ⟨(h x hx).1, Or.inr (hs (h x hx).2)⟩) h.swell_roll (by price only)
    have hs : d.bare.Sub (View.all K _) := fun _ _ => ⟨trivial, .refl⟩
    exact ⟨h₁.weaken hs (by omega) (by price only) (by price only),
      h₂.weaken hs (by omega) (by price only) (by price only)⟩

/-! ## Summing

The minus-shortfall will match (at delivery price) the sum of

* the nominal flare,
* the desired linear injection (`want` per birth).

Here we compare to the actual mail, giving the slot estimate in
`diff_mail`. See `delivers` for relating minus-shortfall itself.
-/

def want [Cur] (h : TenF) (F : ℤ → FVec) : BID → CLight :=
  injOne (h, F, scaleCoeff h)

def diff [Cur] (h : TenF) (d : LowDrive) (F : ℤ → FVec) : BID → CLight :=
  actual (lowLF h, d) - spark - want h F

abbrev Choir (r : ℝ) (f : ℋ (BID → CLight)) :=
  Sings (Source.m rates - 1) (fun _ _ => K.val ^ r) f

theorem Choir.slot {f : ℋ (BID → CLight)} {r : ℝ} (hf : Choir r f)
    {g : ℋ TenF} (he : Ev (g = chorus f)) : Slot 0 r g := by
  refine ⟨f, he, fun i hi => ?_⟩
  unfold slotWeight
  simpa using hf i hi

theorem Choir.sub [IsChorale] {r s : ℝ} {f g : ℋ (BID → CLight)}
    (hf : Choir r f) (hg : Choir s g) (hrs : s ≤ r) : Choir r (f - g) :=
  fun i hi => (hf i hi).sub ((hg i hi).relax hi fun _ _ => by dominance only [hrs]) hi

section
variable [Ladder] [IsChorale] [Kit] {v : ℋ Fifth.Low}

theorem actual_choir (hv : Low.Good v) :
    Choir (3000+10*p) (actual v) := by
  intro i hi
  unfold actual
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ hf hg => hf.add hg hi) CPAt.zero
    (fun m _ => (posted hi m (template_msg hi m) hv).post_mail)

theorem cap (hv : Low.Good v) :
    (workV 20).Cap eps0 (chorus (actual v)) :=
  ((((actual_choir hv).slot (Ev.all rfl)).band_all le_rfl).restrict
    View.of_sub_all).cap.mono (by price only)

end

variable [PayKit] {i : ℋ BID} {h : ℋ TenF} {d : ℋ LowDrive} {F est : ℋ (ℤ → FVec)}

theorem diff_support [Kit] [Dock] (hi : Born i) :
    Ev (∀ x, diff h d F i x ≠ 0 → x 0 ∈ window (birth i)) := by
  evt [actual_supp, Dock.slot hi, PayKit.support] with ha hs hp
  intro x
  contrapose!
  intro hx
  have ea : actual (lowLF h, d) i x = 0 := of_not_not (fun h => hx (ha _ _ x h))
  have es : spark i x = 0 := of_not_not (fun h => hx (hs x h))
  have ep : want h F i x = 0 := of_not_not (fun h => hx (hp _ _ x h))
  simp [diff, ea, es, ep]

variable [Ladder] [Services] (hh : Delivery h F est) (hd : Carries act h est d)
include hh hd

/-- Value bound via the stamp and the Taylor comparison. -/
theorem diff_bd (hi : Born i) {x : ℋ (X 4)}
    (hx : Ev (x 0 ∈ window (birth i))) :
    K.g.Dom (diff h d F i x)
      ((birth i).d (x 0) ^ (Source.m rates-1) * K.val ^ (-uBudget-0.04)) := by
  have h₁ := compare_stamp hh hd hi x (PayKit.bill_range hi hx).2
  have h₂ := (PayKit.sharp hh.clean hh.frame hi).2 x
  have hb : K.Bd (-uBudget-0.04) (bill i x • diff h d F i x) := by
    refine ((h₁.mono (by price only)).add (h₂.mono (by price only))).congr (Ev.all ?_)
    intro _
    simp only [Pi.add_apply, Pi.sub_apply, ← smul_add, sub_add_sub_cancel, diff, want, sub_sub]
  refine (Gauge.Dom.smul .refl hb.dom).congr (Ev.all ?_)
  intro _
  rw [smul_smul, bill, ← Real.rpow_add (Birth.d_pos _ _), sub_add_sub_cancel, sub_self,
    Real.rpow_zero, one_smul]

theorem diff_mail [IsChorale] [Dock] :
    Slot 0 (-uBudget-0.04) (chorus (actual (lowLF h, d)) - (flare + inject h F (scaleCoeff h))) := by
  have ha := actual_choir (actual_good hh hd)
  have hs : Choir nine spark := fun _ hi => Dock.flash hi
  have hw : Choir 1 (want h F) := fun _ hi => (PayKit.sharp hh.clean hh.frame hi).1
  have h₁ := ha.sub hs (by price only)
  have h₂ := h₁.sub hw (by price only)
  -- Renew at improved price.
  have hR : Choir (-uBudget-0.04) (diff h d F) :=
    fun i hi => (h₂ i hi).renew_slot (Schedule.list.proper hi).shape (diff_support hi)
      (fun _ hx _ => diff_bd hh hd hi hx)
  apply hR.slot
  evt [ha.chorus_sub hs h₁, h₁.chorus_sub hw h₂, PayKit.assemble] with e₁ e₂ he
  have e : inject h F (scaleCoeff h) = chorus (want h F) := he (h, F, scaleCoeff h)
  rw [e, ← sub_sub, flare, e₁]
  exact e₂

end Express

namespace Assembly
open Express

variable [Services] [Port] [SwellBounds] [Stitch]
variable [IsChorale] [Dock] [PayKit]
variable (tune : TunedFIR) (slot : Fill.SlotLink)
include tune slot

/-! ## Delivery accuracy

Minus-shortfall agrees with total mail through all derivatives in powers,
by upgrading the equation (`Stitch.residual`).
By `diff_mail`, the mail − (flare + injection)
is itself a slot field at desired accuracy.
Finally, flare supplies `law.F gStar` to high precision by `SlotLink`.
-/

theorem delivers
    {h : ℋ TenF} {d : ℋ LowDrive} {F est : ℋ (ℤ → FVec)}
    (hh : Delivery h F est) (hd : Carries act h est d) :
    DeliveryAccuracy
      (-shortfall album (lowLF h, d) (current (lowLF h, d)) - deliveryTarget h F) := by
  have : Ladder := inferInstance
  have hv := actual_good hh hd
  have hn := Stitch.residual album_ok.1 hv (shipment hv) (cap hv)
  have sub : (workV 20).Sub (workV 60) :=
    View.of_sub (ev_mono_work (Ev.all (by norm_num)))
  have err := slot.error
  refine ⟨_, diff_mail hh hd, ?_⟩
  refine ((err.neg.weaken sub (by omega) (by price only)).sub (hn _ _)).congr ?_
  evt [tune.now] with ht
  have e : law.F gStar = (station.law .inner).F gStar :=
    congrArg (fun f : Frozen => f.F gStar) ht.frozen
  rw [deliveryTarget, e, shortfall]
  change -((station.law .inner).F gStar - flare) - _ = _
  abel

/-! ## Conclusion -/

theorem moves [SensorSpace] : PMoves sender where
  album := album_ok.1
  tint := album_ok.2
  bound := act_bd
  valid := act_valid
  regular := regular.comp lower
  bus {h d} hh hd := bus (lower.good (x := (h, d)) ⟨hh, hd⟩)
  delivers := delivers tune slot

end Assembly
end Del
end

-- end internal

open scoped Tactic.Generic

/-- P delivery module for the feedback. -/
public theorem deliverP : Usually (∃ P : ℋ PModule, PMoves P) := /-impl-/ by
  open ER Fifth Packet Del Del.Express Line in
  generic[24] e =>
    have : Del.Port := demand% Del.port
    have : Kit :=
      { print := demand% printKit
        planner := demand% samplePlan
        source := ⟨demand% rates_good⟩
        schedule := ⟨demand% roster, demand% rates_κ, Del.Port.time⟩
        post := demand% postKit
        screen := inferInstance
        reprise := demand% repriseKit
        film := demand% flightFilm
        axis := inferInstance }
    have : Services :=
      ⟨inferInstance, demand% lfKit, demand% cleanKit, demand% resetKit, demand% senseQ⟩
    have : IsChorale := demand% isChorale
    have : SwellBounds := swellBounds
    have : Dock := demand% dock
    have : PayKit := demand% payKit
    have : Stitch := demand% Del.stitch
    have : SensorSpace := demand% sensorSpace
    exact ⟨Assembly.sender, Assembly.moves (demand% tunedFIR) (demand% Fill.slotLink)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
