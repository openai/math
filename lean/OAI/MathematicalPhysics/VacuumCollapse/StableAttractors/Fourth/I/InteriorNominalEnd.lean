module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorRack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRoughDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorFeedback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInjAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineBlind
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Nominal feedback: packet hypotheses, anchor and restoration

Continuing from Interior.Feedback, we now put in the actual packet
theory for `Rack`. We prove the remaining forward properties
(specific to the nominal problem):

* Echo compatibility.
* A key transfer of uniqueness: the nominal *anchor* follows
  from the rough reduced estimate.
* The restoration property `NominalRefund`: pricing the cost of
  putting back the feedback on a nominal wave solution
  (including with peeled exception).

The forward properties common to
all jobs are in Interior.ForwardProof. The nominal parametrix uses
both.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Price Tactic.Generic

open Ep Window

/-- Exact echo for the nominal non-packet terms;
use packet shift rules in powers. -/
lemma forward_shift [Epoch] [Ground] (s : Cabin) (r : Rack .nominal) : ForwardShift := by
  intro u h k
  rw [← zone.zero] at h
  have hu := (h.mono (show (1:ℝ) ≤ 2 by norm_num)).restrict wedge20S
  rw [wedS.zero] at hu
  constructor
  · have sub : engineV.bulk.Sub (workV 50) := by
      rw [← zone.zero, ← full.zero]
      exact full50_sub
    refine ((r.fire.shift hu k).neg.restrict sub).congr ?_
    evt [s.scene] with S
    change -(shot _ - _) =
      varF (ER.shift _ _) (fun i => u.M (i+k)) - _ - ER.shift _ (varF _ _ - _)
    rw [S.varF_echo]
    funext x
    simp only [Pi.neg_apply, Pi.sub_apply, ER.shift]
    abel
  · exact r.step.shift hu k
  · refine View.Tiny.zero.congr ?_
    evt []
    funext i
    change 0 = (u.M (i+k) - scaleCoeff (ER.shift _ _) i) -
      (u.M (i+k) - scaleCoeff u.h (i+k))
    rw [scaleCoeff_shift]
    exact (sub_self _).symm

/-! ## Anchor from the rough reduced estimate

Suppose L u vanishes in powers through t for the nominal problem,
with global control at sufficiently large weight. We'll improve
any given value bound for u through t, by a fixed amount; this
will suffice.

* On this prefix it's also a solution to the rough reduced problem
  with RHS shot u. This uses negligibility of nominal
  scale discrepancy through t.
* Shot gains (using input values through t). Thus by interpolation
  and the rough inverse, the displacement gains too. So does
  the scale stream since it tracks the scale reading.
* The frame anchor bounds the frame stream via those two (we're
  solving with no nominal jumps); this eats into the gain, but we
  still have an improvement.
-/

section
variable [Epoch] [Ground] [Ladder]

variable (k : Cabin)
include k

private lemma rough_eq {γ t : ℋ ℝ} (wt : Weight γ) {u : ℋ XState}
    (hu : (zone γ).Cap 2 u)
    (eq : (zoneT γ t).Null (nominal u)) :
    (zoneT γ t).bulk.Null (law.linF gStar u.h - shot u) := by
  -- Both jobs differ in acceleration just by the shot and choice of scale input.
  have r := k.toSensors.reads (hu.restrict wedge20S).h
  have n : ((past t).stream γ).Tiny (u.M - scaleCoeff u.h) := eq.M
  have f := k.feed_null wt (j := .red) (h := 0) View.Null.zero n
  apply (eq.h.sub f).congr
  evt [k.scene, r] with s r
  change varF _ _ - _ - _ = _
  rw [s.tuned.linF, s.varF_split, s.varF_split, ← s.feed_change (j := .red) r]
  abel

private lemma establish (r : Rack .nominal) {R : ℝ}
    (h : ∀ γ : ℋ ℝ, Weight γ → Ev (R ≤ γ) →
      RoughEstimate γ (law.linF gStar)) : Anchor := by
  have := r.voices
  obtain ⟨A, frames⟩ := r.step.anchor
  let g := max 0 (max R A)
  let γ : ℋ ℝ := g
  have wt : Weight γ := ⟨Ev.all (le_max_left ..), g, Ev.all le_rfl⟩
  have ar : Ev (A ≤ γ) := Ev.all (le_max_of_le_right (le_max_right ..))
  have rr : Ev (R ≤ γ) := Ev.all (le_max_of_le_right (le_max_left ..))
  refine ⟨γ, wt, fun t u hu eq => ?_⟩
  rw [Job.nominal_top] at hu
  have hc := hu.through t
  have w := hu.restrict wedge20S
  have sub := wedge20S (γ := γ) |>.through t
  have e := rough_eq k wt hu eq
  have reg : (zoneT γ t).bulk.Reg 2 := past_reg wt t
  refine SView.Null.of_improves hc reg fun c hc' => ?_
  -- shot
  have q := (r.fire.anchor wt w (hc'.restrict sub)).restrict (through_sub full50_sub)
  obtain ⟨_, b⟩ := w
  have sa := slot_band (r.fire.slot wt b)
  have qb := (reg.renew_bd ((sa.widen (by price)).cap.restrict (SView.prefix_sub _ t).bulk)
    q).trade 100
  have s := h γ wt rr t (x := 2) ⟨by price, by price⟩ hc.h (qb.of_null e.symm)
  have j : (zoneT γ t).bulk.Bd (c - 0.2*Ep.s*Ep.p) u.h :=
    s.bd.mono (by norm_num; price)
  have i := j.restrict sub.bulk
  -- scale and frame anchor
  have m := k.dial_band (j := .red) (w := .past t) wt i
  have uM : (zoneT γ t).scale.Bd (c - 0.2*Ep.s*Ep.p) u.M :=
    ((eq.M _).add (m.mono (by price only))).congr (Ev.all (sub_add_cancel ..))
  have f := frames wt ar ⟨_, b⟩ eq.F i uM
  exact ⟨j.mono (by price), f.mono (by price), uM.mono (by price)⟩

end

/-! ## Nominal refund

For a wave displacement (no streams), we put back feedback. This costs
a gentle source:

* there is no scale input, so the share acceleration is slow;
* the packet acceleration is by construction of slot type.

This works with a peeled exception to the displacement price:
the peeled term is invisible to these operators in powers. See
Engine.Blind for this invisibility at the level of sensor readings.
-/

section
variable [Epoch] {γ : ℋ ℝ} {c : ℝ}
local notation "J" => Job.nominal
open ER

/-- The restoration term, with the local-wave discrepancy already dropped. -/
def extra [Cur] (f : TenF) :=
  -((J).share (State.field f) + (J).packet (State.field f))

lemma transfer [Packet.IsChorale] {f g : ℋ XState}
    (h : Gentle γ c g) (n : (zone γ).Null (f-g)) :
    Gentle γ c f := by
  have m : Gentle γ c (f-g) := ⟨.slow n.h.band, n.F _, n.M _⟩
  exact (m.add h).congr (Ev.all (sub_add_cancel ..))

variable [Ground] (k : Cabin) {u : ℋ TenF}
include k

omit [Ground] in
lemma restore_ok [Packet.IsChorale] (h : (full 20 γ).Cap 2 u)
    (g : Gentle γ c (extra u)) : Gentle γ c (restore u) := by
  apply transfer g
  have hu : (zone γ).Cap 2 (State.field u) := .field h
  refine (k.zone_split (j := J) (u := State.field u) hu).neg.congr ?_
  evt []
  change _ = (J).core (State.field u) - (J).L (State.field u) - extra u
  rw [extra, sub_neg_eq_add, neg_sub, add_assoc, sub_add_eq_add_sub]

/-- Restoration for the short part (i.e., after subtracting any peel exception). -/
lemma short [Ladder] (r : Rack J) (wt : Weight γ) (h : (full 20 γ).Band root 2 c u) :
    Gentle γ (c+100*broad) (extra u) := by
  have := r.voices
  have w : (wedS 20 γ).Band root 2 c (State.field u) := .field (h.restrict wedge20)
  have b := k.share_band (j := J) (w := .all) wt w
  have p := (r.band wt (w.widen Job.nominal_top.ge)).1
  have a : (zone γ).Band root (2*Ep.p) (c+100*broad) (extra u) :=
    ((b.grow (by price)).add p).neg
  refine ⟨?_, a.F, a.M⟩
  have feed := k.feed_zero (j := J) wt (Window.refl (w := .all))
    (w.h.low.lower (order_range J).1)
  refine ⟨shot (State.field u),
    Packet.CPField.grow (r.fire.slot wt (w.lower (Nat.zero_le _))) (by price), ?_⟩
  apply (feed.neg.grow (by price)).congr
  evt []
  change -((J).feed u 0) = -((J).feed u 0 + -_) - _
  abel

omit [Ground] in
lemma long_share (p : BlindReadings u) : (zone 0).Null ((J).share (State.field u)) := by
  constructor
  · have data : (full 20 0).Null (varFreeze u 0).data := by
      rw [full.zero]
      exact p.data.restrict (fun _ _ => ⟨trivial, .refl⟩)
    have sub := k.df.cap.restrict (Z55 (w := .all) (γ := 0))
    exact (View.Null.zero.input data).bilin sub (ContinuousLinearMap.apply ℝ _) (by
      intro x hx
      exact ⟨hx, hx, Gauge.Dom.refl.congr (Ev.all (mul_one _).symm)⟩)
  · exact View.Tiny.zero
  · change (streamV 0).Tiny (0 - scaleCoeff u)
    rw [streamV.zero]
    exact View.Tiny.zero.sub p.scale

omit k in
lemma long_packet (r : Rack J) (h : (wedS 20 0).Cap (J).top (State.field u))
    (p : BlindReadings u) :
    (zone 0).Null ((J).packet (State.field u)) := by
  have hs : ((full 20 0).restrict nearSlot).Null u := by
    rw [full.zero]
    exact p.slot
  exact r.null Weight.zero h
    (.field (hs.restrict fun x hx => ⟨⟨(wedge20 x hx.1).1, hx.2⟩, .refl⟩))

/-- The long part (exception), if blind to the readings, can be subtracted
from the displacement before computing restoration. -/
lemma peel_rel (r : Rack J) {v : ℋ TenF} (s : (full 20 0).Cap 2 (u-v))
    (l : (full 20 0).Cap 2 v) (p : BlindReadings v) :
    (zone 0).Null (extra u - extra (u-v)) := by
  have wc : (wedS 20 0).Cap (J).top (State.field (u-v)) :=
    .field ((s.restrict wedge20).mono Job.nominal_top.ge)
  have vc : (wedS 20 0).Cap (J).top (State.field v) :=
    .field ((l.restrict wedge20).mono Job.nominal_top.ge)
  have b := k.share_add (j := J) wc.h vc.h
  have a := r.add Weight.zero wc vc
  refine ((a.add (long_packet r vc p)).add (long_share k p)).neg.congr ?_
  evt [b] with b
  unfold extra
  rw [← State.field_add, sub_add_cancel] at b ⊢
  rw [b]
  abel

end

/-! ## Assembly -/

public structure NominalEnd [Epoch] : Prop where
  rack : Rack .nominal
  shift : ForwardShift
  anchor :
    (∃ A : ℝ, ∀ γ : ℋ ℝ, Weight γ → Ev (A ≤ γ) →
      RoughEstimate γ (law.linF gStar)) →
    Anchor
  refund (γ : ℋ ℝ) : Weight γ → NominalRefund γ

public theorem nominal_end : Usually NominalEnd := by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    have voices := demand% Packet.isChorale
    have r : Rack .nominal := ⟨voices, demand% injectSpec, demand% frameSpec⟩
    have k := demand% cabin
    refine ⟨r, forward_shift k r, ?_, ?_⟩
    · rintro ⟨_, h⟩
      exact establish k r h
    intro γ wt
    constructor
    · exact fun h => restore_ok k h.cap (short k r wt h)
    · intro he
      change @γ = _ at he
      subst γ
      rintro c u h ⟨v, p, b⟩
      have l := h.sub b.cap
      simp only [Pi.sub_apply, sub_sub_cancel] at l
      have f : (workV 20).Cap 2 v := by rw [← full.zero]; exact l
      exact restore_ok k h (transfer (short k r wt b)
        (peel_rel k r b.cap l ((demand% peel_blind) f p)))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
