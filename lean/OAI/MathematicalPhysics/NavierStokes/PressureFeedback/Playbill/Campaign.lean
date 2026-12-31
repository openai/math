module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Pieces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Purpose
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account.Clearing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback NonlinearStack
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open CoupledStages Motor
open HarmonicTransfer (FarApart)
open JoinedLayer (Page)
open Return (Baseline)
open Material (Farm)
open BufferedCylinder (Day Hall Signal Appointment)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## The settlement equation
-/

public section

variable [Scale] [p : Params]

/-- Choices of pose and dial. -/
abbrev OptionPair := Candidate CoupledStages.Dial

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate]
  [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [CoupledStages.Calendar] [StageGeometry]

/-- The tray-t account for this solve. -/
def account (s : Stage) (u : OptionPair) (t : Tray) : Account (camera s) CoupledStages.Dial :=
  ⟨wallet s, u, t.radius⟩

variable [Return.Baseline] [LaunchLabels.Address] [Repinning.Base] [Slot.Stress]
variable (s : Stage) (v : Program)

/-- Launch script for early legs and restoration. -/
def lines (u : OptionPair) := script u.1 (v.choir u.2)

/-- Batch to be played through the stack. -/
abbrev batch := v.bindery (camera s)

/-- Offering for assembly. -/
def shot (u : OptionPair) := footage s u.1 (Playbill.batch s v u) (v.choir u.2)

/-- Station stress through a cut; `debit` from this batch. -/
abbrev posted := v.posted (flag s) (camera s)

/-- Invoice through that cut. -/
def due (k : Cut) (u : OptionPair) : StressInverse.Receipt :=
  invoice (camera s) u.1.v 0 (posted s v k u) Slot.tau
    (Repinning.Base.repin u.1.b.clip, supplement k (Playbill.lines v u))

/-- Eligible center and Volley-purpose hypothesis. -/
structure Center (u : OptionPair) : Prop where
  purpose : Purpose s v
  money : (camera s).Money u.1 rg
  fine : v.Fine s u.2

/-- Stage result, allowing a bias fee. -/
structure Settled (fee : StressInverse.Receipt)
    (u : OptionPair) : Prop extends Playbill.Center s v u where
  settled : (camera s).ρ u.1 = due s v s.cut u + fee

/-- Entry check: carry all old charges and add the new tray leader,
also charging for the upcoming bias (in Proto). -/
def Entry (fee : StressInverse.Receipt) (u : OptionPair) : Prop :=
  Covered (camera s) (due s v s.prev u + (camera s).stress (v.take s u.2) +
    fee - (camera s).ρ u.1) s.radius

end

/-! ### Helpers -/

lemma rails : Volley.Rails Stage.prev Stage.cut := by decide

lemma buffer {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b / Real.exp 1) : a ≤ b / 2 :=
  h.trans (le_half (div_nonneg hb (Real.exp_pos _).le)
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le)

/-- Rewriting entry check in terms of actual invoice. -/
lemma ledger_step {X : Type} [AddCommGroup X]
    (a b old new sold fee cred s₀ s₁ paid : X) (eqn : new = old + paid) :
    a + (b + new) + s₁ + fee - cred =
      (a + (b + old) + s₀ + sold + fee - cred) + (s₁ - s₀ - sold) + paid := by
  rw [eqn]
  abel

section

variable [Scale] [p : Params]

section

wvariable HasStageBounds Datebook

lemma edge (s) : (flag s).core = mark s := by
  cases s
  · exact Datebook.core
  · exact HasStageBounds.core
  · exact HasStageBounds.core

lemma louder [FarApart] {s m k} (h : (flag s).Loud m k (PolarPhase.pr 363)) :
    banner.Loud m k (PolarPhase.pr 404) where
  nonneg := by tfast
  bound i hi x hx := (h.bound i hi x hx).trans (by tfast)
  voices i hi := by
    have wide : (flag s).core ⊆ banner.core :=
      (edge s).subset.trans
        ((mark_mono (show s ≤ sp by cases s <;> decide)).trans HasStageBounds.core.ge)
    have v := h.voices i hi
    exact ⟨⟨v.reg, v.loops, v.jet⟩,
      fun _ hx ha => v.compact _ hx (fun he => ha (wide he)), v.gated, v.early, v.mean⟩

end

variable [FarApart]

/-- Ticket prices have room at every tray's billing radius. -/
lemma wage (t : Tray) :
    ‖PolarPhase.EP.terms.ell t.prev‖ ^ 2 / D ^ 2 ≤ t.radius / 2 := by
  rw [PolarPhase.EP.norm_ell]
  apply buffer (radius_pos _).le
  cases t
  · rw [show sg.prev = (PolarPhase.embE 0).castSucc from rfl, PolarPhase.EP.w_E]; tfast
  · change _ ≤ rc / Real.exp 1
    rw [show sc.prev = PolarPhase.EP.pNode 0 from rfl, PolarPhase.EP.w_P, rc_eq]; tfast
  · change _ ≤ rp / Real.exp 1
    rw [show sp.prev = PolarPhase.EP.pNode 1 from rfl, PolarPhase.EP.w_P, rp_eq]; tfast

/-!
## Running around a center

The account geometry; dial quality holds at each relevant
tray radius through that tray.
-/

namespace Center

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate]
  [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [CoupledStages.Calendar] [StageGeometry] [Return.Baseline] [OnSet]

variable {s : Stage} {v : Program} {u x : OptionPair} (h : Playbill.Center s v u)
include h

lemma ok (t) : (account s u t).OK :=
  ⟨radius_pos _, h.purpose.good, h.money.valid, OnSet.climate _, OnSet.office _⟩

lemma road (t) : (account s u t).Road float where
  toOK := h.ok t
  mild := mild_of_money h.money
  speed := mul_le_mul_of_nonneg_left (radius_rg t) (Real.exp_pos _).le

variable {i t : Tray}

lemma within (hi : i ≤ t) : (account s u t).Within (account s u i) :=
  (h.ok t).within_resize (radius_anti hi)

lemma buys (hx : (account s u t).Here x) : (camera s).Money x.1 rg :=
  have hx' := (h.within (ghost_le _)).here (h.ok _) hx
  (OnSet.office s).pose.of_sub hx'.money h.money

omit [OnSet] [FarApart] in
lemma quality (ht : t ≤ s) (hx : (account s u t).Here x) : v.Fine t x.2 :=
  h.purpose.ball ht (h.purpose.mono ht le_rfl h.fine) hx.dial

lemma move (hx : (account s u s).Here x) : Playbill.Center s v x :=
  ⟨h.purpose, h.buys hx, h.quality le_rfl hx⟩

/-!
### Early-leg supplement

`deck.fees` is the part that varies; `supplement` adds a fixed offset.
To see its coupons:
* at cut zero use an account of **radius 1**;
* for changes through any tray, work on that tray's account.
-/

section

variable [LaunchLabels.Address] [Repinning.Base] [Slot.Stress] [LegService]

lemma base [Repinning.Purses] :
    (account s u s).Coupon False (fun x => (0, 0, 0, deck.fees 0 (lines v x))) := by
  have ok := h.ok s
  have d := ok.climate.timing.dial
  have issue {x} (hx : ((account s u s).resize 1).Here x) :
      deck.Issue 0 (lines v x) := by
    have pose := ok.office.pose
    exact (LegService.clear (pose.of_sub hx.money (pose.mono h.money (radius_one _)))
      (loud_zero _)).issue
  refine Account.Coupon.within ?_ ok (ok.within_resize (radius_one _))
  refine .cash (ok.resize one_pos) (fun x hx => ?_) (fun X hp => ?_)
  · exact (LegService.ready.cash d (issue hx)).mono (buffer zero_le_one (by tfast))
  · exact LegService.ready.plot (c := lines v ∘ X) {
      issue := fun z hz => issue (hp.here z hz)
      π := fun a => (Disc.const _).add (hp.pose.p a)
      m := fun _ hi => (Nat.not_succ_le_zero _ hi).elim
    }

variable [HasStageBounds] [Datebook]

lemma clear (ht : t ≤ s) (hx : (account s u t).Here x) : Cleared s t.cut (lines v x) :=
  LegService.clear ((OnSet.office s).pose.mono (h.buys hx) (radius_one _))
    (louder ((h.purpose.service ht).loud (h.quality ht hx)))

lemma trial {k} (ht : t ≤ s) (le : k ≤ t.cut) {X} (hp : (account s u t).Plot X) :
    deck.Trial k (lines v ∘ X) where
  issue z hz := (h.clear ht (hp.here z hz)).issue.mono le
  π a := (Disc.const _).add (hp.pose.p a)
  m i hi :=
    (h.purpose.service ht).voices (fun z hz => h.quality ht (hp.here z hz))
      hp.dial i (hi.trans le)

variable [Repinning.Purses]

lemma cash (ht : t ≤ s) (hx : (account s u t).Here x) :
    Repinning.Cash (camera s).dial
      (deck.fees t.cut (lines v x) - deck.fees t.prev (lines v x)) (t.radius / 2) := by
  refine (LegService.ready.upgrade (OnSet.climate s).timing.dial
    (h.clear ht hx).issue (prev_le t)).mono ?_
  change ‖banner.ell _‖ ^ 2 / _ ≤ _
  rw [HasStageBounds.surface.ell]
  exact wage t

lemma coupon :
    (account s u s).Coupon False (fun x => (0, 0, 0, supplement s.cut (lines v x))) := by
  refine (rails.coupon (h.ok s) (fun k x => (0, 0, 0, deck.fees k (lines v x)))
    s h.base ?_).replace (fun _ _ _ _ => by
      simp only [Prod.mk_sub_mk, supplement, add_sub_add_right_eq_sub])
  intro t ht
  refine Account.Coupon.within ?_ (h.ok s) (h.within ht)
  simp only [Prod.mk_sub_mk, sub_self]
  refine .cash (h.ok t) (fun _ hx => h.cash ht hx) (fun X hp => ?_)
  have d := (h.ok t).climate.timing.dial
  exact (Repinning.Purses.cash d).plot_sub (LegService.ready.plot (h.trial ht le_rfl hp))
    (LegService.ready.plot (h.trial ht (prev_le _) hp))

end

/-!
### Station offers

For any tray so far we can feed the solver with the current
root deformation. Thus (via Volley) we get a bid pricing
the update to station stress, charging its share of leading
stress (to be combined across trays for actual transactions).
-/

variable [Shape] [Anchored] [Canteen]

lemma feed (hx : (account s u t).Here x) :
    Volley.Feed (flag s) (pantry s) terms A (lens s x.1) := by
  have fed := (service s).feed (mild_of_money (h.buys hx))
  rw [Anchored.anchor s, OnSet.desk]
  refine ⟨fed.loc, fed.near ?_⟩
  change float * StressInverse.Tier.E.speed ≤ Real.exp (-PolarPhase.EP.terms.a 0)
  rw [Real.exp_neg]
  exact le_trans (by tfast)
    (inv_anti₀ (Real.exp_pos _) (PolarPhase.EP.rungs 0).2.1)

lemma expose (ht : t ≤ s) (hx : (account s u t).Here x) :
    Exposed s x.1 (Playbill.batch s v x) t.cut :=
  ⟨h.buys hx, (h.purpose.service ht).ready (h.quality ht hx) (h.feed hx),
    (h.purpose.service ht).root ..⟩

lemma exposed : Exposed s u.1 (Playbill.batch s v u) s.cut :=
  h.expose le_rfl (h.ok _).here

section

variable [SolverTheory]

lemma bid (ht : t ≤ s) :
    v.Bid (flag s) (account s u t) t t.prev t.cut := by
  refine (h.purpose.service ht).bid (service s) (h.road t) (fun _ => h.quality ht)
    (Shape.setup s) (prev_le t) (fun _ => h.feed) ?_ ?_
  · apply buffer (radius_pos t).le
    rw [Real.exp_sub, Real.exp_log (radius_pos _)]
    change Real.exp 0 * _ ≤ t.radius / Real.exp 1
    rw [Real.exp_zero, one_mul]
    exact div_le_div_of_nonneg_left (radius_pos _).le (Real.exp_pos _) (by tfast)
  · apply buffer (radius_pos t).le
    rw [Real.exp_add, Real.exp_log (radius_pos _)]
    change float * StressInverse.Tier.E.speed ^ 2 * _ ≤ t.radius / Real.exp 1
    rw [mul_left_comm _ t.radius, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by tfast) (radius_pos _).le

lemma blank : posted s v 0 u = 0 :=
  (h.bid le_rfl).zero u (h.ok _).here

/-!
### Settlement

* `boot`: given our entry check, adding in today's actual
  upgrade costs gives full initial coverage.
* `ready`: using incremental coupons and combined tray
  leader gives the requisite market and pricing.

Thus we run the solve through our cut (`run`).
-/

variable [LaunchLabels.Address] [Repinning.Base] [Slot.Stress]
  [LegService] [Repinning.Purses] [HasStageBounds] [Datebook]

lemma boot {fee} (dn : Playbill.Entry s v fee u) :
    Covered (camera s) (due s v s.cut u + fee - (camera s).ρ u.1) s.radius := by
  have off := OnSet.office s
  have here : (account s u s).Here u := (h.ok s).here
  have shock := (h.bid le_rfl).covered here
  have cash := (h.cash le_rfl here).mono (half_le_self (radius_pos s).le)
  have both := Covered.add off (Covered.add off dn shock)
    (.cash off (radius_pos s).le cash)
  refine (congrArg (fun j => Covered (camera s) j s.radius) ?_).mpr both
  rw [due, due, invoice, invoice, read_eq, read_eq]
  apply ledger_step
  simp only [Prod.mk_add_mk, add_zero]
  rw [supplement, supplement, add_right_comm, add_sub_cancel]

variable [Repinning.Profile] [Motorway]

lemma ready (fee) :
    (account s u s).Ready False (v.leader s) (fun x => due s v s.cut x + fee) := by
  have quoted := rails.quote (h.ok s) s (fun t => h.bid) (fun t => h.within)
  have bro := h.purpose.broker h.fine
  rw [OnSet.desk] at bro
  obtain ⟨_, mask, broker⟩ := bro
  refine ((h.road s).ready (OnSet.sale s) mask broker quoted ?_ h.coupon
    Slot.tau).add_const fee
  have pin := (h.road s).pin (a := 0) (by rw [zero_add]; exact cheap_of_money h.money)
  refine pin.congr (fun x _ => ?_)
  rw [zero_add, show (0 : Repinning.Pack).r = 0 from rfl, sub_zero]

lemma run {fee} (dn : Playbill.Entry s v fee u) :
    ∃ x, (account s u s).Here x ∧ Playbill.Settled s v fee x := by
  obtain ⟨x, hx, -, settled⟩ := Account.solve _ (h.ready fee)
    (h.ok s).here (radius_pos _).le le_rfl (h.boot dn)
  exact ⟨x, hx, h.move hx, settled⟩

end

/-!
### Performances and matches

Release zero-fee results for assembly into shows. Also
price their sensitivity: in the long program any rc-purchase
gives comparison at the Ghost cut.
-/

variable [LaunchLabels.Address] [Repinning.Base]
  [Slot.Stress] [LegService] [HasStageBounds] [Datebook]
variable [StationService]
omit h

lemma release (g : Settled s v 0 u) : Released s (shot s v u) := by
  have h := g.toCenter
  have sv := h.purpose.service (le_refl s)
  refine StationService.release h.exposed ?_ (h.clear le_rfl (h.ok s).here)
    (sv.loud h.fine).voices (sv.launch h.fine _) ?_
  · rw [Tight, ← edge]
    exact h.purpose.shore
  · exact g.settled.trans (add_zero _)

lemma compare (h : Center sp v u) (hx : (account sp u sc).Here x) :
    Compared (shot sp v u) (shot sp v x) := by
  -- The probe is on the Ghost-radius ball (matching that cut).
  obtain ⟨X, a, plot, here, ha, e, e'⟩ := (h.ok sg).budget.probe
    (y := u) (radius_pos sc) (radius_pos sg) hx
  have hp : (account sp u sg).Plot X := ⟨plot, here⟩
  rw [← e, ← e']
  constructor
  · exact StationService.insertion (x := fun z => (X z).1) (b := batch sp v ∘ X)
      (fun z hz => h.expose ghost_duo (hp.here z hz)) hp.pose.v
      ((h.purpose.service ghost_duo).roll (service sp) (h.road sg)
        (fun _ => h.quality ghost_duo) hp) ha.le
  · exact fun _ hi => LegService.insertion (h.trial ghost_duo le_rfl hp) hi ha.le

end Center
end

/-!
## Opening the Ghost show

Paper III RE. Book the first campaign; start with
zero pose, billing the E issue (net of the nominal circle
credit in the down payment) and covering the baseline exterior
shortfall. We get the solved E stage and its frame capture
for use in the subsequent programs.
-/

section

wvariable Bud OnSet LaunchLabels.Address Repinning.Base FarApart

/-- Remembering the solved candidate (for carrying over). -/
public class Standin [GhostID] [Voucher] : Prop where
  represented : ∃ u, Settled sg sprig 0 u ∧ Voucher.dial = u.2 ∧
    GhostID.g = (shot sg sprig u).play sg

omit [LaunchLabels.Address] [Repinning.Base] in
lemma start : Center sg sprig 0 :=
  ⟨Bud.purpose, (OnSet.office sg).pose.zero' (radius_pos _).le, Bud.fine⟩

variable [SolverTheory]
variable [Shape] [Anchored] [Canteen] [LegService] [Repinning.Profile]

lemma paid : Entry sg sprig 0 0 := by
  have off := OnSet.office sg
  have vx : vortex (camera sg).Y 0 = 0 := by
    funext p; simp [vortex]
  have eqn : due sg sprig 0 0 =
      (0, Slot.tau, 0) + (0, 0, 0, supplement 0 (lines sprig 0)) := by
    rw [due, start.blank]
    change invoice (camera sg) 0 0 0 Slot.tau
      (Repinning.Base.repin 0, supplement 0 (lines sprig 0)) = _
    rw [invoice, read_eq, vx, off.raw_zero, off.stress_zero, Repinning.Profile.zero]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
  have boot := Bud.boot
  rw [OnSet.desk] at boot
  rw [Entry, show sg.prev = 0 from rfl, eqn, add_zero, Prod.fst_zero,
    off.ρ_zero, sub_zero, add_right_comm]
  exact Covered.add off boot
    (.cash off (radius_pos _).le (LegService.reference (sprig.choir 0)))

end

open Filter

public theorem opening [SolverTheory] :
    WStep (Bud Repinning.Profile OnSet FarApart Shape Anchored Canteen HasStageBounds Datebook
      Repinning.Purses Motorway LegService StationService ConsistentContinuation)
      (GhostID Voucher Opened Budded : Playbill.Standin) := by
  filter_upwards
  intros
  obtain ⟨u, hu, funded⟩ := start.run paid
  let g := shot sg sprig u
  let id : GhostID := ⟨g.play sg⟩
  let voucher : Voucher := ⟨u.2, (resolve sg (batch sg sprig u) roundE).F roundE⟩
  have h : Released sg g := Center.release funded
  have p := StationService.capture funded.toCenter.exposed (ConsistentContinuation.station h)
  have opened : Opened := {
    ghost := ConsistentContinuation.staged h
    priced := ⟨_, Bud.geometry funded.fine (lens sg u.1), p.check⟩
  }
  have budded : Budded := {
    paid := by
      have cost : (CoupledStages.wallet sg).B (u.2 - 0) rg := hu.dial
      rw [sub_zero] at cost
      exact cost
    pref := p.pref
    near := ⟨lens sg u.1, p.near⟩
    reads := p.reads
  }
  exact ⟨id, voucher, opened, budded, ⟨u, funded, rfl, rfl⟩⟩

/-!
## Finishing EP

Paper III RP.c. Resume with a Ghost stage in hand; with
the new program through P, first run with only the I clock
inserted and with the I probe's bias in place, then
run through the final cut with no added bias.

We check preservation of old stress charges and bills.
Thus at each transition the *entire* new discrepancy
is accounted for by that tray's error and the net change
in the bias and the new tray leader.
-/

section Copy

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]
  [ReferenceMotion.Plate] [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [CoupledStages.Calendar] [Return.Baseline]

-- Agreement independent of changing dial and support. Make these
-- definitional equalities explicit to control unification cost.
structure Sync (d e : StressInverse.ProbeBudget) : Prop where
  motor : Motor.motor d world = Motor.motor e world
  root : Motor.root d = Motor.root e
  slide : slide (E := AsymptoticMatrix3) d = slide e
  invoice : invoice d = invoice e
  rho : d.ρ = e.ρ
  stress : d.stress = e.stress

lemma sync (s t) : Playbill.Sync (camera s) (camera t) :=
  have same (d d' : Ports.Dial) (Ω Ω' : Set AsymptoticVector3) :
      Playbill.Sync (console d Ω) (console d' Ω') :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  same ..

variable [StageGeometry]
variable (s t : Stage) (v w : Program) (u : OptionPair) (k : Cut)

/-- Agreement through the old cut, between two programs
operated on the same candidate. -/
structure Copy : Prop where
  script : LayerMatching.Same k (lines v u) (lines w u)
  agrees : NonlinearStack.Agree (score s).stack (score t).stack
    (batch s v u) (batch t w u) k

variable {s t v w u k}

lemma Copy.station (h : Playbill.Copy s t v w u k) :
    (shot s v u).station k = (shot t w u).station k := by
  change stationFilm s u.1 (batch s v u) k = stationFilm t u.1 (batch t w u) k
  unfold stationFilm resolve Score.lay Glue.offset Glue.step
  unfold projector
  rw [solve_congr h.agrees, h.agrees.cell, h.agrees.ell, (sync s t).root]
  rfl

variable [LaunchLabels.Address] [Repinning.Base] [Slot.Stress] [LegService]

lemma Copy.migrate (h : Playbill.Copy s t v w u s.cut)
    {fee} (hu : Settled s v fee u) (hc : t.prev = s.cut) :
    (camera t).ρ u.1 = due t w t.prev u + fee := by
  have sync := Playbill.sync s t
  have eq : posted s v s.cut u = posted t w s.cut u := by
    unfold posted Volley.posted Volley.actual
    rw [sync.slide]
    exact congrArg (fun S => slide (camera t) u.1.v (world.draw S)) (stress_congr h.agrees)
  rw [← sync.rho, hu.settled, hc]
  rw [due, due, eq, sync.invoice,
    supplement, supplement, LegService.ready.same h.script]

lemma Copy.transfer {f}
    (h : Playbill.Copy s t v w u roundE) (c : Compared (shot t w u) f) :
    Compared (shot s v u) f := by
  constructor
  · rw [h.station]; exact c.1
  · intro i hi
    have eq : legs i (shot s v u).c roundE = legs i (shot t w u).c roundE :=
      congrArg LayerMatching.Player.Y ((LegService.ready.service hi).same h.script)
    rw [eq]
    exact c.2 i hi

end Copy

section

wvariable Bloom BufferedCylinder.Appointment BufferedCylinder.Signal ReferenceMotion.Plate
  JoinedLayer.Page BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

lemma extend_copy (u) (s) : Playbill.Copy sg s sprig tree u sg.cut where
  script := ⟨rfl, Bloom.choir u.2⟩
  agrees := by
    unfold batch Volley.bindery
    rw [(sync sg s).motor]
    exact Bloom.agrees ..

lemma final_copy (u) : Playbill.Copy sc sp tree tree u sc.cut where
  script := ⟨rfl, fun _ _ => rfl⟩
  agrees := by
    unfold batch Volley.bindery
    rw [(sync sc sp).motor]
    exact Bloom.agrees_duo ..

abbrev biasFee : StressInverse.Receipt := (camera sc).stress CoupledStages.bias

variable [OnSet] [Address] [Repinning.Base] [Slot.Stress] [LegService]

lemma clock_entry {u} (hu : Settled sg sprig 0 u) :
    Entry sc tree biasFee u := by
  rw [Entry, (extend_copy u sc).migrate hu rfl, add_zero, Bloom.null,
    (OnSet.office _).stress_zero, add_zero, add_sub_cancel_left]
  have boot := Bloom.boot
  rw [OnSet.desk] at boot
  exact boot

variable [FarApart]

lemma final_entry {c} (hc : Settled sc tree biasFee c)
    (cd : (wallet sc).B (c.2 - Voucher.dial) rc) :
    Entry sp tree 0 c := by
  have e : (camera sp).stress (tree.take sp c.2) = biasFee := by
    rw [Bloom.bill cd, (sync sp sc).stress]
  rw [Entry, (final_copy c).migrate hc rfl, e, add_zero, sub_self]
  exact .zero (OnSet.office _) (radius_pos _).le

variable [SolverTheory]
wvariable Shape Anchored Canteen Motorway HasStageBounds
  Datebook Repinning.Purses Repinning.Profile StationService

lemma insertP {u} (hu : Settled sg sprig 0 u) (dial : Voucher.dial = u.2) :
    ∃ f, Settled sp tree 0 f ∧ Compared (shot sg sprig u) (shot sp tree f) := by
  have start : Center sc tree u :=
    ⟨Bloom.proto, OnSet.money ghost_proto hu.money, by rw [← dial]; exact Bloom.carry⟩

  obtain ⟨c, here, hc⟩ := start.run (clock_entry hu)
  have cd : (wallet sc).B (c.2 - Voucher.dial) rc := by rw [dial]; exact here.dial
  have start' : Center sp tree c :=
    ⟨Bloom.duo, OnSet.money proto_duo hc.money, Bloom.carryDuo cd⟩

  obtain ⟨f, there, hf⟩ := start'.run (final_entry hc cd)

  -- Both purchases can be viewed on the Duo tray-sc account.
  have seed : Center sp tree u := by
    refine ⟨Bloom.duo, OnSet.money ghost_duo hu.money, Bloom.carryDuo ?_⟩
    rw [dial, sub_self]
    exact Bloom.proto.good.zero' (radius_pos _).le
  have within : (account sp c sp).Within (account sp u sc) :=
    ⟨rp_rc, ⟨OnSet.money proto_duo here.money,
      Bloom.reprice proto_duo (radius_pos sc).le here.dial⟩, rfl⟩
  have tr := within.here (start'.ok sp) there
  exact ⟨f, hf, (extend_copy u sp).transfer (seed.compare tr)⟩

end

public theorem premiere [SolverTheory] :
    WStep (Standin Bloom Repinning.Profile OnSet FarApart
      Shape Anchored Canteen HasStageBounds Datebook
      Repinning.Purses Motorway LegService StationService ConsistentContinuation)
      (FinalID Blossomed : Premiered) := by
  filter_upwards
  intros
  obtain ⟨u, hu, dial, old⟩ := Standin.represented
  obtain ⟨f, hf, comparison⟩ := insertP hu dial
  let id : FinalID := ⟨(shot sp tree f).play sp⟩
  refine ⟨id, ⟨f.2, hf.fine, rfl⟩, ⟨?_⟩⟩
  rw [old]
  exact ConsistentContinuation.final (Center.release hu) (Center.release hf) comparison

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
