module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AgendaSteps
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account.Clearing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.Scalar
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.CanteenProof


open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence PortEnvironment VorticityClearance Motor Repinning StressInverse
open scoped Matrix Matrix.Norms.Elementwise

/-!
## Pose savings

Price the broad payment using P angles before bidding for the narrower
solve. Our advance will cover the early-path wave charge (at the
amended slow launch) to within the price required for the solve.
-/

section

variable [Scale] [p : Params]

omit [Scale] in
lemma change_small [HarmonicTransfer.FarApart] :
    change ≤ (HarmonicTransfer.Return.fee 302)⁻¹ := by tfast

section

wvariable HarmonicTransfer.FarApart Rehearsed

lemma Token.loud {d x F η} (t : Token d x F η) :
    (flag false).Loud (launch (play x F η)) 17 (exp (p.B 807)) := by
  have h := t.recital.loud
  exact ⟨(Real.exp_pos _).le, h.voices, fun i hi z hz =>
    (h.bound i hi z hz).trans (by tfast)⟩

end

wvariable Cleared Repinning.Base

lemma pinned_iff (x : Pose) : (sumPack x).Pinned ↔ x.b.r = ping x := by
  rw [ping, eq_sub_iff_add_eq, add_comm]
  rfl

end

public theorem saveAhead :
    WStep (HarmonicTransfer.FarApart GridOK
      HarmonicTransfer.BufferedCylinder.Dates Calendar Settled Atlas.Publish Tuned
      Bonded StressInverse.Law Credit Carrier Headlines Rehearsed)
      (Deposit : Backing) := by
  filter_upwards
  intros
  have office := (Atlas.Publish.world true).office
  have old : RP.D.OK := Launch.Strip.dial_ok
  have step : table.dial.Sub RP.D := by
    rw [table, station_eq]
    exact Launch.stepK
  -- The ticker is known. Take its advance b and carry, *also* adjusting the
  -- early bill for our own slow launch amendment. u marks the adjusted pass.
  obtain ⟨S, hS, eq⟩ := Headlines.bias
  obtain ⟨b, hb, h⟩ := Credit.advance ((Token.zero false).loud.mono (by decide))
  obtain ⟨x, hx⟩ := Carrier.carry (Real.exp_pos _) (by tfast) hS hb
  obtain ⟨u, hu, huπ, e, he, bill⟩ := hx.replay
  have ping_eq := (pinned_iff x).mp hx.pinned
  rw [ping_eq, office.stress_congr eq] at bill
  have fee : Fee RP.D x.b change change change := hx.fee
  let d : Deposit := ⟨x⟩
  refine ⟨d, {
    valid := hx.valid
    alpha := hx.alpha
    launch := (huπ ▸ hu.seal : Seal (Cleared.launch 0 + x.p))
    tiny := hx.launch
    velocity := hx.price
    lights := hx.starry
    fee := fee.restrict old step
    cheap := (Cheap.add Bonded.cheap
      (fee.mono change_small change_small change_small) old).restrict old step
    bill := ⟨b + (u.prev - posted) + e, bill, ?_⟩
  }⟩
  -- After adding the full stack we have credit to within radius/2.
  intro f hf first π
  rw [show tips f - posted - (b + (u.prev - posted) + e) =
      tips f - u.prev - b - e by abel]
  have cash := h f hf first
    (by rw [π, tag, add_sub_cancel_left]; exact hx.launch)
    u hu (huπ.trans π.symm)
  apply Charge.restrict _ old step
  exact (Cash.sub cash he old).mono (max_le
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num))
    (le_half (by tfast) (by tfast)))

/-!
## K candidates and plots

Fees and operations on the solve ball, and between the two solve balls.
-/

section

variable [Scale] [p : Params]

lemma pass_valid [InsertionBounds] {d e x} (h : (desk d).Valid x) : (desk e).Valid x :=
  ⟨h.current, h.start, h.pin⟩

wvariable Settled

lemma stars_light : (desk false).stars ⊆ (desk true).stars := by
  rintro _ rfl
  rw [station_eq true]
  exact Or.inl Settled.spot

lemma stars_le (d) : (desk d).stars ⊆ table.stars := by
  cases d
  · exact stars_light
  · exact subset_rfl

lemma nonE (d) : (desk d).tier ≠ .E := by rw [desk_tier]; decide

wvariable HarmonicTransfer.Return.Baseline

lemma lighten_money {d x r} (h : (desk d).Money x r) : (desk false).Money x r := by
  cases d
  · exact h
  · exact {
      valid := pass_valid h.valid
      speed := ⟨h.speed.loan, fun s hs => h.speed.lit s (stars_light hs)⟩
      height := ⟨h.height.loan, h.height.support, h.height.curl, h.height.zero⟩
      alpha := ⟨h.alpha.size, h.alpha.zero⟩
      fee := h.fee
    }

wvariable Room Stage Gates Deposit

lemma lighter {d c} (h : (fund d).Here c) : ball.Here c :=
  ⟨lighten_money h.money, h.dial⟩

lemma same_launch {d c} (h : (fund d).Here c) : c.1.p = Deposit.base.p :=
  sub_eq_zero.mp (h.money.height.zero (nonE d))

wvariable HarmonicTransfer.FarApart Backing Opened Tuned

lemma fund_road (d) (office : (desk d).Office) : (fund d).Road change where
  radius := Real.exp_pos _
  dial := (Tuned.heading true).ok.purse_good 1 (Real.exp_pos _).le
  center := pass_valid Backing.valid
  climate := Opened.climate d
  office := office
  mild := {
    pos := by tfast
    small := by rw [desk_tier]; tfast
    loan := Backing.velocity
    lit := fun s hs => Backing.lights s (stars_le d hs)
  }
  speed := by rw [desk_tier]; tfast

omit [Tuned] in
lemma candidate_fee {c} (h : ball.Here c) :
    Fee table.dial c.1.b change change change ∧ Cheap table.dial (sumPack c.1) := by
  have fee : Fee table.dial (c.1.b - Deposit.base.b) change change change := by
    apply h.money.fee.mono <;> rw [desk_tier] <;> tfast
  have ok := (Opened.climate true).timing.dial
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel, max_self] using Fee.add fee Backing.fee ok
  · rw [show sumPack c.1 = sumPack Deposit.base + (c.1.b - Deposit.base.b) by
      unfold sumPack; abel]
    exact Cheap.add Backing.cheap (fee.mono change_small change_small change_small) ok

end

public theorem quoteBall :
    WStep (HarmonicTransfer.FarApart Settled Atlas.Publish Opened Tuned
      Backing StressInverse.Law Credit Rehearsed Canteen)
      (: Fair) := by
  filter_upwards
  intros
  have service d := (Tuned.both d).service (Opened.climate d)
  have road d := fund_road d (Atlas.Publish.world d).office
  have token {d c η} (h : (fund d).Here c) (allow : Allows d η) : Token d c.2 (fuel c) η := by
    have fed := (service d).feed ((road d).calm h)
    have dial : purse.B c.2 radius := by rw [← sub_zero c.2]; exact h.dial
    refine ⟨⟨dial.1, _, ?_, dial.2⟩, fed.loc, ?_, allow.size, allow.dark⟩
    · tfast
    · rw [root_anchor d]
      exact fed.near (by rw [desk_tier]; tfast)
  -- With the slow profile fixed throughout this ball, each recital of the
  -- stack gives a valid request for the warm pieces.
  have opens {d c η} (h : (fund d).Here c) (a : Allows d η) : Opens (song c η) := by
    refine ⟨Credit.slowly ?_, (token h a).loud⟩
    change Seal (Cleared.launch 0 + c.1.p)
    rw [same_launch h]
    exact Backing.launch
  have family {d C η} (h : (fund d).Plot C)
      (a : ∀ z : 𝓡, ‖z‖ < 1 → Allows d (η z)) (e : Disc η) :
      Concertian (fun z => (C z).2) (fuel ∘ C) η ∧ Order (fun z => song (C z) (η z)) := by
    have concert := Rehearsed.concert
      (fun z hz => token (h.here z hz) (a z hz)) h.dial
      ((service d).pulse (fun z hz => (road d).calm (h.here z hz)) h.pose.v) e
    refine ⟨concert, fun z hz => opens (h.here z hz) (a z hz), ?_, concert.launch⟩
    intro z hz
    change Cleared.launch 0 + (C z).1.p = Cleared.launch 0 + (C 0).1.p
    rw [same_launch (h.here z hz), same_launch (h.here 0 (by simp))]
  exact {
    road := road
    same := same_launch
    cheap := fun h => (candidate_fee h).2
    fee := fun h => (candidate_fee h).1
    alpha := fun h => (sub_eq_zero.mp (h.money.alpha.zero (nonE _))).trans Backing.alpha
    token := token
    opens := opens
    family := family
    rainbow := by
      intro c h
      have plot : ball.Plot (fun _ => c) :=
        ⟨(road false).toOK.budget.plot_const _, fun _ _ => h⟩
      exact ⟨(family plot (fun _ => allows_disc) (Disc.id.mul (Disc.const slack))).2,
        (token h (allows false)).bloom.launch⟩
  }

/-!
## Forecast prices for the K solve

* Buy leading stress transactions.
* Offer actual stresses. The difference is a coupon.
* The warm-deployment charge is already a coupon: all later slots cost
  less than our resolution. Use `Backing` for its absolute value (up
  to a constant), and analyticity gives coupon gains.
* Assemble coupons. Start the first solve from the pose itself.
-/

section

variable [Scale] [p : Params]

lemma affordable [HarmonicTransfer.Return.Baseline] {d : ProbeBudget} (o : d.Office)
    {a : ℝ} (ha : 0 ≤ a) {r : Ports.Line} {v w : Bill} {S T : Stress}
    (cash : Cash d.dial (v - w) a) (charge : Covered d (d.stress S - d.stress T) a) :
    Covered d ((d.read 0 0 (r, v) + d.stress S) - (d.read 0 0 (r, w) + d.stress T)) a := by
  rw [read_eq, read_eq, add_sub_add_comm, add_sub_add_left_eq_sub]
  simp only [Prod.mk_sub_mk, sub_self]
  exact Covered.add o (Covered.cash o ha cash) charge

lemma invoice_pack {d : ProbeBudget} (v S) (k j : Pack) (z : 𝓡) :
    invoice d v 0 S 0 k + z • (0, 0, j) = invoice d v 0 S 0 (k + z • j) := by
  rw [invoice, invoice, read_eq, read_eq, add_right_comm, add_assoc (d.raw _),
    add_assoc (d.raw 0)]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

/-! ### Trays -/

section

wvariable HarmonicTransfer.FarApart Settled Tuned Fair Rehearsed Canteen

/-- Tray. Actual stress against the leader. -/
lemma priced (d) :
    (fund d).Offer (fun c => pan c (seedAmt d)) (fun c => payout c.2) radius := by
  have road := Fair.road d
  have svc := (Tuned.both d).service road.climate
  have a := allows d
  refine svc.offer (A := fun c => slab c (seedAmt d)) (L := fun c => pay c.2)
    (price := budget) (discount := discount) road ?_ ?_ ?_ ?_ ?_ le_rfl
  · exact fun _ h => (Fair.token h a).recital.toItem
  · exact fun _ h => (Fair.family h (fun _ _ => a) (Disc.const _)).1.net
  · exact fun _ h => (Fair.family h (fun _ _ => a) (Disc.const _)).1.pay
  · unfold Motor.tariff
    rw [desk_tier]
    apply le_half <;> tfast
  · rw [desk_tier]
    apply le_half <;> tfast

end

section

wvariable Sales Receives

/-- Pay by dial change, using also the pose increment and accepting
small error. Answers Q sales: dial response of leading stress linear
in this direction (`fact.transact`). -/
lemma broker [Isle.Theory] (d) :
    ∃ M, (desk d).Masked M ∧ Broker (desk d) M purse 0 radius payout := by
  obtain ⟨M, hM, buy⟩ := Sales.buy d
  refine ⟨M, hM, ?_⟩
  intro S w slow fast
  obtain ⟨η, ok, paid⟩ := buy S w slow fast
  obtain ⟨hη, b⟩ := ok 1 (by simp)
  have fact := (Receives.ready true).slot
    (i := 1) (by rw [Receives.start]; decide) (by decide)
  refine ⟨η 1, _, ⟨hη, fun z hz => by rw [mul_one]; exact b z hz⟩, paid, ?_⟩
  intro a ha s _
  rw [sub_zero] at ha
  rw [Isle.returnLot, Finset.sum_singleton]
  rw [payout, pay, fact.transact ha.1 hη s, smul_add, smul_comm _ s, ← add_assoc,
    map_add, map_smul]
  rfl

end

/-! ### Cash refunds and assembly -/

section

wvariable Fair Backing Rehearsed

/-- Make the advance available directly at every candidate. -/
lemma cash_book :
    ∃ w, table.ρ Deposit.base = table.read 0 0 (ping Deposit.base, w) + table.stress (payout 0) ∧
      ∀ {c η}, ball.Here c → Allows false η →
        Cash table.dial (boxOffice c η - w) (radius / 2) := by
  obtain ⟨w, hw, cash⟩ := Backing.bill
  refine ⟨w, hw, ?_⟩
  intro c η hc a
  refine cash (song c η) (Fair.opens hc a) (Fair.token hc a).recital.first ?_
  change tag c.1 = tag Deposit.base
  rw [tag, Fair.same hc]
  rfl

wvariable Staffed HarmonicTransfer.FarApart Settled

lemma cash_coupon (d) {analytic} :
    (fund d).Coupon analytic (fun c => (0, 0, 0, boxOffice c (seedAmt d))) := by
  obtain ⟨w, _, cash⟩ := cash_book
  have ok := (Fair.road d).toOK
  have a := allows d
  have diff : (fund d).Coupon analytic (fun c => (0, 0, 0, boxOffice c (seedAmt d) - w)) :=
    .cash ok (fun _ h => cash (lighter h) a.lighten)
      (fun _ h => ((Staffed.plot (Fair.family h (fun _ _ => a) (Disc.const _)).2).sub
        (.const _)).sub (.const _))
  exact (diff.add ok (.const ok (0, 0, 0, w))).congr fun _ _ => by simp

end

wvariable HarmonicTransfer.FarApart Settled Tuned Fair Rehearsed Canteen Backing Motorway

section

wvariable Receives Sales Staffed

/-- Clearance conditions:
* nominal with repinning (coupon `road.pin`);
* analytic with fixed pin (coupon `.const`). -/
lemma deals [Isle.Theory] [Profile] (sale : ∀ d, (desk d).Sale) :
    (∀ d, (fund d).Ready False payout (seek d)) ∧
    (∀ r, ball.Ready True payout (ask tau r)) := by
  constructor
  · intro d
    have road := Fair.road d
    obtain ⟨_, mask, b⟩ := broker d
    exact road.ready (sale d) mask b (priced d).toQuote (road.pin Backing.cheap)
      (cash_coupon d) 0
  · intro r
    have road := Fair.road false
    obtain ⟨_, mask, b⟩ := broker false
    exact road.ready (sale false) mask b (priced false).toQuote
      (r := fun _ => r) (.const road.toOK _) (cash_coupon false) 0

end

lemma start_sell : let c := (fund true).center
    Covered table (seek true c - table.ρ c.1) radius := by
  intro c
  have road := Fair.road true
  have ok := road.office
  have here := road.toOK.here
  have pos : 0 < radius := road.radius
  obtain ⟨w, bill, cash⟩ := cash_book
  -- Cash and the priced tray cover all but one term: the nonlinear bill
  -- of the root velocity change itself. Quadratic, so tiny too.
  have paid := cash (lighter here) (allows true).lighten
  rw [seek, ask, invoice, show c.1 = Deposit.base by rfl, bill, add_assoc, add_sub_assoc]
  have vort := Covered.raw ok ((road.ride here).vortex_raw road.center.current.inside)
  exact Covered.add ok (vort.mono ok (by rw [desk_tier]; tfast))
    (affordable ok pos.le (paid.mono (half_le_self pos.le))
      ((priced true).covered _ here))

end

/-!
## Second-order pricing

At fixed candidate, the large-disc seed variation is even:
* for the box-office cash receipt;
* also for stress (at root, stress due to the full stack is angle-independent).

Make the purchase on the large disc. In particular we get an
even defect redeeming the stress **after** sliding. Thus disc
analyticity extracts a second power for purchase differences from
zero to nominal seed. This gives coverage at the `dues` price.
-/

section

variable [Scale] [p : Params]

omit p in
lemma even_drop {X : Type} [AddCommGroup X] [Module 𝓡 X] {w : AnalyticGauge X}
    (h : w.Good) {f : 𝓡 → X} {r : ℝ} (hr : 0 ≤ r)
    (plot : w.Plot f) (bound : ∀ z, ‖z‖ < 1 → w.B (f z) r)
    {z} (hz : ‖z‖ < 1) (e : f (-z) = f z) :
    w.B (f z - f 0) (‖z‖ ^ 2 * r) := by
  obtain ⟨v, -, rem⟩ := h.linear_approx hr plot fun x hx => h.sub (bound x hx) (bound 0 (by simp))
  have neg := rem (-z) (by rwa [norm_neg])
  rw [norm_neg, e, neg_smul] at neg
  have a := h.add (rem z hz) neg
  rw [sub_add_sub_comm, add_neg_cancel, sub_zero, ← two_smul 𝓡] at a
  have a := h.smul a ((2 : 𝓡)⁻¹)
  rwa [inv_smul_smul₀ (by norm_num : (2 : 𝓡) ≠ 0),
    show ‖(2 : 𝓡)⁻¹‖ = 1 by tfast, one_mul] at a

wvariable HarmonicTransfer.FarApart

wvariable Fair Rehearsed

section Cash

wvariable Backing Purses Staffed

lemma seed_cash {c} (hc : ball.Here c) :
    Cash table.dial (boxOffice c tau - boxOffice c 0) dues := by
  obtain ⟨w, _, cash⟩ := cash_book
  have purse : (cashPurse table.dial).Good := Purses.cash (Fair.road true).climate.timing.dial
  have plot : (cashPurse table.dial).Plot (fun z => boxOffice c (z * slack) - w) :=
    ((Staffed.plot (Fair.rainbow hc).toOrder).sub (.const _)).sub (.const _)
  have pos : 0 ≤ radius / 2 := (half_pos (Fair.road false).radius).le
  have drop := even_drop purse pos plot (fun _ hz => cash hc (allows_disc hz)) seed_disc
    (by unfold boxOffice; rw [Staffed.even (Fair.rainbow hc) _ seed_disc])
  rw [seed_slack, zero_mul, sub_sub_sub_cancel_right] at drop
  refine purse.mono drop ?_
  exact (mul_le_mul_of_nonneg_left (half_le_self (Real.exp_pos _).le)
    (sq_nonneg _)).trans (by tfast)

end Cash

wvariable Settled Tuned Motorway
variable [MovingDomain.EpochAPI] [PantryAPI]

lemma seed_stress {c} (hc : ball.Here c) :
    Covered (desk false) (table.stress (pan c tau) - table.stress (pan c 0)) dues := by
  let S z := slab c (z * slack)
  have bloom := (Fair.token hc (allows false)).bloom
  have recite z (hz : ‖z‖ < 1) := (bloom.token z hz).recital
  -- The symbol after summing/returning all stresses is itself even:
  -- it's slow in particular in the seed angle, hence even by prism.
  have even (i j) : Disc (fun z => S z i j) ∧
      ∀ z, ‖z‖ < 1 → S (-z) i j = S z i j :=
    (Asymptotic.Prism.ok_even 18 (Tuned.ok false).world
      fun z hz => ((recite z hz).loc i j).1.1 _ (Fin.zero_le _)).mp (bloom.net i j)
  have r := Fair.road false
  have o := r.office
  have billed z (hz : ‖z‖ < 1) : (stock false).S.B (S z) budget :=
    ((recite z hz).error.mono (by tfast)).of_sub (recite z hz).cost
  obtain ⟨e, redeem, plot, cost⟩ :=
    (Tuned.both false).disc r.climate o (r.calm hc)
      (S := S) (fun z hz => ⟨fun i j => ((recite z hz).loc i j).2, billed z hz⟩)
      (fun i j => (even i j).1)
  have drop := even_drop o.defect (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    plot cost seed_disc (congrArg e (by ext i j : 1; exact (even i j).2 _ seed_disc))
  simp only [Function.comp_apply] at drop
  refine ⟨_, o.defect.mono drop ?_, ?_⟩
  · rw [desk_tier]; tfast
  · rw [o.σ_sub (o.spec (cost _ seed_disc)) (o.spec (cost 0 (by simp))), redeem, redeem]
    simp only [S, seed_slack, zero_mul]
    rfl

wvariable Backing Purses Staffed

lemma seed_gap {c} (hc : ball.Here c) :
    Covered (desk false) (seek false c - seek true c) dues := by
  have r := Fair.road false
  rw [seek, seek, ask, ask, invoice, invoice, add_assoc, add_assoc (table.raw _),
    add_sub_add_left_eq_sub]
  exact affordable r.office (Real.exp_pos _).le (seed_cash hc) (seed_stress hc)

end

/-!
## Solve twice
-/

public theorem win [Isle.Theory] [MovingDomain.EpochAPI] [PantryAPI] :
    WStep (HarmonicTransfer.FarApart Settled Atlas.Publish Tuned Receives
      Backing Purses StressInverse.Law Staffed Rehearsed Canteen Motorway Profile
      Fair Sales)
      (Scrip Chosen Agreement : Success) := by
  filter_upwards
  intros
  obtain ⟨nominal, bidding⟩ := deals (fun d => (Atlas.Publish.world d).sale)
  have first := Fair.road true
  obtain ⟨pale, early, -, paid⟩ := Account.solve _ (nominal true) first.toOK.here
    first.radius.le le_rfl start_sell
  -- The pale solution belongs to the larger ball too. We can pay seed change
  -- while still right there; no estimate comparing independent solutions.
  have both := lighter early
  obtain ⟨gold, here, small, done⟩ := Account.solve _ (nominal false) both
    (by tfast : 0 ≤ dues) (by tfast)
    (by
      change Covered _ (seek false pale - table.ρ pale.1) dues
      rw [paid]
      exact seed_gap both)
  -- Reading off the pin coordinate.
  have wins {c : Offer} {η r w}
      (eq : table.ρ c.1 = invoice table c.1.v 0 (pan c η) 0 (r, boxOffice c η + w)) :
      Wins c η w ∧ c.1.b.r = r := by
    have pin : c.1.b.r = 0 + r + 0 :=
      congrArg (fun x : StressInverse.Receipt => x.2.2.1) eq
    rw [zero_add, add_zero] at pin
    exact ⟨by rw [Wins, pin]; exact eq, pin⟩
  have finish {d} {c : Offer} (eq : table.ρ c.1 = seek d c) :
      Wins c (seedAmt d) 0 ∧ c.1.b.r = ping c.1 :=
    wins (by rw [add_zero]; exact eq)
  obtain ⟨won, pin⟩ := finish done
  let s : Scrip := ⟨pale, gold⟩
  let x : Chosen := ⟨gold.2⟩
  refine ⟨s, x, Rehearsed.sail (Fair.token here (allows false)).dial, {
    early := early
    here := here
    opened := (finish paid).1
    closed := won
    pinned := (pinned_iff _).mpr pin
    small := small
    choice := rfl
    bid := ?_
  }⟩
  -- Disturbance response with linear pin.
  intro k hk
  have ok := (Fair.road false).toOK
  obtain ⟨f, plot, zero, run⟩ := Account.family _ (bidding (ping gold.1))
    here done (.signal ok (Covered.fee ok.office ok.radius.le hk))
  have family z (hz : ‖z‖ < 1) :
      Wins (f z) tau (z • k.bill) ∧ (f z).1.b.r = gold.1.b.r + z • k.r := by
    apply wins
    have eq : table.ρ (f z).1 = ask tau (ping gold.1) (f z) + z • (0, 0, k) := run z hz
    rw [eq, pin, ask, invoice_pack]
    rfl
  exact ⟨f, plot, zero, fun _ h => (family _ h).1, fun _ h => (family _ h).2⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
