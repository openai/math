module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.AnalyticBall.ImplicitFunction
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget

/-!
# Clearing

We identify the closed graph of linear transactions on the account.
These include all needed trades for the approximate right inversion:
sell defect, broker the stress commands. Apply the implicit solver
using coupons. Also includes the application to pricing repinning.
-/

open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Motor.Account

open Analysis.AsymptoticField StressInverse MovingDomain Set Filter Topology Return
open scoped FastCol FastMatrix Repinning.Fast StressInverse.Fast Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] [Baseline] {d : ProbeBudget}
  {A : Type} [AddCommGroup A] [Module 𝓡 A]
  {c : Account d A} {L : A → Stress}
  {x q : Candidate A}

/-- Pose receipt after leading stress. -/
private def balance (d : ProbeBudget) (L : A → Stress) (x : Candidate A) : Receipt :=
  d.ρ x.1 - d.stress (L x.2)

/-- Linear transactions. Balance responds uniformly through this
account. -/
private structure Trade (c : Account d A) (L : A → Stress) (q : Candidate A)
    (e : Defect) : Prop where
  size : c.budget.B q c.radius
  cost : d.Cost e c.radius
  pay : ∀ x, c.Here x →
    balance d L (x + q) = balance d L x + d.σ e

private theorem move (hc : c.OK) (hx : c.Here x) (hq : c.budget.B q c.radius) :
    c.Here (x + q) := by
  rw [Here, add_sub_right_comm]
  exact hc.budget.add hx hq

private theorem lead_reg (hc : c.Market L) (hx : c.Here x) :
    RegularOn (L x.2) d.D :=
  let ⟨_, h⟩ := hc.listed.bound
  (h x hx).reg hc.climate.layout.ok.sheet

private theorem balance_lim (hc : c.Market L)
    (hx : c.Here x)
    {u : ℕ → Candidate A} (hl : c.budget.Lim u x) :
    Tendsto (balance d L ∘ u) atTop (𝓝 (balance d L x)) := by
  have hρ := hc.office.ρ_lim (u := fun n => (u n).1) (hx.valid hc.toOK)
    (fun _ he => (hl _ he).mono fun _ h => h.1)
  refine hρ.sub (hc.office.stress_lim (lead_reg hc hx) ?_)
  obtain ⟨C, hC⟩ := hc.listed.bound
  exact AnalyticGauge.plot_limit hc.budget (Sheet.good d.L.sheet AsymptoticMatrix3) hc.radius
    (show 0 ≤ max C 0 from le_max_right _ _)
    (F := fun x => L x.2)
    (fun _ h h' => hc.listed.pulse _ ⟨h, h'⟩)
    (fun _ h => (hC _ h).mono (le_max_left ..))
    hx hl

variable [HarmonicTransfer.FarApart]

omit [Scale] [Baseline] in
private theorem gain (s : Tier) : s.gain⁻¹ ≤ 1 / 2 := by
  apply le_half <;> ratify s

/-- Sell demand i up to half refund. At the unit scale. -/
private theorem sell (hc : c.Market L) {i} (hi : d.Cost i 1) :
    ∃ q e, c.budget.B q 1 ∧ d.Cost (i - e) (1 / 2) ∧
      ∀ s : 𝓡, ‖s‖ ≤ c.radius → Trade c L (s • q) (s • e) := by
  obtain ⟨M, hM, broker⟩ := hc.broker
  obtain ⟨x, a, S, w, hx, ha, hS, hw, sale⟩ := hc.sales M hM i hi
  obtain ⟨η, T, hη, ⟨hT, y, hy, b, hb, deal⟩, lead⟩ := broker S w hS hw
  -- Combined transaction yields a pose and a stress.
  let q := (x + y, η)
  have hq : c.budget.B q 1 := ⟨hc.office.pose.add hx hy, hη⟩
  let e := i - (a + b)
  have href := hc.office.defect.add (hc.office.defect.mono ha (gain _)) hb
  have he : d.Cost e 1 :=
    hc.office.defect.toLaws.sub hi (hc.office.defect.mono href (half_le_self zero_le_one))
  have out : d.ρ q.1 = d.σ e + d.stress T := by
    rw [show q.1 = x + y from rfl, hc.office.ρ_add hx.valid hy.valid, sale]
    unfold e
    rw [hc.office.σ_sub (hc.office.spec hi) (hc.office.spec href),
      hc.office.σ_add (hc.office.spec ha) (hc.office.spec hb), ← deal]
    abel

  refine ⟨q, e, hq, by unfold e; rw [sub_sub_cancel]; exact href, fun s hs => ?_⟩
  -- Scale to the account. The leader responds exactly.
  have hsq := hc.budget.mono (hc.budget.smul hq s) ((mul_one _).trans_le hs)
  refine ⟨hsq, hc.office.defect.mono (hc.office.defect.smul he s)
    ((mul_one _).trans_le hs), fun z hz => ?_⟩
  have hT' : RegularOn (s • T) d.D := (RegularOn.const s).smul hT
  have qvalid := (show d.Money q.1 1 from hq.1).valid
  change d.ρ (z.1 + s • q.1) - d.stress (L (z.2 + s • η)) =
    (d.ρ z.1 - d.stress (L z.2)) + _
  rw [hc.office.ρ_add (hz.valid hc.toOK) (hc.office.smul s qvalid),
    hc.office.ρ_smul s qvalid, out, smul_add,
    lead z.2 hz.dial s hs,
    hc.office.stress_add (lead_reg hc hz) hT',
    hc.office.stress_smul s hT, hc.office.σ_smul s (hc.office.spec he),
    ← add_assoc, add_sub_add_right_eq_sub, add_sub_right_comm]

/-- The graph of acceptable transactions, closed in both budgets. -/
private theorem graph (hc : c.Market L) :
    AnalyticGauge.Graph c.budget d.defect (Trade c L) c.radius where
  left := hc.budget
  right := hc.office.defect
  fills := AnalyticGauge.fills hc.budget.toLaws hc.office.defect.toLaws (fun _ => sell hc)
  zero :=
    ⟨hc.budget.toLaws.zero' hc.radius.le, hc.office.defect.toLaws.zero' hc.radius.le,
     fun _ _ => by rw [add_zero, hc.office.σ_zero, add_zero]⟩
  add _ _ _ _ h h' :=
    ⟨hc.budget.add h.size h'.size, hc.office.defect.add h.cost h'.cost,
     fun x hx => by
       rw [← add_assoc, h'.pay _ (move hc.toOK hx h.size), h.pay x hx, add_assoc,
         hc.office.σ_add (hc.office.spec h.cost) (hc.office.spec h'.cost)]⟩
  closed q e u b lu lb h := by
    have hq := hc.budget.toLaws.of_lim hc.radius.le lu (.of_forall fun n => (h n).size)
    have he := hc.office.defect.toLaws.of_lim hc.radius.le lb (.of_forall fun n => (h n).cost)
    refine ⟨hq, he, fun x hx => ?_⟩
    have lt := balance_lim hc (move hc.toOK hx hq) (u := fun n => x + u n)
      (fun _ he => (lu _ he).mono fun _ hn => by rwa [add_sub_add_left_eq_sub])
    refine tendsto_nhds_unique lt ((tendsto_const_nhds.add <|
      hc.office.σ_lim (hc.office.spec he) lb).congr ?_)
    exact fun n => ((h n).pay x hx).symm

omit [HarmonicTransfer.FarApart] in
/-- Remaining discrepancy after adjusting the balance. -/
private theorem pay (hc : c.OK) (hx : c.Here x)
    {F : Candidate A → Receipt} {u g : Defect} {r s : ℝ}
    (m : Trade c L q (u + g)) (hu : d.Cost u r) (hg : d.Cost g s)
    (h : (F (x + q) - d.stress (L (x + q).2)) - (F x - d.stress (L x.2)) = d.σ u) :
    d.ρ (x + q).1 = F (x + q) + (d.σ g - (F x - d.ρ x.1)) := by
  have b := m.pay _ hx
  rw [balance, balance, hc.office.σ_add (hc.office.spec hu) (hc.office.spec hg), ← h] at b
  rw [sub_eq_iff_eq_add.mp b]
  abel

/-! ## Solution by changing the balance

Use coordinates centered at `x`. Let `e` be the defect function given
by a coupon for `F - stress ∘ L`. A new transaction (for an increment
`q`) should pay `e(x+q) - e(x) + g` where `g` covers the discrepancy
at `x`; this is the equation we use the implicit solver on.

For analytic calls we start from *zero* discrepancy, instead using
`g` to pay for a disturbance at `x+q`. This still gets us a small-Lipschitz
fixed-point problem, with analytic dependence, so we can even solve
throughout an analytic family.
-/

private def changeBill (x : Candidate A) (e g : Candidate A → Defect)
    (q : Candidate A) : Defect :=
  (e (x + q) - e x) + g (x + q)

omit [HarmonicTransfer.FarApart] in
private theorem halves (hc : c.OK) (hx : c.Here x) {e g}
    (he : c.Gains e) (hg : c.Gains g)
    {r} (hr : r ≤ c.radius) :
    AnalyticGauge.Halves c.budget d.defect r (changeBill x e g) := by
  intro i j hi hj s hs b
  have pi := move hc hx (hc.budget.mono hi hr)
  have pj := move hc hx (hc.budget.mono hj hr)
  have b' : c.budget.B (x + i - (x + j)) s := by rwa [add_sub_add_left_eq_sub]
  rw [changeBill, changeBill, add_sub_add_comm, sub_sub_sub_cancel_right]
  exact hc.office.defect.add (he pi pj hs b') (hg pi pj hs b')

omit [HarmonicTransfer.FarApart] [Module 𝓡 A] [Baseline] in
private theorem changeBill_zero (x : Candidate A) (e g : Candidate A → Defect) :
    changeBill x e g 0 = g x := by
  rw [changeBill, add_zero, sub_self, zero_add]

/-- Solve. Starting at x with discrepancy covered at cost r,
find an exact solution within r. -/
public theorem solve (c : Account d A) {L F x r}
    (h : c.Ready False L F) (hx : c.Here x) (hr : 0 ≤ r) (le : r ≤ c.radius)
    (he : Covered d (F x - d.ρ x.1) r) :
    ∃ y, c.Here y ∧ c.budget.B (y - x) r ∧ d.ρ y.1 = F y := by
  obtain ⟨g, hg, rg⟩ := he
  obtain ⟨e, p, cost, -⟩ := h.price

  obtain ⟨q, hq, m⟩ := (graph h.toMarket).solve hr le
    (by rw [changeBill_zero]; exact hg)
    (halves h.toOK hx p (.const h.toOK g) le)

  have hy := move h.toOK hx (h.budget.mono hq le)
  refine ⟨x + q, hy, by rwa [add_sub_cancel_left], ?_⟩
  rw [pay h.toOK hx m (p.cost h.toOK hy hx) hg (cost hy hx), rg, sub_self, add_zero]

/-- Given a solution, keep solving analytically as the charges change
(by an affordable disturbance). -/
public theorem family (c : Account d A) {L F D x}
    (h : c.Ready True L F) (hx : c.Here x) (rx : d.ρ x.1 = F x) (hD : c.Disturbance D) :
    ∃ X, c.Plot X ∧ X 0 = x ∧ ∀ z, ‖z‖ < 1 → d.ρ (X z).1 = F (X z) + D z (X z) := by
  obtain ⟨g, pg, dg, ag, h0⟩ := hD
  obtain ⟨e, p, cost, a⟩ := h.price

  have here {q} (hq : c.budget.B q c.radius) := move h.toOK hx hq
  have shift {Q} (a : c.budget.Plot Q)
      (b : ∀ z, ‖z‖ < 1 → c.budget.B (Q z) c.radius) :
      c.Plot (fun z => x + Q z) :=
    ⟨h.toOK.budget.plot_add (h.toOK.budget.plot_const _) a, fun z hz => here (b z hz)⟩

  obtain ⟨Q, hQ, q0, m⟩ := (graph h.toMarket).family h.radius.le
    (F := fun z => changeBill x e (g z))
    (fun z hz => by rw [changeBill_zero]; exact (dg z hz x hx).2)
    (by rw [changeBill_zero]; exact h0 x hx)
    (fun z hz => halves h.toOK hx p (pg z hz) le_rfl)
    (fun _ b e =>
      h.office.defect.plot_add
        (h.office.defect.plot_sub (a trivial _ (shift b e)) (h.office.defect.plot_const _))
        (ag _ (shift b e)))

  refine ⟨_, shift hQ (fun z hz => (m z hz).1), by rw [q0, add_zero], fun z hz => ?_⟩
  have hy := here (m z hz).1
  obtain ⟨eqD, hg⟩ := dg z hz _ hy
  rw [pay h.toOK hx (m z hz).2 (p.cost h.toOK hy hx) hg (cost hy hx),
    rx, sub_self, sub_zero, eqD]

/-! ## Nonlinear pin request -/

open Repinning

variable {b : ℝ} {a : Pack}

public theorem Road.cheap (hc : c.Road b) (ha : Cheap d.dial (a + c.center.1.b))
    (hx : c.Here x) : Cheap d.dial (a + x.1.b) := by
  have h : Cheap d.dial (x.1.b - c.center.1.b) := by
    refine hx.money.fee.mono ?_ ?_ ?_
    all_goals ratify d.tier [hc.radius, hc.mild.small, hc.speed]
  have e := ha.add h hc.climate.timing.dial
  rwa [add_assoc, add_sub_cancel] at e

variable [Base] [Profile]

/-- Repinning price used here and in Clear. -/
public theorem repin_price {s : Tier} {D : Ports.Dial} {q x y : Pack} {r}
    (hd : D.OK) (hx : Cheap D (q + x)) (hy : Cheap D (q + y)) (hr : 0 ≤ r)
    (gap : Small (x - y).clip (s.diagnose * r)) :
    PinFee D (Base.repin (q + x).clip - Base.repin (q + y).clip)
      (s.repin * (r / 2)) := by
  have hs {z} (hz : Cheap D z) : Small z.clip shave :=
    hz.bill.small.mono (by trop)
  have g : CloseClip (q + x).clip (q + y).clip (s.diagnose * r) := by
    apply Small.close
    change Small ((q + x) - (q + y)).clip _
    rwa [add_sub_add_left_eq_sub]
  exact (Profile.pin hd (hs hx) (hs hy) g).mono
    (by rw [← mul_div_assoc]; apply le_half <;> ratify s [hr])

/-- Lipschitz pricing of repinning. Unlike most coupons, only
for solving, not for analytic appeals. -/
public theorem Road.pin (hc : c.Road b) (ha : Cheap d.dial (a + c.center.1.b)) :
    c.Coupon False (fun x => (0, 0, Base.repin (a + x.1.b).clip - a.r, 0)) := by
  let r (x : Candidate A) := Base.repin (a + x.1.b).clip
  refine ⟨fun x => (0, 0, 0, 0, r x, 0), ?_, ?_, False.elim⟩
  · intro x y k hx hy hk h
    have m : d.Money (x.1 - y.1) k := h.1
    have p := repin_price hc.climate.timing.dial (hc.cheap ha hx) (hc.cheap ha hy) hk
      m.fee.bill.small
    have z := hc.office.defect.toLaws.zero' (show 0 ≤ k / 2 by positivity)
    simp only [Prod.mk_sub_mk, sub_zero]
    exact { z with fee := ⟨p, z.fee.bill⟩ }
  · intro x y _ _
    simp only [Prod.mk_sub_mk, sub_zero, sub_sub_sub_cancel_right, exchange_bill hc.office]
    rfl

end PressureFeedback.Motor.Account

end

end OAI.MathematicalPhysics.NavierStokes
