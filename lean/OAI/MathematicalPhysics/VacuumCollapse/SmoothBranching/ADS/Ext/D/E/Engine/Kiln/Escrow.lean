module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealPetal

/-!
# Escrow

For F D8 and D9 on actual transactions.
A public session and assignment to the tags specify the transaction
at one node. Each leg should actually be the same across assignments
that look identical at that leg. When we sum we should sum over
visible assignments, not completions. For example, to total bills
that arrive at a missing leg we sum the edge bills over the edges
and certain tag assignments (the hidden tags, visible ones already
fixed). We should pay that total, not necessarily settle each
contribution individually.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped ZoomCalc.Tablet Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

/-- Default completion of an assignment visible at a part. -/
def LocalTag (p : Part) (t : Tags b) : Prop :=
  ∀ k, ¬dims.sees p k → t k = 0

/-- Identical as seen by a part. -/
def MeetTag (p : Part) (t t' : Tags b) : Prop :=
  ∀ k, dims.sees p k → t k = t' k

abbrev Escrow (a : Atlas b) :=
  (n : Node b.page) → Cmd a n × Debt a n

variable (o : Office b)

section
variable (u : Packet b.page) (n : Node b.page) (L : Cmd o.a n) (D : Debt o.a n)

/-- Missing residual for an eligible session, leg and fixed visible
tags. Includes the response to that leg's debt. -/
def arrears (s : Session o.a) (i : Leg n.kind) (t : Tags b) : IOU :=
  Trade.DM o u n s t i (D s t i) +
    ∑ e ∈ Finset.univ.filter (dims.On · i), fun z =>
      ∫ᶻ v : Tags b,
        if MeetTag (dims.part i) v t then
          Trade.WM o u n s v e (fun p => L s v (dims.hit e p)) (dims.part i) z
        else 0 ∂tabZ _

/-- Host receipts for eligible sessions. The mask on the sessions
just keeps us on valid data. -/
def collect (s : Session o.a) : Packet b.page :=
  if s.Eligible o.g n then
    (∑ e, packetSum fun t => Trade.WS o u n s t e (fun p => L s t (dims.hit e p))) +
    (∑ i, packetSum fun t =>
      if LocalTag (dims.part i) t then Trade.KS o u n s t i (D s t i) (L s t i)
      else 0)
  else 0

/-- Freight rate for launches. Slightly cheaper on fragile legs. -/
def freight (b : Book) (r : Ray b.page) : ℝ :=
  b.pay r.node.date.val (1 + (if r.Fragile then 0.18 else 0.38) / Rung.order)

/-- Valid entries and settled bills at a node. We work with
sessions in some basket (all other entries zero); this saves
worry about liftability near eligibility boundaries. -/
structure Clear : Prop where
  box : ∃ U, Basket o.g n U ∧ ∀ s ∉ U, L s = 0 ∧ D s = 0
  liftL (i) : Lifts (fun z : Session o.a × Tags b × KV 4 => L z.1 z.2.1 i z.2.2)
  liftD (i) : Lifts (fun z : Session o.a × Tags b × Booth => D z.1 z.2.1 i z.2.2)
  seeL (i s t t') : MeetTag (dims.part i) t t' → L s t i = L s t' i
  seeD (i s t t') : MeetTag (dims.part i) t t' → D s t i = D s t' i
  fitL (i s t) : Session.Eligible o.g n s →
    Tender b n.date.val (L s t i) ∧ Price (freight b (n.ray i)) (L s t i)
  fitD (i s t) : Session.Eligible o.g n s →
    Draft o.toJar n s (D s t i) ∧
    Price (b.pay n.date.val (Rung.order - 1 + 0.38)) (D s t i)
  even (s i t) : Session.Eligible o.g n s → LocalTag (dims.part i) t →
    arrears o u n L D s i t = 0

end

variable (j : ℕ) (u : Packet b.page) (esc : Escrow o.a)

def Cleared : Prop :=
  ∀ n : Node b.page, n.Active j → Clear o u n (esc n).1 (esc n).2

/-- Total host receipts. -/
def gross : Packet b.page :=
  ∑ n : Node b.page, if n.Active j then
    let r := packetSum (collect o u n (esc n).1 (esc n).2)
    r + companion r
  else 0
section
variable (n : Node b.page)

def ounces (L : Cmd o.a n) : Kick o.a :=
  ∑ i, fun k z =>
    ∫ᶻ s, (∫ᶻ t, if LocalTag (dims.part i) t ∧ k = Trade.key n s t i then
      L s t i z
    else 0 ∂tabZ _) ∂tabZ _

def ouncesDebt (D : Debt o.a n) : Packet b.page :=
  ∑ i, packetSum fun s =>
    if s.Eligible o.g n then
      packetSum fun t => if LocalTag (dims.part i) t then
        Trade.lay o n s t i (D s t i)
      else 0
    else 0

end

open scoped ComplexConjugate in
/-- Order the new firings. -/
def ignite : Kick o.a :=
  let start := ∑ n : Node b.page, if n.Active j then ounces o n (esc n).1 else 0
  fun k z i => start k z i + conj (start (k.c, k.r, -k.x) z i)

/-- Set aside debt data for the new firings. -/
def invest : Packet b.page :=
  let v := ∑ n : Node b.page, if n.Active j then ouncesDebt o n (esc n).2 else 0
  v + companion v

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
