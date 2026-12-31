module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Flame

/-!
# Reserves and fresh tabs

ADS dann (F.D9/D10) axial edits: signals from the optical cohorts
of stars. Each cohort is dated. The unmarked beams are booked in
advance: `reserve`. When making the marked payments we can straddle
two cohorts; at the beginning of a positive step d we carry an optical
payment on cohort d. Stepping through the choke involves changing
this payment and commencing a payment on cohort d+1. This is because
of overlap between adjacent steps' regions (we can't repair jets just
to one side of the frontier in isolation).

Here is notation for

* stating that nothing else has been launched in those modes;
* candidate contributions of fresh cohorts to the optical jets.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false

open ZoomCalc Place Engine Engine.Kiln Engine.Microwave

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} (o : Office b) (s : Flame o.a)

def reserve : Air → MP (Knobs b) :=
  ∑ d, ∑ i, o.seed (s.blank d i)

namespace Step

def ray (l : Load) (Y : Page b) : AXJet b.page :=
  arrow b (out o l Y).J

/-- Off-axis jet. -/
def beam (l : Load) (Y : Page b) : AXJet b.page :=
  feeZ b (ray o l Y)

/-- Marked launch. -/
def paint (d : Date b.page) (F : AXJet b.page) : Packet b.page :=
  o.seed (s.tick d F)

/-- Fresh launch modes have only reserves and the marked launch. -/
def Fresh (d : Date b.page) (Y : Page b) (F : AXJet b.page) : Prop :=
  ∀ d₀ l, CartInt l → l.1.Single → d.val ≤ l.1.point.node.date.val →
    Packet.seats (coat o .wall .full Y - (reserve o s + paint o s d F)) d₀ l = 0

def later {m : Menu} (d : Date m) : Option (Date m) :=
  if k : d.val < Rung.steps m then some ⟨d.val + 1, Nat.succ_lt_succ k⟩ else none

def withNext {m : Menu} (d : Date m) {σ : Type} [Zero σ] (f : Date m → σ) : σ :=
  match later d with
  | none => 0
  | some d' => f d'

def candles (d : Date b.page) (F G : AXJet b.page) : Packet b.page :=
  paint o s d F + withNext d (fun d' => paint o s d' G)

abbrev wedge (a : Atlas b) (d : Date b.page) :=
  aperture a (d.val - 0.13) (Age.α b (d.val + 0.25))

abbrev wage {m : Menu} (d : Date m) := Age.wage d.val true

/-- Edit command validity. -/
structure Token (d : Date b.page) (X : Page b) : Prop where
  cmd : Command o (wage d) X
  moving : OnBeat b X
  real : Whole b X
  clean : Clean o X.2
  within : Within (wedge o.a d) X

def trimLine (a : Atlas b) (d : Date b.page) : K :=
  if d.val < Rung.steps b.page then a.depth (K.real ((d.val : ℝ) + 1.04))
  else 0.5e-16 * b.dial.Ldiam

/-- Strip for the optical problem. -/
def draw (a : Atlas b) (d : Date b.page) (p : KV 4) : Prop :=
  Fuzzy (trimLine a d) (p 2) ∧ Fuzzy (p 2) (a.depth (K.real ((d.val : ℝ) - 0.15))) ∧
  b.dial.Ap b.ann 608 (p 3)

/-- Eligible program signal (allows some inflation). -/
def HotBid (a : Atlas b) (d D : Date b.page) (F : AXJet b.page) : Prop :=
  F.Ready a D (wage d).t ∧ Price (b.pay d.val (Rung.order + 0.28)) F

abbrev BidMap (b : Book) := Date b.page → AXJet b.page → AXJet b.page

/-- A jet output map that is local in depth and close to identity. -/
structure Fair (a : Atlas b) (d : Date b.page) (B : BidMap b) : Prop where
  gains {D F q} : D = d ∨ later d = some D → HotBid a d D F → Price q F →
    ∀ v p, draw a d p → Price (q + b.i 8) (B D F v p - F v p)
  focus {D F G p} : D = d ∨ later d = some D →
    HotBid a d D F → HotBid a d D G → draw a d p →
    (∀ v p', High (2*b.d) (p 2 - p' 2) → F v p' = G v p') →
    ∀ v, B D F v p = B D G v p

end Step

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
