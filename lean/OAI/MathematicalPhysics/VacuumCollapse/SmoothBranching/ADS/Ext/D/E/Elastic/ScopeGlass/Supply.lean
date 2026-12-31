module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticWageMacFilm

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor.Case
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.API

/-!
# Setting the compact solver

Geometric input for F D5. At an active session of a loom or a
pair, with nonzero cash, read the scene. Each square strip of the
pair, or the entire loom, gives a wage stall and satisfies all its
steering and regularity conditions. This file collects guarantees;
it does not yet solve compact equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place Symbol WageMac Taylor Place.Voltage
open scoped ZoomCalc.Tablet

variable [Request] [Design]

section
variable [Forecast] [Zoom] {b : Book}

variable {a : Atlas b} (n : Node b.page) {k : Kind}

/-- Scene at this session. -/
def view (s : Session a) :=
  a.scene s.cell n s.cash

def track (p : PS a) (i : Leg n.kind) : Taylor.Rail :=
  a.rail p.1.cell (n.ray i) (p.1.pay n p.2)

def knobs (p : PS a) (i : Leg n.kind) : LegKnob → K :=
  (track n p i).knows (view n p.1) Rung.freq

def tracksOn (m : Strip n.kind k) (p : PS a) (i : Leg k) : Taylor.Rail :=
  track n p (m.leg i)

/-- Appropriate storm tests for either usable kind. -/
def tempest : (j : Kind) → Storm 2 → Tempest j 2
  | .loom => Storm.loom
  | .square => Storm.square
  | _ => fun _ => ⟨0,0⟩

def stall (m : Strip n.kind k) (U : Set (Session a)) :
    Wage.Stall b k (Dept U) where
  date := n.date
  τ := a.lamp.τ
  germ p := (view n (file p).1).germ
  cash p := a.currency (file p).1.cell
  lines p i := a.lines (file p).1.cell n (m.leg i)
  chit p := (file p).1.pay n p.2

/-- A table safe for transmissions. -/
def Safe (U : Set (Session a)) : Prop :=
  ∀ s ∈ U, a.works s.cell n.job ∧ s.cash ≠ 0

section
variable [Boards] (m : Strip n.kind k) {U : Set (Session a)}
  (p : Dept U) (i : Leg k)

lemma cost_eq :
    ((stall n m U).stamp p).s.cost i = (tracksOn n m (file p) i).cost := by
  rw [Sample.cost, EE.half, map_inv₀, map_ofNat, mul_comm, ← div_eq_mul_inv]
  rfl

lemma drift_eq :
    ((stall n m U).stamp p).drift i =
      (tracksOn n m (file p) i).tilt (view n (file p).1) := by
  rw [Stencil.Stamp.drift, cost_eq]
  rfl

lemma intercept_eq :
    ((stall n m U).stamp p).intercept i =
      (tracksOn n m (file p) i).Y (view n (file p).1) := by
  rw [Stencil.Stamp.intercept, drift_eq]
  rfl

end

variable [Boards] [FrameTheory] [Ingot] [Touch.Battery]

structure Supply (U : Set (Session a)) : Prop where
  sound (s) : s ∈ U → (view n s).Sound
  ref (s) : s ∈ U → Price 0 (view n s).sRef
  read (p) (h : p.1 ∈ U) (i) : Reading b (view n p.1) (track n p i)
  valid (p) (h : p.1 ∈ U) (i) : (track n p i).Valid (view n p.1) Rung.freq
  center (p) : p.1 ∈ U → Price 0 ((layout a n).center p)
  mark (p) : p.1 ∈ U → ∀ i, Price 0 ((layout a n).mark i p)
  ready {j} (m : Strip n.kind j) : m.Proper →
    (stall n m U).Ready (tempest j) (m.border n U)
  joint {j} (m : Strip n.kind j) : m.Proper → ∀ p, p.1 ∈ U →
    Taylor.Ready Rung.freq (view n p.1) (tracksOn n m p)
  stamp {j} (m : Strip n.kind j) (p : Dept U) :
    Taylor.stamp Rung.freq (view n (file p).1) (tracksOn n m (file p)) = (stall n m U).stamp p
  rails_see {s} (hs : s ∈ U) (i) {t t' : Tags b} :
    (∀ k, dims.sees (dims.part i) k → t k = t' k) →
      track n (s,t) i = track n (s,t') i
  knobs_see {s} (hs : s ∈ U) (i) {t t' : Tags b} :
    (∀ k, dims.sees (dims.part i) k → t k = t' k) →
      knobs n (s,t) i = knobs n (s,t') i
  knobs_lifts (i v) : LiftsOn (fun p => knobs n p i v) {p | p.1 ∈ U}
  knobs_slow (i v) {p} : (tracks a).plot p → (∀ w, (p w).1 ∈ U) →
    (tracks a).code.ok (fun w => knobs n (p w) i v)
  setup : Tensor.Fluent (tracks a) → Tensor.Setup (layout a n) (100*b.i 1)

variable [Wicket]

structure Seal (a : Atlas b) {r} (s : Sprite b r) : Prop where
  cred : ∃ o : Assay, o.cloth = squareProbe ∧ o.cut = cutProbe ∧
    o.storm = Ingot.checks b ∧ a.Credential s o Touch.Battery.tests
  time_low : Low (b.yr.x * b.page.v 235.5) b.yr.time.inherited
  slow_price : Price (b.f * b.page.v 234.8) b.yr.time.slow
end

class FocusTheory [Boards] [FrameTheory] [Ingot] [Touch.Battery] [Wicket] : Prop where
  supply [Forecast] [Zoom] {b : Book} {a : Atlas b} {r} {s : Sprite b r}
      {n : Node b.page} {U : Set (Session a)} :
    Seal a s → (n.kind = .loom ∨ n.kind = .pair) → Safe n U → Supply n U

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.ScopeGlass
