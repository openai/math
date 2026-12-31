module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Escrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Arrow

/-!
# Macroscopic assay

For F D9. In an active step assume the transactions have cleared
with the incumbent as basis, and suppose we will also light batches
of star reserves. We need to be able to predict the results at less
convenient states. This vocabulary includes:
* `Chalet`: variables in a retention class;
* `Captain`: expanded concept of incumbent;
* `Guess`: hypotheses for prediction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora Microwave
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

abbrev Step (e : Age) (b : Book) : Prop :=
  e.Valid b ∧ e.runs ∧ (e.j:ℝ)+0.2 ≤ e.t

abbrev Stars (a : Atlas b) := Date b.page → Batch a

def orderStars {a : Atlas b} (j : ℕ) (s : Stars a) : Kick a :=
  ∑ d ∈ Finset.univ.filter (fun d : Date b.page => j ≤ d.val), ∑ i, s d i

variable (o : Office b) (e : Age)

structure Chalet (k : Kin b.page) (u : Packet b.page) : Prop where
  cabin : Cabin o e u
  met : u.Met (o.hearth e)
  tt : tt o u = u
  kin : keep k u = u

structure Captain (u : Packet b.page) : Prop extends Chalet o e (.host e.j) u where
  off : off o u = 0
  crop {a z} : keep .rays u a z ≠ 0 → Crop o e.j z.2
  price : Price (b.f * b.page.v 224.4) u

variable (j : ℕ)

/-- Reserve cohorts. -/
structure Stars.Sound (s : Stars o.a) : Prop where
  good {d : Date b.page} : j ≤ d.val → (s d).Good o.toJar (.wage j true)
  night {d : Date b.page} : j ≤ d.val → (s d).Night d
  self {d : Date b.page} : j ≤ d.val → (s d).Self
  hollow {d : Date b.page} : j ≤ d.val → (s d).Hollow d
  price {d : Date b.page} : j ≤ d.val → Price (b.pay j (1 + 0.259 / Rung.order)) (s d)

variable (u : Packet b.page) (s : Stars o.a) (esc : Escrow o.a)

/-- Premises on a transaction.
By `erase`, the incumbent also has a version where weak data are erased. -/
structure Grant : Prop where
  pos : 0 < j
  last : j ≤ Rung.steps b.page
  inc : Incumbent o j u
  erase : ∃ v, Incumbent o j v ∧ keep (.veteran j) v = v ∧ Price (b.pay j 0.201) (u - v)
  stars : s.Sound o j
  cleared : Cleared o j u esc

def spark : Kick o.a := orderStars j s + ignite o j esc

/-- Response in the fresh waves at linear order. -/
def premiere : Packet b.page :=
  primary o.rig j u (o.seed (spark o j s esc))

/-- Total of reserve bids. -/
def bids : AXJet b.page :=
  ∑ d ∈ Finset.univ.filter (fun d : Date b.page => j ≤ d.val), (s d).bid o u j

variable (v w : Packet b.page)

/-- Predict at `v+w+invest`. Here `v` is close to the incumbent;
`w` is the new wave, known to first order; both respect the fees. -/
structure Guess : Prop where
  grant : Grant o j u s esc
  cap : Captain o (.wage j true) v
  fresh : Chalet o (.wage j true) (.fresh j) w
  respect : off o w = 0
  vprice : Price (b.pay j 1.999) (v-u)
  wprice : Price (b.pay j 1.999) (w - premiere o j u s esc)

/-- Alternative testing stage in cutting (D10). To inspect individual
chips one can commit to one target and slope. -/
def spa (j : Jar b) (e : Age) (t : Target b.page) (σ : K) : Show j :=
  let p := e.showing j
  { p with
    program.book := fun c job => p.program.book c job ∧ job=.cut t
    cellar := some (t,σ) }

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
