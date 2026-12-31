module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind

/-!
# Rotating atmosphere for the two-year effective-field solver

There are two different uses in the annular extension/renewal
(ADS dann). We run the WKB solver for:

* expansion of an accurate region into smaller depth, using
  a trimmed plan with a very special wave packet;
* renewal after such an expansion, using a larger plan but
  for now blank programs.

In both cases the density must have excellent regularity as an
input to the radial integration, and both the density and effective
Hamiltonian have to preserve axial symmetry **exactly** in a zone.
Later comparisons and estimates can be done to price tolerances;
here we require exact claims.

The criterion here works in either setting. It exploits that the
tighter regularity tests (including invariance under change of axial
observer) will be needed by the solver only on certain fields; we may
check them *in addition to* the ordinary width tests. And they won't
have to be verified through the fast oscillation machinery, just as
ground profile tests.

* `Orbit`: always metered with two years, even if only
  using the pens of one. Always includes the special packet.
* `Orbit.Climate`: the extra grammar for the tight estimates.
  It must be closed under all active moves (suitably guarded);
  we don't ask here for width control.
* `Orbit.Weather`: complete checks for using this approach.
* `Orbit.Wears`: criteria also to insert the leading metric itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Crown Counter
open scoped Matrix

section Inputs
variable [Request] [Design] [Forecast] [Zoom]

/-- Parameters for one invocation family. Geometry comes from
two brochures; each also has the option to use shorter masts. -/
structure Orbit where
  y : Brochure
  z : Brochure
  short : Stand → Bool
  slow : Finset Year.Cell
  fast : Finset Year.Cell
  t : Toll
  Λ : K
  /-- Input width on the sky. -/
  R : ℝ
  /-- Output width. -/
  S : ℝ
  zone : Set K4

namespace Orbit
variable (o : Orbit)

def side : Stand → Brochure
  | .now => o.y
  | .ahead => o.z

def survey : Stand → Survey
  | .now => .full
  | .ahead => .lite

abbrev m : Mileage := ⟨o.y.slip.year, o.z.slip.year⟩

abbrev meter : Meter := ⟨o.m, o.t, o.m.y.uThin, false⟩

abbrev issue : G.Issue := ⟨o.y.slip, o.y.hall, o.y.print.hall, o.y.print.year⟩

abbrev plan [E.Size] : Plan := ⟨o.fast, G.cameo o.issue.menu, o.slow, none⟩

section Geometry
variable [E.Size] [G.Office]
variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

def file (d : Stand) := Passport.file (o.side d) (survey d) (o.short d)

/-- Actual solver geometry at each sky. -/
def terrain : Terrain o.plan Unit (Fin 3) :=
  Passport.terrain _ o.file (fun j _ => G.Office.geo o.issue j)

end Geometry

/-- Charge and budget checks. -/
structure Costs : Prop where
  mile : o.m.Long
  toll : o.t.Valid o.m.y o.m.y.uThin
  fee : o.m.y.x * c 69 ≤ o.t.charge
  inWidth : 10^9 * o.t.charge ≤ o.R
  width : 10^9 * o.R ≤ o.S
  outWidth : o.S ≤ o.m.y.x * c 100
  lambda : Price 0 o.Λ

/-- Air for sector checks. Eligible on ledger at no cost; also
wide, for eligibility even in a terminal grammar testing ordinary
width violations. -/
def air (P : Ledger) (f : Strip Unit (Fin 3)) : Prop :=
  P 0 f ∧ UniformZ (1000 * o.t.charge) (f ())

section Bed

/-- The rotated family, as used by the solver (complexified). -/
def pose (g : K → Cloth K) (z : Sky) : MF :=
  fun x => (Passport.base g z x).map fun r => (r : KC)

/-- Metric entry tests including two functions of the determinant. -/
structure Entry (P : Ledger) (g : K → Cloth K) : Prop where
  met (i j) : P 0 (fun _ z => pose g z.1 z.2 i j)
  det : P 0 (fun _ z => (pose g z.1 z.2).det⁻¹)
  vol : P 0 (fun _ z => Raw.vol (pose g z.1) z.2)

/-- Leading input metric. -/
structure Wears [E.Size] (P : Ledger) (g : K → Cloth K) : Prop extends Entry P g where
  healthy (v x) : Healthy (g v x)
  wide : UniformZ o.R (Function.uncurry (Passport.base g))
  penFee (s : Stand) : o.plan.occupied s → ∀ v x,
    Price (s.year o.m).tol (g v x - (o.side s).nom v x)
  guestFee (z : Sky) : o.issue.warm (pose g z)

end Bed

section Climate
variable [E.Size] [G.Office]
variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

/-- All moves (allowing the simpler common bandwidth). -/
def path : Track Sky where
  cue := ∅
  move := {E | ∃ c, ∃ m : DSL.Move, m.Legal o.t.wide ∧
    E = fun z => m.op ((o.terrain.palette o.t c).rule () z)}

/-- Poses differing only in axial angle. -/
def Across (z z' : Sky) : Prop := z 0 = z' 0 ∧ z 2 = z' 2

structure Climate (P : Ledger) : Prop where
  bank : o.path.Bank Prod.snd o.m.y.depth P
  aura : o.terrain.Aura o.t
  earns : o.terrain.Deserves o.m o.t
  sky {n f} : n.size ≤ o.m.y.depth → P n f → ∀ {z z'}, Across z z' →
    ∀ x ∈ o.zone, f () (z,x) = f () (z',x)
  spike {f} : f ∈ o.terrain.offers → ∀ {z z'}, Across z z' →
    ∀ x ∈ o.zone, ∀ ξ, ExactPrice 0 ξ → f ((),z) (x,ξ) = f ((),z') (x,ξ)
  wage {f} : G.Wax o.issue f → P 0 (fun _ z => f z.2)

structure Weather (P : Ledger) : Prop extends o.Climate P, o.Costs where
  solid : o.terrain.Firm o.m o.t (o.air P)
  zone : Avg.Wide o.t.charge o.zone
  credible : o.issue.Credible
  portrait (r : o.plan.Leaf) (v : Bool) : r.stand = .ahead →
    G.Portrait.On (Depth.D0 o.issue.y.x) o.issue.area (G.Office.eye o.issue)
      (o.terrain.palette o.t (r.seat.wing v)) (o.air P)

end Climate

/-! ## Solver guarantees -/

/-- E is the effective density and H the effective Hamiltonian.
`U` is the region on which we're testing optics properties
at this aperture. -/
structure Calm (P : Ledger) (U : Set K4)
    (E : K → MF) (H : K → OH) : Prop where
  density (i j) : P (tick o.m.y.depth)
    (fun _ z => (Sky.turn z.1).pull (E (z.1 2)) z.2 i j)
  wide : UniformZ o.S (Function.uncurry E)
  lift : LiftsOn (Function.uncurry H) {p | p.2.1 ∈ U ∧ ExactPrice 0 p.2.2}
  hol (v x ξ) : x ∈ U → ExactPrice 0 ξ →
    Hol (Function.uncurry H) (disc o.S (v,x,ξ))
  axial (v x ξ) : x ∈ o.zone → ExactPrice 0 ξ →
    ∀ z, H v (AxK.rot z x, AxK.rot z ξ) = H v (x,ξ)

/-- The unrotated WKB recipe. -/
abbrev call : Call :=
  ⟨o.y.toTicket, o.z.toTicket, .full, o.fast, true, o.slow⟩

end Orbit

end Inputs

/-- For blank programs the criterion applies to the full ordinary recipe. -/
class Orbital [Request] [Design] [Forecast] [Block]
    [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
    [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [G.Office] : Prop where
  blank [Zoom] {o : Orbit} {P g} (weather : o.Weather P) (wear : o.Wears P g) :
    o.Calm P Set.univ
      (fun v => o.call.E o.Λ (o.y.ledger v) (o.z.ledger v) 0 (g v))
      (fun v => o.call.H o.Λ (o.y.ledger v) (o.z.ledger v) 0 (g v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
