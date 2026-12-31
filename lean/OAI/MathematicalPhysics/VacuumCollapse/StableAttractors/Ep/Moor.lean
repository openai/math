module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensLensPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePilot

/-!
# Raw formulas for the catalog

Background formulas for the small interfaces `Catalog`, `Timing`;
`Mooring` records equalities with those interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Moor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Kit Cyl
variable [Epoch]

variable [Cur] (l : Kit.Lens)

def speed (s : Side) (t : ℝ) : ℝ :=
  let z := l.line s t
  mix s (Ray.event t z) ⬝ᵥ Ray.event 1 (Ray.rhs (station.wide s) 0 t z)

/-- Mixed clock reading on a ruling, as a function of either cylinder's time. -/
def stamp : Side → ℝ → ℝ
  | .inner, t => ∫ u in l.t..t, speed l .inner u
  | .outer, t => ((0.5 - l.entry) - l.t) + ∫ u in l.entry..t, speed l .outer u

def castKey (s : Span) : Ray.Phase 3 :=
  let z := (Cast.rule l).sample (l.t + s.lo)
  Ray.dil (-z.2 0)⁻¹ z

/-- Stage the rail over the designated time interval with a comoving launch key;
not yet tracing the line. -/
def mount (s : Span) : Rail where
  c := ⟨s, (Cast.rule l).stop 98 - l.t, l.t⟩
  key := castKey l s
  line := fun _ => 0
  mast := -4

/-- Trace the nominal ruling in the absolute master chart. -/
def ride (A : Rail) (t : ℝ) :=
  A.nominal.E t A.key + A.c.offset

open Wedge

def proximity (t : ℝ) (θ : X 2) :=
  dist (adil rates (depth rates t l.t) θ) (Cast.rule l).y

def distance (t : ℝ) (θ : X 2) (p : ℝ) :=
  sInf (insert 1 {r | ∃ i : Kit.Lens, i.Ok ∧ lensPrice i.track = p ∧ proximity i t θ = r})

/-- Ribbon price in the comoving transverse plane, interpolating between 0.80 and 0.98.
Compare distances to ruling labels of the two colors. See `proximity` for
dilation and epoch convention. -/
def rate (t : ℝ) (θ : X 2) :=
  let a := distance t θ 0.80
  let b := distance t θ 0.98
  max 0.80 (min 0.98 (0.89 + (a - b) / (a + b)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Moor
