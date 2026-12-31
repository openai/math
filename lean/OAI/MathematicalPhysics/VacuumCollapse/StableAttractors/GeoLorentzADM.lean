module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# ADM decomposition (definitions)
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {n : ℕ}

namespace Mat

variable (g : Mat (n+1))

def lapse : ℝ := (Real.sqrt (-g.inv 0 0))⁻¹

def shift : X n := fun i => - g.inv 0 i.succ / g.inv 0 0

def slice : Mat n := fun i j => g i.succ j.succ

/-- Unit normal to the spatial slice, future pointing (for Temporal g). -/
def normal : X (n+1) := -g.lapse • g.inv.mv dtCov

/-- Metric with given lapse, shift, and spatial metric:
`-N² dt² + hᵢⱼ(dxⁱ+βⁱdt)(dxʲ+βʲdt)`. -/
def adm (N : ℝ) (β : X n) (h : Mat n) : Mat (n+1) :=
  Fin.cons (X.cons (-(N^2) + h.bil β β) (h.tp.mv β))
    (fun i => X.cons (h.mv β i) (h i))

end Mat

/-- A proper size on temporal matrices (compact sublevel sets). -/
def temporalSize (g : Mat (n+1)) : ℝ := ‖g‖ + ‖g.inv‖ + g.lapse

/-- A regular metric with temporal zeroth coordinate, near a point.
At boundary points require the fields (total functions) to be symmetric
also off the domain near that point. -/
structure TemporalAt (k : ℕ∞) (G : X (n+1) → Mat (n+1)) (x : X (n+1)) : Prop where
  smooth : CAt k G x
  eventually_temporal : ∀ᶠ y in 𝓝 x, Temporal (G y)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
