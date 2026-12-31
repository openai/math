module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart

/-!
# Principal band portraits

Reflecting proof, ADS hcell. Density and impact-current components
read in the thin equatorial band, ignoring shear and higher-order
terms. Also the ideal first responses in these observables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Seat

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Request] [Design] [Block] [Loom]

variable (s : Seat)

def leafEnergy (x : Vars) (i : Clr) (j : Fin 2) (φ : K) (v : Y) : K :=
  x.m i j φ * x.f i j φ * (s.naked x i j φ v).normSq

def leafRise (x : Vars) (i : Clr) (j : Fin 2) (φ : K) (v : Y) : K :=
  let a := s.naked x i j φ
  x.m i j φ * (conj (a v) * difZ a v (arr2 0 1)).im

/-- Integrate physical radiation amplitude observable in the time coordinate.
Latitude is ℓ*y. Ignore phase and shear. -/
def sweep (a : Vars → Clr → Fin 2 → K → Y → K)
    (lam : K) (z : Vars) (y φ : K) : K :=
  ∑ i, (if i = 0 then lam else 1) *
    ∑ j, ∫ᶻ x, a (s.atZ z) i j φ (arr2 x y)

/-- Density in the band, principal. -/
def paint := s.sweep s.leafEnergy

/-- Longitudinal component of the impact current in the band, principal. -/
def paintU := s.sweep (fun x i j φ v => s.β i * s.leafEnergy x i j φ v)

/-- Vertical component of the impact current divided by ℓ, principal. -/
def paintL := s.sweep s.leafRise

/-- Ideal first response. -/
def traceQ (lam : K) (z : Vars) (y φ : K) : K :=
  difZ (fun t => s.paint (t*lam) (t • z) y φ) 0 1

def traceU (lam : K) (z : Vars) (y φ : K) : K :=
  difZ (fun t => s.paintU (t*lam) (t • z) y φ) 0 1

def traceL (lam : K) (z : Vars) (y φ : K) : K :=
  difZ (fun t => s.paintL (t*lam) (t • z) y φ) 0 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Seat
