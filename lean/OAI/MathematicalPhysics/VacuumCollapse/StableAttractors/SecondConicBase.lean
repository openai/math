module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Single-phase transport and solid ray labels

The operator `front` is the WKB transport operator on metric amplitudes,
i.e. the order-one term after conjugation by a single phase. See [V]
§§E1, J2, K. We take out the temporal-principal normalization if any,
so the derivative term is `2 (mv u ξ) • ∂`.

In `Conic`, `plug` maps a 3-vector to (vertex time, sky direction).
It is useful to have these solid coordinates (a single chart) when
integrating in ray labels.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace ER

open Raw

def Raw.front {R : Type*} [CommRing R] [Algebra ℚ R] (g u : Ten R)
    (p : Four (Ten R)) (a : Aux R) (ξ : Four R) (dξ : Four (Four R))
    (v : Ten R) (dv : Four (Ten R)) : Ten R :=
  (2 : R) • (∑ i, mv u ξ i • dv i) + (∑ i, ∑ j, unpack u i j * dξ i j) • v +
  eFirst g u p a (fun i => ξ i • v)

namespace Frozen

variable (s : Frozen) (g : TenF) (φ : ScalF)

def front (A : TenF) (p : X 4) : Ten ℝ :=
  Raw.front (g p) (invTen (g p)) (grad4 g p) (s.a p) (grad4 φ p) (hes4 φ p)
    (A p) (grad4 A p)

def cfront (A : X 4 → Ten ℂ) (p : X 4) : Ten ℂ :=
  Raw.front (R := ℂ) (fun i => g p i) (fun i => invTen (g p) i)
    (fun i j => grad4 g p i j) (fun i => s.a p i)
    (fun i => Complex.ofReal (grad4 φ p i)) (fun i j => Complex.ofReal (hes4 φ p i j))
    (A p) (grad4 A p)

end Frozen
end ER

namespace Conic
open Veil

/-- Solid to ray labels (for nonzero input). -/
def plug (y : X 3) : Pt :=
  X.cons (Real.log (len y)) (ang y)

/-- Ray to solid labels. -/
def solid (x : Pt) : X 3 :=
  Real.exp (x 0) • ang (X.tail x)

variable (a : Axis) (G : Pt → Mat 4)

/-- Solid labels to space at time t. -/
def send (t : ℝ) (y : X 3) : X 3 := X.tail (a.fire G (plug y) t)

/-- Absolute Jacobian, using sphere area and vertex time. -/
def jacFire (x : Pt) (t : ℝ) : ℝ :=
  |(jac (send a G t) (solid x)).det| * Real.exp (3 * x 0)

/-- Regular through the vertex. -/
def jacReg (x : Pt) (t : ℝ) : ℝ :=
  if t = x 0 then |(a.frame (x 0)).det| else
    jacFire a G x t / (t - x 0)^2

end Conic

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
