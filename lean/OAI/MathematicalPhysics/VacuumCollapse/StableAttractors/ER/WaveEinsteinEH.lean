module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Einstein–Hilbert first and second variation currents

Sign of Lagrangian: negative scalar curvature times volume density,
so the variation pairs with Einstein on covariant metric variations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

namespace Raw

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def deltaGamma (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R)) :
    Four (Ten R) :=
  gamma u dh - gamma (raiseBoth u h) p

/-- Boundary flux field so that first variation minus interior term
is divergence of density times flux. -/
def ehFlux (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R)) : Four R :=
  let A := deltaGamma u p h dh
  mv u (fun i => ∑ j, unpack (A j) j i) - (fun i => tr u (A i))

/-- Vary the densitized flux (with second argument k fixed),
then remove the density factor again. -/
def ehFluxVariation (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) : Four R :=
  (half * tr u h) • ehFlux u p k dk +
    getVar (ehFlux (withU u h) (fun i => withVar (p i) (dh i))
      (withVar k 0) (fun i => withVar (dk i) 0))

/-- Second variation flux, antisymmetric. -/
def ehCurrent (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) : Four R :=
  ehFluxVariation u p h dh k dk - ehFluxVariation u p k dk h dh

/-- In rescaled variables; multiplying by square-scale and
rescaled volume density thus gives the physical densitized current. -/
def physCurrent (g u : Ten R) (p : Four (Ten R)) (z : Four R)
    (h : Ten R) (dh : Four (Ten R)) (k : Ten R) (dk : Four (Ten R)) : Four R :=
  ehCurrent u (physD g p z) h (physD h dh z) k (physD k dk z)

end Raw

def currentPhys (ell : ScalF) (g h k : TenF) (x : X 4) : X 4 :=
  Raw.physCurrent (g x) (invTen (g x)) (grad4 g x) (grad4 ell x)
    (h x) (grad4 h x) (k x) (grad4 k x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
