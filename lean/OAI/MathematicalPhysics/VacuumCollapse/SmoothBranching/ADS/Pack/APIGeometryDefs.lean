module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# Ray coordinates

In the centered chart, Minkowski rays not through infinity have the line

      x = n (s − t) − b,

where (s,x) uses units conjugate to `erg` (so (s,x) is twice
Diamond coordinates); `twTime` gives t, `twImpact` gives b.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Time of closest approach, for horizontal Z with nonzero first component.
The formula also applies to non-horizontal twistors, giving the symbol of
the time current divided by energy. -/
def twTime (Z : Zond) : K :=
  (tdir Z.1 ⬝ᵥ Z.2) / erg Z.1

/-- Impact displacement (negative of closest position). -/
def twImpact (Z : Zond) : Fin 3 → K :=
  fun i => (bdir i Z.1 ⬝ᵥ Z.2) / erg Z.1

/-- Horizontal twistor with `twTime`, `twImpact` the specified values,
when z ≠ 0 and b is perpendicular to the direction. -/
def twAim (z : Sp) (t : K) (b : Fin 3 → K) : Zond :=
  (z, (1/2 : K) • (t • z + spSigma b z))

/-- Return from the wall diamond to the centered chart at time q. -/
def twUnmove (q : K) : Zond → Zond :=
  twRot (-q) ∘ twCenter

/-- Translation by (t,−b) in Minkowski coordinates (units as above).
The Hermitian quadratic form is written using real dot product. -/
def rchirp (t : K) (b : Fin 3 → K) (a : Rad) : Rad :=
  fun z => KC.phase (t * erg z + (z ⬝ᵥ spSigma b z) / 4) • a z

open KSpin Matrix

/-- Complex-linear transformation of spinors. -/
def spMat (m : CMat 2) (z : Sp) : Sp :=
  asReal (m *ᵥ asSpin z)

/-- Active Lorentz transformation. Use with m in SL₂; also allows a
unit determinant phase, useful for turning the helicity components. -/
def rlor (m : CMat 2) (a : Rad) : Rad :=
  a ∘ spMat (m⁻¹)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
