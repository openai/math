module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Time

/-!
# Site translation and frequency variation

Vocabulary supplement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

section
variable {A : Type} [Field A] [Algebra K A]

/-- Pullback as a metric field by the site translation. -/
def Plane.siteF (p : Plane) (y : K) (f : K4 → Matrix (Fin 4) (Fin 4) A)
    (X : K4) : Matrix (Fin 4) (Fin 4) A :=
  let J := (Cal.Jac (p.site y) X).map (algebraMap K A)
  Jᵀ * f (p.site y X) * J

/-- Pullback as a contravariant density (Jacobian determinant one). -/
def Plane.siteDen (p : Plane) (y : K) (f : K4 → Matrix (Fin 4) (Fin 4) A)
    (X : K4) : Matrix (Fin 4) (Fin 4) A :=
  let B := ((Cal.Jac (p.site y) X)⁻¹).map (algebraMap K A)
  B * f (p.site y X) * Bᵀ

end

def Rest.site (G : Rest) (p : Plane) (y : K) : Rest :=
  ⟨G.lam, p.siteF y G.g⟩

/-- Strike: partial derivative of the Jacobi operator with respect
to temporal frequency; a commutator with multiplication by `it`. -/
def Rest.strike (G : Rest) (t : K4 → K) (X : MF) : MF :=
  let iT (f : MF) : MF := fun x => (KC.I * (t x : KC)) • f x
  G.L (iT X) - iT (G.L X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
