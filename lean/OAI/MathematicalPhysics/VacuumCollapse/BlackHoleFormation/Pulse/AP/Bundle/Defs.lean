module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinMoreDefs

/-!
# Ordinary differential forms on the spin bundle

With angular scale set to one, AP rows are horizontal 1-forms on
the spin bundle (our open set of AP points with nonzero angular
component); spin fields are sections of associated line bundles.
Here we write everything out in ordinary forms on the full bundle.
This is particularly useful for pulling back the equations along
sections or by changes of gauge.

For example the tracefree 2-by-2 complex matrix connection has first
row given by `(af,bf)`, where `af` includes the vertical connection term.
`Flat` gives the form version of vanishing AP curvature *residual*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Exterior differential of a 1-form. -/
def extD (A : E → E →L[ℝ] F) (p d e : E) : F :=
  fderiv ℝ A p d e - fderiv ℝ A p e d

def pull (f : E → F) (A : F → F →L[ℝ] G) (p : E) : E →L[ℝ] G :=
  (A (f p)).comp (fderiv ℝ f p)

/-- Wedge product. -/
def ww (A B : E →L[ℝ] ℂ) (d e : E) : ℂ :=
  A d * B e - A e * B d

def cc (A : E →L[ℝ] ℂ) : E →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp A

abbrev Form := Pt →L[ℝ] ℂ

def ζ (p : Pt) : Form :=
  (zForm p.u).comp (.snd _ _ _)

def omega (p : Pt) : Form :=
  (aForm p.u).comp (.snd _ _ _)

def dvf : Form := Complex.ofRealCLM.comp
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst _ _ _))
def dwf : Form := Complex.ofRealCLM.comp
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst _ _ _))

/-- Representation of a tangent in AP component conventions.
Vertical vectors have zero representation. -/
def line (p d : Pt) : Row :=
  quad d.v (ζ p d) (conj (ζ p d)) d.w

/-- The form corresponding to a row; evaluates by pairing with `line`. -/
def form (p : Pt) (r : Row) : Form :=
  r 0 • dvf + r 1 • ζ p + r 2 • cc (ζ p) + r 3 • dwf

/-- Conversely, components of a form restricted to the horizontal frame. -/
def readRow (p : Pt) (A : Form) : Row :=
  let z := A (0, horiz p.u)
  let z' := I * A (0, I • horiz p.u)
  quad (A dv) ((z - z') / Real.sqrt 2) ((z + z') / Real.sqrt 2) (A dw)

def vertical (p : Pt) (c : ℂ) : Pt := (0, c • p.u)

def pair₂ (f : Fin 4 → Fin 4 → ℂ) (d e : Row) : ℂ :=
  pair (fun i => pair (f i) e) d

variable (l : Pt → ℝ) (s : Pt → State)

def af (p : Pt) : Form := form p (s p).a + omega p
def bf (p : Pt) : Form := form p (s p).b
def cf (p : Pt) : Form := form p (s p).c

def yf (p : Pt) : Form := form p (y (l p))
def tf (p : Pt) : Form := form p (s p).t
def qf (p : Pt) : Form := form p (s p).q

def zf (p : Pt) : Form := form p ((s p).z p.w)
def xf (p : Pt) : Form := form p ((s p).x p.w)

/-- Curvature two-forms. -/
def chi (p : Pt) (j : ℕ) (d e : Pt) : ℂ :=
  (s p).ψ j * ww (yf l p) (zf s p) d e +
  (s p).ψ (j + 1) * (ww (yf l p) (xf s p) d e - ww (zf s p) (cc (zf s p)) d e) +
  (s p).ψ (j + 2) * ww (cc (zf s p)) (xf s p) d e

/-- AP curvature equations in ordinary differential forms, on a tangent pair.
Each component equation reads `exterior derivative + wedges = source`. -/
structure Flat (p d e : Pt) : Prop where
  a : extD (af s) p d e + ww (bf s p) (cf s p) d e = -p.w * chi l s p 1 d e
  b : extD (bf s) p d e + 2 * ww (af s p) (bf s p) d e = -((p.w : ℂ) ^ 2) * chi l s p 2 d e
  c : extD (cf s) p d e - 2 * ww (af s p) (cf s p) d e = chi l s p 0 d e
  y : extD (yf l) p d e + ww (af s p + cc (af s p)) (yf l p) d e +
    ww (bf s p) (cc (tf s p)) d e + ww (cc (bf s p)) (tf s p) d e = 0
  t : extD (tf s) p d e + ww (af s p - cc (af s p)) (tf s p) d e +
    ww (bf s p) (qf s p) d e + ww (cc (cf s p)) (yf l p) d e = -p.w * chi l s p 2 d e
  q : extD (qf s) p d e - ww (af s p + cc (af s p)) (qf s p) d e +
    ww (cf s p) (tf s p) d e + ww (cc (cf s p)) (cc (tf s p)) d e =
    chi l s p 1 d e + conj (chi l s p 1 d e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle
