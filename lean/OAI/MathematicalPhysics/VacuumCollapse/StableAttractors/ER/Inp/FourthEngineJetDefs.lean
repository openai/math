module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Regular expressions and Hessians for the reduced equation

Local, real jet calculus, in preparation for second-hit estimates in
EHits and EEngine. The spacetime-jet variables are all independent here.
`Regular f` gives a short way to specify which pointwise operations
are permitted in computing even complicated lower-order terms or their
derivatives. It's a predicate on actual functions of the jet, not a
specification of a particular formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- The determinant of the metric of a jet. -/
def detG (j : Inp ℝ) : ℝ :=
  Mat.det (unpack j.g)

def uTime (j : Inp ℝ) : ℝ :=
  unpack j.u 0 0

/-- Where expressions are evaluated. No signature requirement. -/
def Good (j : Inp ℝ) : Prop :=
  detG j ≠ 0 ∧ uTime j ≠ 0

/-- Regular scalar expressions on good jets. Inverses allowed only of the
two specified denominators.

In the inverse constructor we also ask for regularity of the expression
being inverted; in particular one first proves regularity of `detG`
(a polynomial) and then of `uTime` (uses the det inverse). This way
proofs by induction don't need to re-do polynomial calculations at an
inverse step. -/
inductive Regular : (Inp ℝ → ℝ) → Prop
  | const (c : ℝ) : Regular (fun _ => c)
  | slot (i : IdI) : Regular (fun j => j i)
  | add {f g} : Regular f → Regular g → Regular (fun j => f j + g j)
  | mul {f g} : Regular f → Regular g → Regular (fun j => f j * g j)
  | inv {f} : Regular f → (f = detG ∨ f = uTime) → Regular (fun j => (f j)⁻¹)
  | congr {f g} : Regular f → (∀ j, Good j → f j = g j) → Regular g

/-- Reduced equation (acceleration residual) as a function of the jet. -/
def localF (j : Inp ℝ) : Ten ℝ :=
  j.F j.u j.r

def localC (j : Inp ℝ) : X 4 :=
  j.C j.u

def localEin (j : Inp ℝ) : Ten ℝ :=
  j.ein j.u

/-- Local Hessian for F. -/
def hessF (j : Inp ℝ) : Inp ℝ →L[ℝ] Inp ℝ →L[ℝ] Ten ℝ :=
  fderiv ℝ (fderiv ℝ localF) j

/-- Local Hessian for C. -/
def hessC (j : Inp ℝ) : Inp ℝ →L[ℝ] Inp ℝ →L[ℝ] X 4 :=
  fderiv ℝ (fderiv ℝ localC) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp
