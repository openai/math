module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Differential ring geometry: definitions

Alongside the real-domain definitions, used in statements,
we develop the identities of differential geometry on arbitrary commutative
ℚ-algebras with commuting derivations. This avoids reproving them e.g. for
complex phases or nilpotent perturbations.

`Diff` is intentionally lightweight: it defines the main operations,
including linearized ones, from just a family of partials. See `Curv`
for conventions (`christ` upper index first, ∇ derivative index first,
`riem` all down with last pair from commutator, etc.). Here always
supply the inverse metric separately: e.g., `D.ric g gi`, or `trace gi`
(no `g` needed for a pure contraction).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Commuting partial derivatives on an algebra. -/
structure Diff (ι R : Type) [CommRing R] where
  D : ι → R → R
  add : ∀ i a b, D i (a + b) = D i a + D i b
  mul : ∀ i a b, D i (a * b) = D i a * b + a * D i b
  swap : ∀ i j a, D i (D j a) = D j (D i a)

namespace Diff

variable {ι R : Type} [CommRing R]

instance : CoeFun (Diff ι R) (fun _ => ι → R → R) := ⟨Diff.D⟩

variable (D : Diff ι R)

def Symm (g : ι → ι → R) : Prop := ∀ i j, g i j = g j i

variable [Fintype ι]

/-- Symmetric inverse pair representing a nondegenerate metric. -/
structure Pair [DecidableEq ι] (g gi : ι → ι → R) : Prop where
  symm : Symm g
  symm_inv : Symm gi
  mul : ∀ i j, ∑ k, g i k * gi k j = if i = j then 1 else 0

def curvature (Γ : ι → ι → ι → R) (a b i j : ι) : R :=
  D i (Γ a j b) - D j (Γ a i b) +
    ∑ c, (Γ a i c * Γ c j b - Γ a j c * Γ c i b)

def lie (V : ι → R) (g : ι → ι → R) (i j : ι) : R :=
  ∑ k, (V k * D k (g i j) + D i (V k) * g k j + D j (V k) * g i k)

def trace (gi h : ι → ι → R) : R :=
  ∑ i, ∑ j, gi i j * h i j

/-- Variation of inverse metric. -/
def dInv (gi h : ι → ι → R) (i j : ι) : R :=
  - ∑ a, ∑ b, gi i a * h a b * gi b j

variable [Algebra ℚ R]

def christ (g gi : ι → ι → R) (k i j : ι) : R :=
  ∑ l, gi k l * (D i (g j l) + D j (g i l) - D l (g i j)) * algebraMap ℚ R (1/2)

def riem (g gi : ι → ι → R) (a b i j : ι) : R :=
  ∑ c, g a c * D.curvature (D.christ g gi) c b i j

def ric (g gi : ι → ι → R) (i j : ι) : R :=
  ∑ k, D.curvature (D.christ g gi) k i k j

def scal (g gi : ι → ι → R) : R :=
  trace gi (D.ric g gi)

def ein (g gi : ι → ι → R) (i j : ι) : R :=
  D.ric g gi i j - D.scal g gi * algebraMap ℚ R (1/2) * g i j

def nablaV (g gi : ι → ι → R) (V : ι → R) (i j : ι) : R :=
  D i (V j) + ∑ k, D.christ g gi j i k * V k

def nabla1 (g gi : ι → ι → R) (ω : ι → R) (i j : ι) : R :=
  D i (ω j) - ∑ k, D.christ g gi k i j * ω k

def nabla2 (g gi T : ι → ι → R) (i j k : ι) : R :=
  D i (T j k) - ∑ a, (D.christ g gi a i j * T a k + D.christ g gi a i k * T j a)

def div2 (g gi T : ι → ι → R) (k : ι) : R :=
  ∑ i, ∑ j, gi i j * D.nabla2 g gi T i j k

def nabla3 (g gi : ι → ι → R) (T : ι → ι → ι → R) (i j k l : ι) : R :=
  D i (T j k l) - ∑ a, (D.christ g gi a i j * T a k l +
    D.christ g gi a i k * T j a l + D.christ g gi a i l * T j k a)

def hess (g gi : ι → ι → R) (f : R) : ι → ι → R :=
  D.nabla1 g gi (fun i => D i f)

def box (g gi : ι → ι → R) (f : R) : R :=
  trace gi (D.hess g gi f)

/-- Tensor d'Alembertian. -/
def box2 (g gi T : ι → ι → R) (k l : ι) : R :=
  ∑ i, ∑ j, gi i j * D.nabla3 g gi (D.nabla2 g gi T) i j k l

/-! ## Linearization

Expressions from differentiating component formulas term-by-term.
Covariant equivalents proved separately.
-/

def dChrist (g gi h : ι → ι → R) (k i j : ι) : R :=
  D.christ h gi k i j + D.christ g (dInv gi h) k i j

def dCurvature (Γ H : ι → ι → ι → R) (a b i j : ι) : R :=
  D i (H a j b) - D j (H a i b) +
    ∑ c, (Γ a i c * H c j b + H a i c * Γ c j b -
      Γ a j c * H c i b - H a j c * Γ c i b)

def dRic (g gi h : ι → ι → R) (i j : ι) : R :=
  ∑ k, D.dCurvature (D.christ g gi) (D.dChrist g gi h) k i k j

def dScal (g gi h : ι → ι → R) : R :=
  trace (dInv gi h) (D.ric g gi) + trace gi (D.dRic g gi h)

def dEin (g gi h : ι → ι → R) (i j : ι) : R :=
  D.dRic g gi h i j - D.dScal g gi h * algebraMap ℚ R (1/2) * g i j -
    D.scal g gi * algebraMap ℚ R (1/2) * h i j

end Diff

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
