module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Coordinate differential geometry: definitions

All component fields are total functions of position in `X d`. In domains
with boundary derivatives are those of extensions (independent there when
the domain has dense interior and the extensions are sufficiently regular).
Sign and factor conventions: [V], A1.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

/-- Components of an array with three indices. -/
abbrev Arr3 (d : ℕ) := Fin d → Mat d

/-- Components of an array with four indices. -/
abbrev Arr4 (d : ℕ) := Fin d → Arr3 d

variable {d e : ℕ}

/-- Regular metric germ (arbitrary signature). -/
structure MetricAt (k : ℕ∞) (g : X d → Mat d) (x : X d) : Prop where
  reg : CAt k g x
  symm : ∀ᶠ y in 𝓝 x, (g y).Symm
  det : (g x).det ≠ 0

/-- Pullback of a covariant 2-tensor field. -/
def pullMetric (F : X d → X e) (g : X e → Mat e) (x : X d) : Mat d :=
  (g (F x)).pull (jac F x)

/-- Christoffel symbols; upper index first. -/
def christ (g : X d → Mat d) (x : X d) : Arr3 d :=
  fun k i j => ∑ l, (g x).inv k l *
    (pd i g x j l + pd j g x i l - pd l g x i j) / 2

/-- Curvature Rᵃ_bij of a connection; convention `[∇_i,∇_j]`. -/
def curvature (Γ : X d → Arr3 d) (x : X d) : Arr4 d :=
  fun a b i j =>
    pd i Γ x a j b - pd j Γ x a i b +
      ∑ c, (Γ x a i c * Γ x c j b - Γ x a j c * Γ x c i b)

/-- Riemann curvature tensor with all indices down; last pair from commutator. -/
def riem (g : X d → Mat d) (x : X d) : Arr4 d :=
  fun a b i j => ∑ c, g x a c * curvature (christ g) x c b i j

/-- Ricci tensor. -/
def ric (g : X d → Mat d) (x : X d) : Mat d :=
  fun i j => ∑ k, curvature (christ g) x k i k j

/-- Scalar curvature. -/
def scal (g : X d → Mat d) (x : X d) : ℝ :=
  (g x).trace (ric g x)

/-- Einstein tensor. -/
def ein (g : X d → Mat d) (x : X d) : Mat d :=
  ric g x - (scal g x / 2) • g x

/-- Contract two covariant 4-tensors against each other. -/
def Mat.pair4 (g : Mat d) (R S : Arr4 d) : ℝ :=
  ∑ a, ∑ b, ∑ i, ∑ j, g.inv a i * g.inv b j * g.pair (R a b) (S i j)

/-- Kretschmann scalar. -/
def kretsch (g : X d → Mat d) (x : X d) : ℝ :=
  (g x).pair4 (riem g x) (riem g x)

/-- Hessian. -/
def hess (g : X d → Mat d) (f : X d → ℝ) (x : X d) : Mat d :=
  fun i j => pd i (pd j f) x - ∑ k, christ g x k i j * pd k f x

/-- Wave operator (or Laplacian) on scalars. -/
def box (g : X d → Mat d) (f : X d → ℝ) (x : X d) : ℝ :=
  (g x).trace (hess g f x)

/-- Lie derivative of a covariant 2-tensor. -/
def lie (V : X d → X d) (g : X d → Mat d) (x : X d) : Mat d :=
  fun i j => ∑ k, (V x k * pd k g x i j +
    pd i V x k * g x k j + pd j V x k * g x i k)

/-- Covariant derivative of a vector field; derivative index first. -/
def nablaV (g : X d → Mat d) (V : X d → X d) (x : X d) : Mat d :=
  fun i j => pd i V x j + ∑ k, christ g x j i k * V x k

/-- Covariant derivative of a covector field; derivative index first. -/
def nabla1 (g : X d → Mat d) (ω : X d → X d) (x : X d) : Mat d :=
  fun i j => pd i ω x j - ∑ k, christ g x k i j * ω x k

/-- Covariant derivative of a covariant 2-tensor; derivative index first. -/
def nabla2 (g T : X d → Mat d) (x : X d) : Arr3 d :=
  fun i j k => pd i T x j k -
    ∑ a, (christ g x a i j * T x a k + christ g x a i k * T x j a)

/-- Divergence of a covariant 2-tensor. -/
def div2 (g T : X d → Mat d) (x : X d) : X d :=
  fun k => ∑ i, ∑ j, (g x).inv i j * nabla2 g T x i j k

/-- Second fundamental form of an immersion against normal `n`.
Sign convention: tangential restriction of half the Lie derivative
of `g` along the normal field. -/
def second (F : X d → X e) (g : X e → Mat e) (x : X d) (n : X e) : Mat d :=
  fun i j => -(g (F x)).bil n
    (fun a => pd i (pd j F) x a + (christ g (F x) a).bil (pd i F x) (pd j F x))

/-- Hamiltonian constraint left-hand side. -/
def hamilton (h k : X d → Mat d) (x : X d) : ℝ :=
  scal h x + ((h x).trace (k x)) ^ 2 - (h x).pair (k x) (k x)

/-- Momentum constraint left-hand side. -/
def momentum (h k : X d → Mat d) (x : X d) : X d :=
  div2 h (fun y => k y - ((h y).trace (k y)) • h y) x

/-- Vacuum constraint equations only; symmetry, positivity and
regularity not included. -/
def ConstraintsAt (Λ : ℝ) (h k : X d → Mat d) (x : X d) : Prop :=
  hamilton h k x = 2 * Λ ∧ momentum h k x = 0

/-- Initial fields `(h,k)` before imposing constraints or regularity. -/
abbrev CData (P : Type) := (P → Mat 3) × (P → Mat 3)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
