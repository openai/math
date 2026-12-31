module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber

/-!
# Retarded homotopy data

For the Action (ADS `xlocal`) gauges. Background algebra-valued de Rham homotopy
(`ha`, flat Cartan connection) and high projected homotopy (`hc`, with curvature
remainder `rc`). Degree subscript on these operators is the form-degree of the
**input**. There are auxiliary retarded operators for recovering algebra-valued
one-forms from gradient-graph data (`lr`).

On physical fields the retarded operators are real linear. They are intended in
particular on slabs with data smooth up to the wall on both sides
(see `Caps.Hom.PW`). They also have complex cylinder matrix versions.
Cylinder `laOp` is not required retarded.

Also here: wedge and contraction matrices used in the principal symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE Action
open scoped FastInstances FastInstances.Normed

/-! ## Operators -/

/-- Operator type on physical fields. -/
abbrev PhysicalOp (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (ESU → E) →ₗ[ℝ] (ESU → F)

set_option genSizeOf false in
set_option genInjectivity false in
/-- A choice of retarded gauge operators and related data. -/
class Primitive where
  -- physical
  ha₁ : PhysicalOp (Frm TAlg) TAlg
  ha₂ : PhysicalOp (Two TAlg) (Frm TAlg)
  ha₃ : PhysicalOp (Tri TAlg) (Two TAlg)
  hc₁ : PhysicalOp (Frm LorAlg) LorAlg
  hc₂ : PhysicalOp (Two LorAlg) (Frm LorAlg)
  hc₃ : PhysicalOp (Tri LorAlg) (Two LorAlg)
  /-- `d₀ hc₁ + hc₂ d₀ = 1 + rc₁`. -/
  rc₁ : PhysicalOp (Frm LorAlg) (Frm LorAlg)
  /-- `d₀ hc₂ + hc₃ d₀ = 1 + rc₂`. -/
  rc₂ : PhysicalOp (Two LorAlg) (Two LorAlg)
  /-- `lrGrad connGrad + lrVal = 1`. -/
  lrGrad : PhysicalOp (Frm (Frm TAlg)) (Frm TAlg)
  lrVal : PhysicalOp (Frm TAlg) (Frm TAlg)
  -- cylinder (`Ix.one` also used for three-forms)
  ha₁Op [Period] : COp Ix.a Ix.Alg
  ha₂Op [Period] : COp Ix.b Ix.a
  ha₃Op [Period] : COp Ix.a Ix.b
  hc₁Op [Period] : COp Ix.c Ix.Lor
  hc₂Op [Period] : COp Ix.F Ix.c
  hc₃Op [Period] : COp Ix.c Ix.F
  rc₁Op [Period] : COp Ix.c Ix.c
  rc₂Op [Period] : COp Ix.F Ix.F
  lrGradOp [Period] : COp (Ix.one Ix.a) Ix.a
  lrValOp [Period] : COp Ix.a Ix.a
  /-- Inverse to `ha₁` on the covariantly closed subspace. -/
  laOp [Period] : COp Ix.Alg Ix.a
  /-- Leading symbol datum h(q, ζ); a complex vector in frame components.
  The principal homotopy symbols are −i times contraction by h.
  Here ζ is frame covector (−τ, ξ). -/
  primitiveSym : S3 → V 4 → (Fin 4 → ℂ)

export Primitive (ha₁ ha₂ ha₃ hc₁ hc₂ hc₃ rc₁ rc₂ lrGrad lrVal
  ha₁Op ha₂Op ha₃Op hc₁Op hc₂Op hc₃Op rc₁Op rc₂Op lrGradOp lrValOp laOp primitiveSym)

/-! ## Matrices

Degree subscript is input form-degree. Complex linear, no conjugation.
Index `I` for the coefficient module. Three-forms also use `Ix.one` for indexing
(stored as 123,032,013,021; see `CEFE.Tri`).
-/

open Micro
variable {I : Type}

/-- Pair of frame indices and coefficient index. -/
def twoLabel : Ix.two I → Fin 4 × Fin 4 × I
  | .inl (j, i) => (0, j.succ, i)
  | .inr (j, i) => (row3 2 3 1 j, row3 3 1 2 j, i)

def wedge₀ (h : Fin 4 → ℂ) : Matrix (Ix.one I) I ℂ :=
  Matrix.of fun j i => h j.1 * unit i j.2

def wedge₁ (h : Fin 4 → ℂ) : Matrix (Ix.two I) (Ix.one I) ℂ :=
  Matrix.of fun j i =>
    let (a, b, k) := twoLabel j
    h a * unit i (b, k) - h b * unit i (a, k)

def wedge₂ (h : Fin 4 → ℂ) : Matrix (Ix.one I) (Ix.two I) ℂ :=
  Matrix.of fun j i => -wedge₁ h (Sum.swap i) j

def icon₁ (h : Fin 4 → ℂ) : Matrix I (Ix.one I) ℂ :=
  (wedge₀ h).transpose

def icon₂ (h : Fin 4 → ℂ) : Matrix (Ix.one I) (Ix.two I) ℂ :=
  (wedge₁ h).transpose

def icon₃ (h : Fin 4 → ℂ) : Matrix (Ix.two I) (Ix.one I) ℂ :=
  (wedge₂ h).transpose

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
