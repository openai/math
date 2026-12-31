module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Op
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Finite symbolic expansion terms

Defined recursively by adding one contracted pair. This avoids fixing multi-index
conventions, and supports inductive estimates with anisotropic gains and refined rates on
the first few derivatives.

Work with ambient derivatives, including on the torus (symbols on the cover).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial derivative ∂x. -/
def dx (i : Fin d) (a : Symb d E) : Symb d E := pd (.inl i) a
/-- Vertical (frequency) derivative ∂ξ. -/
def dv (i : Fin d) (a : Symb d E) : Symb d E := pd (.inr i) a

/-- Order n term of the change-of-quantization formula. -/
def rebaseTerm [SMul ℂ E] (s : ℝ) : ℕ → Symb d E → Symb d E
  | 0, a => a
  | n + 1, a =>
    (-Complex.I * s / (n + 1 : ℂ)) • ∑ i, rebaseTerm s n (dv i (dx i a))

/-- Order n term of the product formula. Applicable also to rectangular matrix products.
For Weyl quantization (`τ=1/2`), n=1 gives `(-I/2) {a,b}`, with Poisson bracket
`{a,b} = ∑ i, (∂ξᵢ a ∂xᵢ b - ∂xᵢ a ∂ξᵢ b)` (ordered products for matrices). -/
def compTerm [AddCommGroup G] [SMul ℂ G] [HMul E F G] (τ : ℝ) :
    ℕ → Symb d E → Symb d F → Symb d G
  | 0, a, b => fun z => a z * b z
  | n + 1, a, b =>
    (-Complex.I / (n + 1 : ℂ)) •
      ((1 - τ : ℂ) • (∑ i, compTerm τ n (dv i a) (dx i b)) -
       (τ : ℂ) • ∑ i, compTerm τ n (dx i a) (dv i b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
