module

public import OAI.Geometry.Langlands.EF.TemplateAPI
public import OAI.NumberTheory.Langlands.Tensor.Semiring

/-!
Input spectral coverage of graph length comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

open NumberTheory.Langlands.Tensor

def pegsFormat {V E : Type} [Finite E] (p : E → Bool → V) (x : E → ℕ) :
    Format V (Pegs x) :=
  .pi fun e => .pi fun b => .single (p e b)

def cable {V E : Type} [Finite E] (p : E → Bool → V) (x : E → ℕ) : Test V ℚ :=
  Test.mk (pegsFormat p x) (fun z => (wireId z : ℚ))

def CoverPrinciple (Has : (X : Type) → (X → X → ℝ) → Prop)
    (R : (V : Type) → Test V ℚ → Test V ℚ → Prop) : Prop :=
  ∀ {V D S I : Type} [Finite V] [Nonempty V] [Finite D] [Finite S] [Finite I] [Nonempty I]
    (p : D → Bool → V) (q : S → Bool → V)
    (x : D → ℕ) (y : I → S → ℕ), LengthTest p q Has x y →
    R V (cable p x) (∑ᶠ i, cable q (y i))

end OAI.Geometry.Langlands.EF.Template
