module

public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Closed concave functions and Moreau envelopes

Optimization in CAT(0) spaces in the sign convention of Paper 9
(larger degree preferred). Real-valued on an explicit domain. We
call two presentations equivalent if they have the same superlevels;
see `Concave.Same`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A proper closed concave function. Values outside `dom` are irrelevant:
there the function is understood as $-\infty$. -/
structure Concave (X : Type*) [PseudoMetricSpace X] where
  dom : Set X
  val : X → ℝ
  nonempty : dom.Nonempty
  concave : GeoConcaveOn dom val
  isClosed (a : ℝ) : IsClosed {x | x ∈ dom ∧ a ≤ val x}

namespace Concave

variable {X : Type*} [PseudoMetricSpace X]

instance : CoeFun (Concave X) (fun _ => X → ℝ) := ⟨val⟩

attribute [coe] Concave.val

variable (f : Concave X)

/-- Partial function equality. -/
def Same (g : Concave X) : Prop := f.dom = g.dom ∧ Set.EqOn f g f.dom

/-- Ascending slope bounded by a real number. -/
structure SlopeLe (x : X) (s : ℝ) : Prop where
  mem : x ∈ f.dom
  nonneg : 0 ≤ s
  le : ∀ ⦃y⦄, y ∈ f.dom → f y - f x ≤ s * dist x y

/-- Finite ascending slope. -/
def Regular (x : X) : Prop := ∃ s, f.SlopeLe x s

/-- Moreau envelope (at positive time). -/
def M (t : ℝ) (x : X) : ℝ :=
  sSup ((fun y => f y - dist x y ^ 2 / (2 * t)) '' f.dom)

/-- Proximal output (at positive time in a complete CAT(0) space). -/
def prox (t : ℝ) (x : X) : X :=
  letI : Nonempty X := ⟨x⟩
  Classical.epsilon fun y => y ∈ f.dom ∧ f.M t x = f y - dist x y ^ 2 / (2 * t)

end Concave
end OAI.NumberTheory.Langlands
