module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.NNReal.Defs

/-!
# Dressed baths

Vertical score list at finite stage, for the old calls. The colors scale slope flags
(ignored in local pricing).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

/-- Tensor expression, underlying a vertical bath. -/
inductive Fold (V : Type)
  | one
  | leaf (x : V)
  | pair (f g : Fold V)

/-- Coloring data. -/
abbrev Fold.Palette {V : Type} : Fold V → Type :=
  Fold.rec Unit (fun _ => ℝ≥0) (fun _ _ => Prod)

abbrev Fold.eval {V : Type} (u : V) (p : V → V → V) : Fold V → V :=
  Fold.rec u (fun x => x) (fun _ _ => p)

/-- Vertical list with colors. -/
structure Dress (V : Type) where
  shape : Fold V
  color : shape.Palette

namespace Dress

variable {V : Type}

abbrev one : Dress V := ⟨.one, ()⟩
abbrev leaf (X : V) (c : ℝ≥0) : Dress V := ⟨.leaf X, c⟩
abbrev pair (f g : Dress V) : Dress V := ⟨.pair f.1 g.1, f.2, g.2⟩

abbrev obj {C : Ac.{0}} [Tensor C] (f : Dress C) : C :=
  f.shape.eval (tUnit C) tObj

universe u

@[elab_as_elim]
abbrev ind {motive : Dress V → Sort u}
    (one : motive one) (leaf : ∀ X c, motive (leaf X c))
    (pair : ∀ f g, motive f → motive g → motive (pair f g)) (d : Dress V) :
    motive d :=
  Fold.rec (motive := fun s => (c : s.Palette) → motive ⟨s,c⟩)
    (fun _ => one) leaf (fun _ _ f g c => pair _ _ (f c.1) (g c.2)) d.shape d.color

end Dress

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
