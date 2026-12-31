module

public import OAI.NumberTheory.Langlands.LocalCore
public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.Length.ProfileDefs

/-!
# Tail products on local torsion

Axioms satisfied by the right-exact product at a central place, length theory
being given by `LocalCore`. Width d has a tensor unit (coherent in d). We include
negative widths as elsewhere; the only objects in such a width are zero.

The prefix product and its comparison map are in `WindowTensor`; for formal generic
tensor constructions they aren't needed.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

/-- A width-compatible tensor on local windows. -/
class TailTensor (C : Ac) [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] where
  rightExact (X : C) : (tLeft X).RightExact
  tau_tensor (t : ℝ) (X Y : C) : tau t (X ⊗ₒ Y) = X ◁ₐ tau t Y
  profile_tensor (e : Eval C) (X Y : C) (t : ℝ) :
    (evlen e).profile (X ⊗ₒ Y) t = (evlen e).profile X t * (evlen e).profile Y t
  /-- Virtual unit. -/
  unit : FB C
  evlen_unit (e : Eval C) : evlen e (win 1 unit) = 1
  /-- Quotient to a given width. -/
  winTail (d : ℝ) (X : C) : Mor X (X ⊗ₒ win d unit)
  winTail_epi (d : ℝ) (X : C) : (winTail d X).Epic
  winTail_exact (d : ℝ) (X : C) : ExactA (tau d X) (winTail d X)
  winTail_nat (d : ℝ) {X Y : C} (f : Mor X Y) :
    f ≫ₐ winTail d Y = winTail d X ≫ₐ f ▷ₐ win d unit
  winTail_triangle (d : ℝ) (X Y : C) :
    winTail d X ▷ₐ Y ≫ₐ (tAssoc X (win d unit) Y).hom =
    X ◁ₐ (winTail d Y ≫ₐ (tBraid Y (win d unit)).hom)
  winTail_down {d d' : ℝ} (h : d ≤ d') (X : C) :
    winTail d' X ≫ₐ X ◁ₐ down unit h = winTail d X

export TailTensor (tau_tensor profile_tensor winTail winTail_epi winTail_exact winTail_nat
  winTail_triangle winTail_down)

/-- Virtual unit. -/
abbrev winUnit (C : Ac) [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C] : FB C := TailTensor.unit

end OAI.CategoryTheory.Langlands
