module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.RingCompare
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.GlassCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.SceneExpansion
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneButtons
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.ProbeBuild

/-!
Affine part of the ambient recovery theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

variable {E : Display l}

namespace Scene

variable (S : Scene D C) (T : Scene E C) [IsSite D] [IsSite E]
variable {X Y Z : D.Test} {A B : C} {P Q U V : Aff k}

/-- Affine comparison over the field relabeling e. -/
abbrev Comparison (e : Retag k l) := S.aff ≅ e.functor ⋙ T.aff

variable [HasBinaryProducts C]
variable [IsAlgClosed k] [CharZero k] [IsAlgClosed l] [CharZero l]

lemma glass : Glass S.aff where
  ff := S.ff
  prod := S.aff_prod
  tight U := S.tight (S.low U)
  button := S.button
  peel := S.peel (probe k)
  refineRoof := S.refineRoof (probe k)
  envelope := S.envelope

/-- The essential full subcategory of affines has an intrinsic definition. -/
theorem affine (A : C) : S.aff.essImage A ↔ Recognized A :=
  S.glass.see (probe k) A

/-- Two realizations in the same category give the same affine embedding
up to relabeling. The fppf topology is unchanged: Retag preserves
basic covers in both directions by definition. -/
theorem compare : ∃ e, Nonempty (S.Comparison T e) :=
  S.glass.compare T.glass (probe k) (probe l)

omit [IsSite D] [IsAlgClosed k] in
theorem compare_unique : Subsingleton (Σ e, S.Comparison T e) :=
  T.glass.compare_unique

/-- A structural ring map exists. There is at most one and it is an
isomorphism intertwining affine coordinates. -/
theorem ring_comparison : Nonempty (S.OMap T) := by
  obtain ⟨_,⟨s⟩⟩ := S.compare T
  obtain ⟨c,-⟩ := ring_of_compare s
  exact ⟨c⟩

theorem ring_unique : Subsingleton (S.OMap T) :=
  OMap.unique (Classical.choice (T.ring_comparison S))

variable {S T}

theorem OMap.bijective (c : S.OMap T) (A) : Bijective (c.app A) := by
  obtain ⟨d⟩ := T.ring_comparison S
  exact bijective_iff_has_inverse.mpr ⟨d.app A,c.pair d,d.pair c⟩

theorem OMap.compatible (c : S.OMap T) {e} (s : S.Comparison T e)
    (u : A ⟶ S.aff.obj Q) (x : Q.unop) :
    c.app A (S.sendFunc u x) =
      T.sendFunc (Q := e.obj Q) (u ≫ s.hom.app Q) x := by
  obtain ⟨d,h⟩ := ring_of_compare s
  rw [(S.ring_unique T).allEq c d]
  exact h u x

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
