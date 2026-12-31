module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Module.Basic

/-!
# Pole-budget geometries for spectral extension
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

abbrev Plain (ι : Type) := ι → ℝ × ℝ

/-- A space of transverse costs C has, for each axis,
the linear functional giving width.
We ask that plain costs (pairs of reals for each axis) can be mapped
into C in a linear, width-preserving way. -/
structure Frame (ι C : Type) [AddCommGroup C] [PartialOrder C] [Module ℝ C] where
  width : ι → C →ₗ[ℝ] ℝ
  width_mono : ∀ i, Monotone (width i)
  j : Plain ι →ₗ[ℝ] C
  mono : Monotone j
  width_j : ∀ i q, width i (j q) = (q i).1 + (q i).2

variable {ι C : Type} [AddCommGroup C] [PartialOrder C] [Module ℝ C]

@[expose] def Frame.vol [Fintype ι] (F : Frame ι C) (p : C) :=
  ∏ i, max (F.width i p) 0

@[expose] def Frame.plain (ι : Type) : Frame ι (Plain ι) where
  width i := (LinearMap.fst .. + LinearMap.snd ..) ∘ₗ LinearMap.proj i
  width_mono i := fun _ _ h => add_le_add (h i).1 (h i).2
  j := .id
  mono := monotone_id
  width_j _ _ := rfl

@[simp] theorem Frame.plain_j (x : Plain ι) : (plain ι).j x = x := rfl
@[simp] theorem Frame.plain_width (x : Plain ι) (i : ι) :
    (plain ι).width i x = (x i).1 + (x i).2 := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
