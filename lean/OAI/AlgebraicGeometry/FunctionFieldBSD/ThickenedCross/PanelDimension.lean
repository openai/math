module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel

public section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

private lemma strict_iff {X Y : Scheme.{0}} (f : X ⟶ Y) [IsPreimmersion f] {x y : X} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, Scheme.le_iff_specializes,
    f.isEmbedding.isInducing.specializes_iff]

lemma dim_le_D (n : ℕ) : Order.krullDim (P.D n) ≤ 1 := by
  choose g e using show ∀ x : P.D n, ∃ y, P.ι 1 y = P.ι n x from
    fun x => ((P.F.reg_x.thick 1).mem_range_iff _).mpr (by simpa using P.F.nonunit_D x)
  refine le_trans (Order.krullDim_le_of_strictMono g ?_) P.surface.dim_D.le
  intro x y h
  rwa [← strict_iff (P.ι 1), e, e, strict_iff]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
