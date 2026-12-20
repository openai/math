module

public import OAI.NumberTheory.BSD.AG.FMat.Gram
public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Gram evaluation on widths

For use in the BSD rank proof.
-/

public section
noncomputable section
open scoped InnerProductSpace

namespace OAI.NumberTheory.BSD

@[simp] lemma dotV_row {V : Type*} [AddCommMonoid V] [Module ℝ V] (v : Axis → V) (i : Axis) :
    dotV v i.row = v i := by
  simp [Axis.row]

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma gram_pullW (v : Axis → V) {A : Width} (hA : RealMatrix A) (W : Width) :
    gram v (pullW A W) = gram (fun i => dotV v (A.rf i)) W :=
  gram_adj_mul v hA W

lemma gram_pullW_graph (v : Axis → V) (f : Axis → Axis)
    {J : Scope} {W : Width} (hW : W.In J) :
    gram v (pullW (graphW J f) W) = gram (v ∘ f) W :=
  gram_graph v f hW

lemma gram_crossW (v : Axis → V) {x y : MarkRow}
    (hx : ∀ i, (x i).im = 0) (hy : ∀ i, (y i).im = 0) :
    gram v (crossW x y) = 2 * ⟪dotV v x, dotV v y⟫_ℝ := by
  have hxy (i : Axis) : ((x + y) i).im = 0 := by simp [hx, hy]
  rw [crossW, map_sub, map_sub, gram_outer v hxy, gram_outer v hx, gram_outer v hy,
    map_add, norm_add_sq_real]
  ring

private lemma row_real_aux (i j : Axis) : (i.row j).im = 0 := by
  rw [Axis.row, Finsupp.single_apply]
  split <;> simp

@[simp] lemma gram_crossW_row (v : Axis → V) (i j : Axis) :
    gram v (crossW i.row j.row) = 2 * ⟪v i, v j⟫_ℝ := by
  rw [gram_crossW v (row_real_aux i) (row_real_aux j), dotV_row, dotV_row]

@[simp] lemma gram_outer_row (v : Axis → V) (i : Axis) :
    gram v (FMat.outer i.row) = ‖v i‖ ^ 2 := by
  rw [gram_outer v (row_real_aux i), dotV_row]

end OAI.NumberTheory.BSD
