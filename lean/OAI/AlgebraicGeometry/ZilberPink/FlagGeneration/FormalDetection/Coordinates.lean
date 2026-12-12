module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Closure
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# Filtered comparisons in coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

open PeriodBounds.FlagInterpolation MatrixApprox

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

namespace FilteredComparison

section
variable {K : Type} [Field K]

lemma std_jump (a : ℤ) :
    std (R := K) (fun _ : I => a) = ModuleFlag.jump a := by
  rw [jump_framed]
  exact (push_one _).symm

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
lemma std_sum (p : I → ℤ) (q : J → ℤ) :
    std (R := K) (Sum.elim p q) = ModuleFlag.plus (std p) (std q) := by
  ext
  rw [ModuleFlag.mem_plus]
  simp [std, Sum.forall]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
lemma std_reindex (p : I → ℤ) (e : I ≃ J) :
    ModuleFlag.map (basisMap K e) (std p) = std (p ∘ e.symm) := by
  ext i v
  rw [ModuleFlag.mem_map]
  simp only [basisMap_mulVec_equiv]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact fun j a => h _ a
  · intro h
    exact ⟨v ∘ e, fun j a => h _ (by simpa using a), by ext; simp⟩

end

variable {R : Diagram} [CharZero R.K]

def grid (X : ComparisonFamily R I) (p wt : I → ℤ) (A : Coeff R.K I) : FilteredComparison R I :=
  ⟨X,std p,std (-wt),A⟩

lemma grid_unit : grid (ComparisonFamily.unit R) 0 0 0 = unit R := by
  unfold grid unit
  rw [neg_zero]
  simp only [Pi.zero_def, std_jump]

variable (X : ComparisonFamily R I) (Y : ComparisonFamily R J)
  (p wt : I → ℤ) (q h : J → ℤ)
  (A : Coeff R.K I) (B : Coeff R.K J)

lemma grid_sum :
    grid (X.sum Y) (Sum.elim p q) (Sum.elim wt h) (cPlus A B) =
      (grid X p wt A).sum (grid Y q h B) := by
  unfold grid sum
  rw [show -(Sum.elim wt h) = Sum.elim (-wt) (-h) by ext (i|j) <;> rfl,
      std_sum, std_sum]

lemma grid_tensor :
    grid (X.tensor Y) (fun t => p t.1 + q t.2) (fun t => wt t.1 + h t.2)
      (cTensor A B) = (grid X p wt A).tensor (grid Y q h B) := by
  unfold grid tensor
  rw [show -(fun t : I × J => wt t.1 + h t.2) =
        fun t => (-wt) t.1 + (-h) t.2 from funext fun _ => neg_add ..,
      ← tensor_std, ← tensor_std]

lemma grid_dual :
    grid X.dual (-p) (-wt) (cDual A) = (grid X p wt A).dual := by
  simp only [grid,dual,dual_std]

lemma grid_out (e : I ≃ J) :
    (grid X p wt A).Out
      (grid (X.reindex e) (p ∘ e.symm) (wt ∘ e.symm)
        (fun D => reindex e e (A D))) (basisMap _ e) where
  goodMap := X.goodMap_reindex e
  epi := (mbij_basisMap _).2
  horizontal D := by
    simp only [grid]
    rw [basisMap_mul, mul_basisMap]
    ext
    simp [basisMap_apply, apply_ite D]
  F := std_reindex p e
  W l := by
    simp only [grid, ← (X.realizes_reindex e).rat]
    exact std_reindex (-wt) e

variable {X p wt A}

lemma grid_reindex {S : RealizationRules R} {low d} (g : S.PinnedRealization low d (grid X p wt A)) (e : I ≃ J) :
    S.PinnedRealization low d (grid (X.reindex e) (p ∘ e.symm) (wt ∘ e.symm)
      (fun D => reindex e e (A D))) := by
  have h : X.Still := g.still
  refine g.of_epi (grid_out ..) ?_
  constructor <;> intros <;> simp [grid,ComparisonFamily.reindex,h.spin]
  rw [h.move]

end FilteredComparison
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
