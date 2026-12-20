module

public import OAI.NumberTheory.BSD.C03.Coord.Defs
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Literal kernels

Stacking good matrices and reading literal rank gives generic subspace
containment directly. In particular we don't need an actual factorization
of one matrix through another by a good matrix.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC.Coord
open ShaFiniteness Stage Obj HeckeWeil.AR Filter Lit Space

variable {A : AC} [A.Tensor] {Ω : Amb} (C : A.Coord Ω)
variable {X Y Z : Space}

private theorem rank_rows {m n r : Type} [Fintype n] {f : Matrix m n ℂ} {g : Matrix r n ℂ}
    (h : ∀ x, f.mulVec x = 0 → g.mulVec x = 0) :
    (f.fromRows g).rank = f.rank := by
  have hk : (f.fromRows g).mulVecLin.ker = f.mulVecLin.ker := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
    constructor
    · intro e
      funext i
      exact congrFun e (.inl i)
    · intro e
      rw [h x e, e]
      funext i
      cases i <;> rfl
  unfold Matrix.rank
  have hr := (f.fromRows g).mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hr
  exact add_right_cancel (hr.trans f.mulVecLin.finrank_range_add_finrank_ker.symm)

private theorem rank_cols {m n r : Type} [Fintype n] [Fintype r]
    {f : Matrix m n ℂ} {g : Matrix m r ℂ}
    (h : ∀ x, ∃ y, g.mulVec y = f.mulVec x) :
    (f.fromCols g).rank = g.rank := by
  have hr : (f.fromCols g).mulVecLin.range = g.mulVecLin.range := by
    ext b
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := h (x ∘ Sum.inl)
      exact ⟨y + x ∘ Sum.inr, by rw [Matrix.fromCols_mulVec, Matrix.mulVec_add, hy]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]⟩
  rw [Matrix.rank, hr, Matrix.rank]

private theorem ker_le_mul {f : X.Mat Y} {g : Y.Mat Z} {h : X.Mat Z}
    (hf : f.Good Ω) (hg : g.Good Ω) (eq : g * f = h) :
    (C.map f).ker ≤ (C.map h).ker := by
  rw [← eq, C.map_mul hg hf]
  intro x hx
  change C.map f x = 0 at hx
  change C.map g (C.map f x) = 0
  rw [hx, map_zero]

private theorem range_mul_le {f : X.Mat Y} {g : Y.Mat Z} {h : X.Mat Z}
    (hg : g.Good Ω) (hf : f.Good Ω) (eq : g * f = h) :
    (C.map h).range ≤ (C.map g).range := by
  rw [← eq, C.map_mul hg hf]
  intro x hx
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨C.map f y, rfl⟩

/-- Literal kernel containment implies generic kernel containment. -/
theorem ker_map_mono {f : X.Mat Y} {g : X.Mat Z} (hf : f.Good Ω) (hg : g.Good Ω)
    (h : ∀ᶠ D in (C.U : Filter ℕ+), ∀ x, (f D).mulVec x = 0 → (g D).mulVec x = 0) :
    (C.map f).ker ≤ (C.map g).ker := by
  have hs := hf.fromRows hg
  have eq := hf.grade.symm.trans hg.grade
  have hk : (C.map (f.fromRows g)).ker = (C.map f).ker := by
    refine eq_of_len_eq (ker_le_mul C hs (.fst eq) (by simp)) ?_
    rw [Hom.len_ker_eq_sub, Hom.len_ker_eq_sub, Hom.rk_eq, Hom.rk_eq,
      C.len_range hs, C.len_range hf]
    exact congrArg (_ - ·) (Mat.rank_congr rfl (h.mono fun _ hx => rank_rows hx))
  rw [← hk]
  exact ker_le_mul C hs (.snd eq) (by simp)

/-- Literal range containment implies generic range containment. -/
theorem range_map_mono {f : X.Mat Z} {g : Y.Mat Z} (hf : f.Good Ω) (hg : g.Good Ω)
    (h : ∀ᶠ D in (C.U : Filter ℕ+), ∀ x, ∃ y, (g D).mulVec y = (f D).mulVec x) :
    (C.map f).range ≤ (C.map g).range := by
  have hs := hf.fromCols hg
  have eq := hf.grade.trans hg.grade.symm
  have hk : (C.map g).range = (C.map (f.fromCols g)).range := by
    refine eq_of_len_eq (range_mul_le C hs (.inr eq) (by simp)) ?_
    rw [C.len_range hs, C.len_range hg]
    symm
    refine Mat.rank_congr (hs.grade.trans hg.grade.symm) (h.mono fun D hx => ?_)
    exact rank_cols (f := f D) (g := g D) hx
  rw [hk]
  exact range_mul_le C hs (.inl eq) (by simp)

end OAI.NumberTheory.BSD.AC.Coord
