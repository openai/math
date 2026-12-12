import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Transvections and positive diagonal scalings give paths from the identity to real matrices and
endomorphisms of positive determinant.
-/

namespace OAI.LinearAlgebra.PositiveDet

open Set Function Module Matrix _root_.Topology TopologicalSpace Filter
open scoped unitInterval

noncomputable section

section
variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev RealMatrix := Matrix N N ℝ

def JoinedToOne (x : RealMatrix (N := N)) :=
  ∃ f : I → RealMatrix, f 0 = 1 ∧ f 1 = x ∧ Continuous f ∧ ∀ i, 0 < (f i).det

lemma joinedToOne_mul {x y : RealMatrix (N := N)} (a : JoinedToOne x) (b : JoinedToOne y) : JoinedToOne (x*y) := by
  obtain ⟨X, x, g, h, H⟩ := a; obtain ⟨Y, y, l, u, v⟩ := b; exact ⟨fun i => X i* Y i, by simp [*], by simp [*], h.mul u, fun i => (Matrix.det_mul (X i) (Y i)).symm ▸ mul_pos (H i) (v i)⟩

lemma joinedToOne_transvection (i j : N) (e : i ≠ j) (a : ℝ) :
    JoinedToOne (Matrix.transvection i j a) := by
  let P (x : I) := Matrix.transvection i j (x.val*a); refine ⟨P, by simp [P], by simp [P], ?_, fun i => ( (TransvectionStruct.det (R := ℝ) (t := ⟨_, _, e, i.val*a⟩)).symm ▸ zero_lt_one)⟩
  apply continuous_matrix; intro i j; unfold P transvection; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> fun_prop

lemma joinedToOne_diag2n {i j : N} (h : i ≠ j) (x : ℝ) (hx : x ≠ 0) :
    JoinedToOne (SpecialLinearGroup.diag2n h x hx).1 := by

  let a (x : ℝ) := transvection i j x; let b (x : ℝ) := transvection j i x
  suffices v : (SpecialLinearGroup.diag2n h x hx).1 = a x*(b (-x⁻¹)*(a x*(a (-1)*(b 1*a (-1))))) by
    rw [v]; exact joinedToOne_mul (joinedToOne_transvection _ _ h _) (joinedToOne_mul (joinedToOne_transvection _ _ (Ne.symm h) _) (joinedToOne_mul (joinedToOne_transvection _ _ h _) (joinedToOne_mul (joinedToOne_transvection _ _ h _) (joinedToOne_mul (joinedToOne_transvection _ _ (Ne.symm h) _) (joinedToOne_transvection _ _ h _)))))
  rw [SpecialLinearGroup.diag2n_coe]; unfold a b; let k := Ne.symm h
  ext l m
  by_cases L:l=i <;> (first | subst l | by_cases L':l=j <;> try subst l)
  all_goals by_cases H:m=i <;> (first | subst m | by_cases H':m=j <;> try subst m)
  all_goals
    simp (disch := assumption) only [Matrix.transvection_mul_apply_same,
        Matrix.transvection_mul_apply_of_ne]
    simp only [Matrix.diagonal_apply, Matrix.transvection, single_apply, one_apply, Matrix.add_apply]; split_ifs <;> first | rfl | grind

lemma joinedToOne_diagonal (p : N→ℝ) (h : ∀ i, 0 < p i) : JoinedToOne (Matrix.diagonal p) := by
  let D(t:I)(i:N) := t.val*p i+(1-t.val); refine ⟨fun t=>Matrix.diagonal (D t),by simp [D],by simp [D], Continuous.matrix_diagonal (continuous_pi fun i=>by unfold D; fun_prop),?_⟩; intro i; rw [Matrix.det_diagonal]; apply Finset.prod_pos; intro j _; unfold D; rcases i.prop.1.lt_or_eq with H|H; linarith [mul_pos H (h j),i.prop.2]; simp [← H]

variable [Nontrivial N]

theorem joinedToOne_of_det_eq_one (x : RealMatrix (N := N)) (h : x.det = 1) : JoinedToOne x :=
 Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun p => JoinedToOne p.1)
   (⟨x, h⟩ : Matrix.SpecialLinearGroup N ℝ)
 (fun _ _ i _ p => joinedToOne_diag2n (i := _) i _ p) (fun _ _ h a => joinedToOne_transvection _ _ h
     a) (fun _ _ => joinedToOne_mul)

theorem joinedToOne_of_det_pos (x : RealMatrix (N := N)) (h : 0 < x.det) : JoinedToOne x := by
  let i := Classical.arbitrary N; let f(a : ℝ) : N → ℝ := Function.update (fun _ : N => (1 : ℝ)) i a
  have V(a : ℝ) : (Matrix.diagonal (f a)).det = a := by
    rw [Matrix.det_diagonal, show f a = update (1 : N→ℝ) i a from rfl, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  let D := Matrix.diagonal (f x.det); let E := Matrix.diagonal (f x.det⁻¹); have d : D*E = 1 := by
    rw [diagonal_mul_diagonal]; suffices (f x.det * f x.det⁻¹)=(1:N→ℝ) by exact congrArg Matrix.diagonal this
    ext j; by_cases p : i = j; subst j; simp [f, h.ne']; simp [f, Ne.symm (show i ≠ j from p)]
  have v : JoinedToOne D := joinedToOne_diagonal (f x.det) (by intro j; by_cases p : j = i; rw [p]; simpa [f]; simp [f, p])
  have w := joinedToOne_of_det_eq_one (E*x) (by rw [Matrix.det_mul, V]; exact inv_mul_cancel₀ h.ne'); exact Eq.mp (congrArg JoinedToOne (show D*(E*x) = x by rw [←mul_assoc, d, Matrix.one_mul])) (joinedToOne_mul v w)

end

variable {N X : Type*} [Fintype N] [DecidableEq N] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]
 (b : Basis N ℝ X) (f : X →L[ℝ] X)

private def toContinuousLinearMap : RealMatrix (N := N) ≃ₗ[ℝ] (X →L[ℝ] X) :=
  (Matrix.toLin b b).trans LinearMap.toContinuousLinearMap
include b
private theorem det_toContinuousLinearMap (A : RealMatrix (N := N)) :
    LinearMap.det (toContinuousLinearMap b A).toLinearMap = A.det := by
  rw [← LinearMap.det_toMatrix b]; exact congrArg Matrix.det ((Matrix.toLin b b).symm_apply_apply A)

theorem exists_path_of_det_pos [Nontrivial N] (h : 0 < LinearMap.det f.toLinearMap) :
    ∃ t : I→(X→L[ℝ]X),
    t 0 = ContinuousLinearMap.id ℝ X ∧ t 1 = f ∧ Continuous t ∧ ∀ i, 0 <
      LinearMap.det (t i).toLinearMap := by
  let F := toContinuousLinearMap b; obtain ⟨P, v, w, a, g⟩ := joinedToOne_of_det_pos (F.symm f) (by rw [← det_toContinuousLinearMap b]; change 0 < LinearMap.det (F _).toLinearMap; rwa [F.apply_symm_apply]); refine ⟨fun x => F (P x), (congrArg F v).trans ?_, (congrArg F w).trans (F.apply_symm_apply f), F.toLinearMap.continuous_of_finiteDimensional.comp a, fun i => (show 0 < LinearMap.det (toContinuousLinearMap b (P i)).toLinearMap from (det_toContinuousLinearMap b (P i)).symm ▸ g i)⟩
  apply ContinuousLinearMap.ext; intro t; exact DFunLike.congr_fun (Matrix.toLin_one b) t

end

end OAI.LinearAlgebra.PositiveDet
