module
public import OAI.NumberTheory.HeckeWeil.T.Core

/-!
# Calculus of marked norms and tensor toll

Reindexing, many factors (`toll_pi`), tensor operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite Y]
variable [Finite X'] [Finite Y']

omit [Finite Y] [Finite Y'] in
lemma mv_reindex (e : X ≃ X') (g : Y → Y') (A : Matrix Y' X' K) (T : X' → K) :
    mv (A.submatrix g e) (T ∘ e) = mv A T ∘ g := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  ext
  rw [mv_apply, Function.comp_apply, mv_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

namespace Tariff

variable (C : Tariff K)

lemma marks_reindex (e : X ≃ Y) (t : Y → ℝ) (T : Y → K) :
    C.marks (t ∘ e) (T ∘ e) = C.marks t T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq]; exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv C.c e (fun y => C.scalar (T y) + ↑(t y))

lemma toll_reindex (e : X ≃ X') (g : Y ≃ Y') (s : X' → ℝ) (t : Y' → ℝ) (A : Matrix Y' X' K) :
    C.toll (s ∘ e) (t ∘ g) (A.submatrix g e) = C.toll s t A := by
  apply le_antisymm
  · refine (C.toll_le_iff ..).mpr fun T => ?_
    rw [show T = (T ∘ e.symm) ∘ e by ext; simp,
      mv_reindex, C.marks_reindex, C.marks_reindex]
    exact C.marks_mv ..
  · refine (C.toll_le_iff ..).mpr fun T => ?_
    rw [← C.marks_reindex g, ← mv_reindex e, ← C.marks_reindex e s T]
    exact C.marks_mv ..

lemma toll_mul {I : Type} [Fintype I] (s : X → ℝ) (u : I → ℝ) (t : Y → ℝ)
    (A : Matrix I X K) (B : Matrix Y I K) :
    C.toll s t (B * A) ≤ C.toll s u A + C.toll u t B :=
  (C.toll_le_iff ..).mpr fun T => by
    rw [mul_mv, ← add_assoc]
    exact (C.marks_mv u t B _).trans (add_le_add (C.marks_mv ..) le_rfl)

lemma toll_one [DecidableEq X] (s : X → ℝ) :
    C.toll s s (1 : Matrix X X K) ≤ 0 := (C.toll_le_iff ..).mpr (by simp)

lemma marks_project (s : X → ℝ) (B : Set X) (T) :
    C.marks s (B.indicator T) ≤ C.marks s T := by
  let := Fintype.ofFinite X
  rw [marks_eq, marks_eq]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  by_cases hx : x ∈ B <;> simp [hx]

lemma mass_project (B : Set X) (T) : C.mass (B.indicator T) ≤ C.mass T := by
  simpa [marks_zero_score] using C.marks_project 0 B T

lemma marks_level {s : X → ℝ} {T : X → K} {a} (h : ∀ x, T x ≠ 0 → s x = a) :
    C.marks s T = C.mass T + ↑a := by
  let := Fintype.ofFinite X
  rw [marks_eq, mass_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun x => ?_
  by_cases hx : T x = 0
  · simp [hx]
  · rw [h x hx]

end Tariff

/-- Product matrix (many factors). -/
def tpiMat {I : Type} [Fintype I] {A B : I → Type} (M : ∀ i, Matrix (B i) (A i) K) :
    Matrix (∀ i, B i) (∀ i, A i) K :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

lemma Tariff.toll_pi {I : Type} [Fintype I] {A B : I → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (C : Tariff K) (s : ∀ i, A i → ℝ) (t : ∀ i, B i → ℝ) (M : ∀ i, Matrix (B i) (A i) K) :
    C.toll (fun x => ∑ i, s i (x i)) (fun y => ∑ i, t i (y i)) (tpiMat M) =
      ∑ i, C.toll (s i) (t i) (M i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · simp only [Fintype.sum_empty]
    apply le_antisymm
    · let := Fintype.ofFinite (∀ i, A i)
      let := Fintype.ofFinite (∀ i, B i)
      refine (C.toll_bound ..).trans ?_
      simp [marks_eq, tpiMat, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]
    · simpa [tpiMat] using C.entry_toll (fun _ => 0) (fun _ => 0) (tpiMat M) default default
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => C.toll (s i) (t i) (M i)) i,
    ← Tariff.toll_pi C (fun j : {j // j ≠ i} => s j) (fun j => t j) (fun j => M j),
    ← C.toll_kron, ← C.toll_reindex (Equiv.piSplitAt i A) (Equiv.piSplitAt i B)]
  congr 1
  · ext; exact Fintype.sum_eq_add_sum_subtype_ne _ _
  · ext; exact Fintype.sum_eq_add_sum_subtype_ne _ _
  · ext; exact Fintype.prod_eq_mul_prod_subtype_ne _ _
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

variable {I : Type} [Fintype I] {A B : I → Type}

lemma IsLocal.pi {S : Type} {L : ∀ i, Layout S (A i)} {N : ∀ i, Layout S (B i)}
    {M : ∀ i, Matrix (B i) (A i) K} (h : ∀ i, IsLocal (L i) (N i) (M i)) :
    IsLocal (Layout.pi L) (Layout.pi N) (tpiMat M) := by
  simp only [IsLocal, tpiMat, Matrix.of_apply]
  exact Layout.pure_prod fun i _ =>
    (h i).raw.pull (M := (Layout.pi N).prod (Layout.pi L))
      (f := fun p => (p.1 i, p.2 i)) fun _ _ _ r => ⟨r.1 i, r.2 i⟩

lemma mv_pi [∀ i, Finite (A i)] (M : ∀ i, Matrix (B i) (A i) K) (T) :
    mv (tpiMat M) (tpi T) = tpi (fun i => mv (M i) (T i)) := by
  let : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  ext
  simp [tpiMat, mv_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

end OAI.NumberTheory.HeckeWeil.T
