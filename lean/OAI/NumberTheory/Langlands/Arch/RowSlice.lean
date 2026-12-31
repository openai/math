module

public import OAI.NumberTheory.Langlands.Arch.Tensor
import OAI.LinearAlgebra.Langlands.Interpolation

/-!
# Row slices

Interpolate a Gaussian-polynomial from finitely many last-row slices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open LinearAlgebra.Langlands

open Matrix
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {m n : ℕ} {K : Type}

/-- Append row `y` to `x`. -/
@[expose] def addRow (x : Matrix (Fin m) (Fin n) K) (y : Fin n → K) :
    Matrix (Fin (m+1)) (Fin n) K :=
  of (Fin.snoc x y)

lemma addRow_castSucc (x : Matrix (Fin m) (Fin n) K) (y : Fin n → K) (i : Fin m) :
    addRow x y i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => Fin n → K) y x i

lemma addRow_last (x : Matrix (Fin m) (Fin n) K) (y : Fin n → K) :
    addRow x y (Fin.last m) = y :=
  Fin.snoc_last (α := fun _ => Fin n → K) y x

lemma addRow_submatrix (x : Matrix (Fin m) (Fin n) K) (y : Fin n → K) :
    (addRow x y).submatrix Fin.castSucc id = x :=
  Matrix.ext fun i => congrFun (addRow_castSucc x y i)

lemma addRow_eq_self (x : Matrix (Fin (m+1)) (Fin n) K) :
    addRow (x.submatrix Fin.castSucc id) (x (Fin.last m)) = x :=
  Fin.snoc_init_self x

variable [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {F : 𝓢(Matrix (Fin (m+1)) (Fin n) K, ℂ)}

lemma matGauss_slice (hF : F ∈ matGauss (m+1) n K) (y : Fin n → K) :
    ∃ P ∈ matGauss m n K, ∀ x, P x = F (addRow x y) := by
  rw [matGauss_span_rowSplit] at hF
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨-, P, hP, f, -, he⟩ := h
    exact ⟨_, Submodule.smul_mem _ (f y) hP, fun x => by
      rw [he, addRow_last, addRow_submatrix, mul_comm]
      rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ => rfl⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨P, hP, he⟩ := ih
    obtain ⟨Q, hQ, he'⟩ := ih'
    exact ⟨_, Submodule.add_mem _ hP hQ, by simp [he, he']⟩
  | smul c _ _ ih =>
    obtain ⟨P, hP, he⟩ := ih
    exact ⟨_, Submodule.smul_mem _ c hP, by simp [he]⟩

private lemma exists_fg (hF : F ∈ matGauss (m+1) n K) :
    ∃ S ≤ vecGauss n K, S.FG ∧ ∀ x, ∃ f ∈ S, ∀ y, f y = F (addRow x y) := by
  rw [matGauss_span_rowSplit] at hF
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨-, P, -, f, hf, he⟩ := h
    refine ⟨_, (Submodule.span_singleton_le_iff_mem ..).mpr hf, Submodule.fg_span_singleton _,
      fun x => ⟨P x • f, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
        fun y => ?_⟩⟩
    rw [he, addRow_last, addRow_submatrix]
    rfl
  | zero => exact ⟨⊥, bot_le, Submodule.fg_bot, fun _ => ⟨0, Submodule.zero_mem _, fun _ => rfl⟩⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨S, hS, hSf, h⟩ := ih
    obtain ⟨T, hT, hTf, h'⟩ := ih'
    refine ⟨_, sup_le hS hT, hSf.sup hTf, fun x => ?_⟩
    obtain ⟨f, hf, he⟩ := h x
    obtain ⟨g, hg, he'⟩ := h' x
    exact ⟨_, Submodule.add_mem_sup hf hg, by simp [he, he']⟩
  | smul c _ _ ih =>
    obtain ⟨S, hS, hSf, h⟩ := ih
    refine ⟨S, hS, hSf, fun x => ?_⟩
    obtain ⟨f, hf, he⟩ := h x
    exact ⟨_, Submodule.smul_mem _ c hf, by simp [he]⟩

/-- If all row slices of a Gaussian-polynomial have property `p`, then
`F` is spanned by row tensors with first factor satisfying `p`. -/
lemma matGauss_mem_span_slices (hF : F ∈ matGauss (m+1) n K)
    (p : 𝓢(Matrix (Fin m) (Fin n) K, ℂ) → Prop)
    (hp : ∀ y, ∀ P ∈ matGauss m n K, (∀ x, P x = F (addRow x y)) → p P) :
    F ∈ Submodule.span ℂ {G | G ∈ matGauss (m+1) n K ∧
      ∃ P ∈ matGauss m n K, p P ∧ ∃ f ∈ vecGauss n K, RowSplit G P f} := by
  obtain ⟨S, hS, hs, he⟩ := exists_fg hF
  have := Module.Finite.iff_fg.mpr hs
  let ev (y : Fin n → K) : Module.Dual ℂ 𝓢(Fin n → K, ℂ) :=
    ⟨⟨fun f => f y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨k, y, f, hf, hi⟩ := exists_interp_submodule S ev fun _ _ h =>
    SchwartzMap.ext fun x => h x
  choose P hP hP' using fun i => matGauss_slice hF (y i)
  choose G hG hG' using fun i => exists_rowSplit (hP i) (hS (hf i))
  suffices ∑ i, G i = F from this ▸ Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨hG i, _, hP i, hp (y i) _ (hP i) (hP' i), _, hS (hf i), hG' i⟩
  ext X
  obtain ⟨g, hg, hg'⟩ := he (X.submatrix Fin.castSucc id)
  have h := DFunLike.congr_fun (hi g hg) (X (Fin.last m))
  unfold RowSplit at hG'
  simpa only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, hG', hP', ev,
    LinearMap.coe_mk, AddHom.coe_mk, hg', addRow_eq_self] using h

end OAI.NumberTheory.Langlands.Arch
