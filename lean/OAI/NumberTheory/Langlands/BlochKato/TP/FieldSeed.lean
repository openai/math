module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Matrix.Mul

/-!
# Primitive invariant columns from a local invariant rank
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Module Matrix

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

private theorem choosePivot (V : Submodule ℚ_[p] (I → ℚ_[p])) (h : 0 < finrank ℚ_[p] V) :
    ∃ (i : I) (u : I → ℤ_[p]), u i = 1 ∧ (fun j => (u j : ℚ_[p])) ∈ V := by
  have := Module.finrank_pos_iff.mp h
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : V)
  have hn : ∃ i, v i ≠ 0 :=
    not_forall.mp fun hh => hne (Subtype.ext (funext hh))
  obtain ⟨i₀, hn⟩ := hn
  obtain ⟨i, -, h⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) ⟨i₀, Finset.mem_univ _⟩
  have hp : 0 < ‖v i‖ := (norm_pos_iff.mpr hn).trans_le (h _ (Finset.mem_univ _))
  refine ⟨i, fun j => ⟨(v i)⁻¹ * v j, ?_⟩, Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.mp hp)),
    V.smul_mem _ hv⟩
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
  exact h j (Finset.mem_univ _)

/-- Independent integral columns in a subspace, admitting integral left inverse. -/
theorem primitive_columns (V : Submodule ℚ_[p] (I → ℚ_[p])) (r : ℕ)
    (hr : r ≤ finrank ℚ_[p] V) :
    ∃ (A : Matrix I (Fin r) ℤ_[p]) (B : Matrix (Fin r) I ℤ_[p]),
      (∀ j, (fun i => (A i j : ℚ_[p])) ∈ V) ∧ B * A = 1 := by
  classical
  induction r generalizing V with
  | zero =>
    exact ⟨0,0, fun j => Fin.elim0 j, by ext i; exact Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨i,u,h1,hu⟩ := choosePivot V (by omega)
    let f : (I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] := LinearMap.proj i
    have hf := f.finrank_range_add_finrank_ker
    have hg := f.range.finrank_le
    rw [Module.finrank_self] at hg
    have hh := V.finrank_sup_add_finrank_inf_eq f.ker
    have hb := (V ⊔ f.ker).finrank_le
    obtain ⟨A,B,hA,hBA⟩ := ih (V ⊓ f.ker) (by omega)
    let e : I → ℤ_[p] := Pi.single i 1
    refine ⟨.of fun k => Fin.cases (u k) (A k),
      .of (Fin.cases e fun j => B j - (B j ⬝ᵥ u) • e),
      Fin.cases hu (fun j => (hA j).1), ?_⟩
    have hz (j) : A i j = 0 := Subtype.ext (hA j).2
    have of_row (f : Fin (r+1) → I → ℤ_[p]) j : of f j = f j := rfl
    ext j k : 2
    induction j using Fin.cases <;> induction k using Fin.cases <;>
      simp [mul_apply', one_apply, of_row, e, single_dotProduct, h1, hz, sub_dotProduct, smul_dotProduct]
    case zero.succ => exact Ne.symm (Fin.succ_ne_zero _)
    case succ.succ j k =>
      simpa [mul_apply', one_apply] using congrFun (congrFun hBA j) k

end OAI.NumberTheory.Langlands.BlochKato.TP
