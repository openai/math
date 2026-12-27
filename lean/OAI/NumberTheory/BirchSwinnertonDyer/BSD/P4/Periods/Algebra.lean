module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
open Function Module

section
variable {R U V W : Type*} [CommRing R]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
variable {κ ι : Type*}

/-- Extend bases along a short exact sequence. -/
theorem lift_basis
    (a : Basis κ R U) (c : Basis ι R W)
    {f : U →ₗ[R] V} {g : V →ₗ[R] W}
    (hf : Injective f) (hex : Exact f g)
    (v : ι → V) (hv : ∀ i, g (v i) = c i) :
    ∃ b : Basis (ι ⊕ κ) R V,
      (∀ i, b (.inl i) = v i) ∧ (∀ j, b (.inr j) = f (a j)) := by
  have hs : g ∘ₗ c.constr R v = LinearMap.id := c.ext fun i => by simp [hv]
  let e := (hex.splitSurjectiveEquiv hf ⟨c.constr R v, hs⟩).val
  have he (x y) : e.symm (x,y) = f x + c.constr R v y := by rfl
  refine ⟨(c.prod a).map ((LinearEquiv.prodComm ..).trans e.symm), ?_, ?_⟩
  · intro i; simp [he]
  · intro j; simp [he]

theorem det_blocks
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (b : Basis (ι ⊕ κ) R V)
    (c : Basis ι R W)
    (g : V →ₗ[R] W) (h : κ → V →ₗ[R] R)
    (hg₁ : ∀ i, g (b (.inl i)) = c i)
    (hg₂ : ∀ j, g (b (.inr j)) = 0)
    (hh : ∀ j k, h j (b (.inr k)) = if j = k then 1 else 0)
    (x : ι ⊕ κ → V) (hloop : ∀ j i, h j (x (.inl i)) = 0) :
    (Matrix.of fun s t ↦ b.repr (x t) s).det =
    (Matrix.of fun i i' ↦ c.repr (g (x (.inl i'))) i).det *
    (Matrix.of fun j j' ↦ h j (x (.inr j'))).det := by
  let coord : ι ⊕ κ → V →ₗ[R] R := Sum.elim (fun i ↦ (c.coord i).comp g) h
  let T := Matrix.of fun s t ↦ coord s (b t)
  let P := Matrix.of fun s t ↦ b.repr (x t) s
  let S := Matrix.of fun s t ↦ coord s (x t)
  have hTS : T * P = S := by
    ext s t
    rw [Matrix.mul_apply]
    calc
      _ = ∑ u, b.repr (x t) u • coord s (b u) :=
        Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
      _ = coord s (x t) := by simp only [← map_smul, ← map_sum, Basis.sum_repr]
  have hdet : T.det = 1 := by
    have hT : T = Matrix.fromBlocks 1 0 T.toBlocks₂₁ 1 := by
      ext (s | s) (t | t)
      · simp [T, coord, hg₁, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      · simp [T, coord, hg₂]
      · rfl
      · simp [T, coord, hh, Matrix.one_apply]
    rw [hT, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hS : S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ 0 S.toBlocks₂₂ := by
    ext (s | s) (t | t) <;> first | rfl | exact hloop _ _
  calc
    _ = S.det := by rw [← hTS, Matrix.det_mul, hdet, one_mul]
    _ = _ := by rw [hS, Matrix.det_fromBlocks_zero₂₁]; rfl
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods
