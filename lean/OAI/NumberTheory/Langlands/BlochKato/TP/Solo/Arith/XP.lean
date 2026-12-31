module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common

/-!
# Archimedean inclusion

The real vector space here has one complex coordinate for each embedding
of a number field in `ℂ`. The basis vectors are indexed by an integral
basis (via the simultaneous embeddings), and again the same multiplied by
`Complex.I`. Select complex coordinates, with no conjugates also selected
(in particular, no real embeddings).

We insert the corresponding subspace by extension by zero. This intertwines
coordinatewise multiplication as expected. It still injects after projecting
to the first half of the basis above. Indeed, one can recover a selected
coordinate by summing over a pair of conjugates (with one term conjugated):
this vanishes on the second half of the basis.

On projection, the relation intertwining multiplication specializes to
multiplication by an integer of the field, using compatibility assumed
in `XPGoal`.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith

open Module
open scoped ComplexConjugate

variable {S T I J : Type}

private theorem extend (c : T → S) (hc : Function.Injective c) :
    ∃ f : (T → ℂ) →ₗ[ℝ] (S → ℂ), (∀ x i, f x (c i) = x i) ∧
      (∀ x s, s ∉ Set.range c → f x s = 0) ∧
      (∀ x y, y * f x = f ((y ∘ c) * x)) := by
  classical
  let f : (T → ℂ) →ₗ[ℝ] (S → ℂ) := LinearMap.pi fun s =>
    if h : s ∈ Set.range c then LinearMap.proj h.choose else 0
  have onC (x i) : f x (c i) = x i := by
    have h : c i ∈ Set.range c := ⟨i, rfl⟩
    unfold f
    rw [LinearMap.pi_apply, dite_eq_left h, hc h.choose_spec]
    rfl
  have off (x s) (h : s ∉ Set.range c) : f x s = 0 := by
    unfold f
    rw [LinearMap.pi_apply, dite_eq_right h]
    rfl
  refine ⟨f, onC, off, fun x y => ?_⟩
  funext s
  rw [Pi.mul_apply]
  by_cases h : s ∈ Set.range c
  · obtain ⟨i, rfl⟩ := h
    rw [onC, onC]; rfl
  · rw [off _ _ h, off _ _ h, mul_zero]

private theorem insert_coords [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : Basis (Fin 2 × I) ℝ (S → ℂ)) (b : Basis J ℝ (T → ℂ)) (c d : T → S)
    (hc : Function.Injective c) (hd : ∀ t, d t ∉ Set.range c)
    (hneg : ∀ i t, a (1, i) (c t) + conj (a (1, i) (d t)) = 0)
    (p : Matrix I (Fin 2 × I) ℝ)
    (hp : ∀ i j, p i j = if (0, i) = j then 1 else 0) :
    ∃ (X : Matrix (Fin 2 × I) J ℝ) (Y : Matrix J I ℝ),
      Y * (p * X) = 1 ∧
      ∀ y : S → ℂ, Algebra.leftMulMatrix a y * X = X * Algebra.leftMulMatrix b (y ∘ c) := by
  obtain ⟨f, onC, off, mul⟩ := extend c hc
  let ev (s : S) : (S → ℂ) →ₗ[ℝ] ℂ := LinearMap.proj s
  let g : (S → ℂ) →ₗ[ℝ] (T → ℂ) := LinearMap.pi fun t =>
    ev (c t) + Complex.conjAe.toLinearMap.comp (ev (d t))
  have gf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext t
    change f x (c t) + conj (f x (d t)) = x t
    rw [onC, off _ _ (hd t), map_zero, add_zero]
  let Y : Matrix J I ℝ := Matrix.of fun j i => LinearMap.toMatrix a b g j (0, i)
  have Yp : Y * p = LinearMap.toMatrix a b g := by
    ext j ⟨k, i⟩
    simp only [Matrix.mul_apply, hp, Prod.mk.injEq]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    · have hg : g (a (1, i)) = 0 := funext (hneg i)
      simp [LinearMap.toMatrix_apply, hg]
  refine ⟨LinearMap.toMatrix b a f, Y, ?_, fun y => ?_⟩
  · rw [← Matrix.mul_assoc, Yp, ← LinearMap.toMatrix_comp, gf, LinearMap.toMatrix_id]
  · rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext fun x => mul x y)

public theorem xp_exists : XPGoal := by
  intro E _ _ _ J _ _ _ S T _ _ τ c a b hc hn ha hpr
  let d (t : T) := τ.symm ((Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (τ (c t)))
  have hd (t z) : τ (d t) z = conj (τ (c t) z) := by
    unfold d
    rw [Equiv.apply_symm_apply]
    rfl
  have off (t) : d t ∉ Set.range c := by
    rintro ⟨i, hi⟩
    obtain ⟨z, hz⟩ := hn i t
    exact hz (hi.symm ▸ hd t z)
  have neg (i t) : a (1, i) (c t) + conj (a (1, i) (d t)) = 0 := by
    rw [ha, ha, hd, Complex.coe_basisOneI]
    simp
  obtain ⟨X, Y, hY, hm⟩ := insert_coords a b c d hc off neg (pr ℝ E)
    (by intro i j; simp [pr, Matrix.one_apply])
  refine ⟨X, ⟨⟨Y, hY⟩, ?_⟩, hm⟩
  intro z
  let y : S → ℂ := fun s => τ s z
  refine ⟨Algebra.leftMulMatrix b (y ∘ c), ?_⟩
  rw [← Matrix.mul_assoc, ← hpr, Matrix.mul_assoc, hm, ← Matrix.mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith
