module

public import Mathlib.RepresentationTheory.Intertwining
public import OAI.RepresentationTheory.Langlands.RealForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Parity for conjugate-linear actions on multiplicity spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AntiHom

open Module Function Representation
open scoped ComplexConjugate

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

set_option backward.isDefEq.respectTransparency.types false in
theorem even_finrank (J : M →ₗ⋆[ℂ] M) (hJ : ∀ x, J (J x) = -x) :
    Even (finrank ℂ M) := by
  by_cases hf : FiniteDimensional ℂ M
  swap
  · rw [Module.finrank_of_not_finite hf]
    exact Even.zero
  by_contra hn
  have ho : Odd (finrank ℂ M) := Nat.not_even_iff_odd.mp hn
  let n := finrank ℂ M
  let b := finBasis ℂ M
  let A : Matrix (Fin n) (Fin n) ℂ := .of fun i j => b.repr (J (b j)) i
  have h : A * (starRingEnd ℂ).mapMatrix A = -1 := by
    ext i j
    have hx := hJ (b j)
    rw [← b.sum_repr (J (b j))] at hx
    have hy := congrArg (fun x => b.repr x i) hx
    simp only [map_sum, map_smulₛₗ, Finsupp.finsetSum_apply, map_neg,
      Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.neg_apply,
      Finsupp.single_apply] at hy
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    trans -if j = i then 1 else 0
    swap; · simp [eq_comm]
    rw [← hy]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin,
    ho.neg_one_pow, ← RingHom.map_det, Complex.mul_conj] at hd
  have : Complex.normSq A.det = -1 := by exact_mod_cast hd
  linarith [Complex.normSq_nonneg A.det]

lemma finrank_eq {N : Type*} [AddCommGroup N] [Module ℂ N] (e : M ≃ₗ⋆[ℂ] N) :
    finrank ℂ M = finrank ℂ N := by
  let := Module.compHom M (algebraMap ℝ ℂ)
  let := Module.compHom N (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ M := ⟨fun r c x => smul_assoc (r : ℂ) c x⟩
  have : IsScalarTower ℝ ℂ N := ⟨fun r c x => smul_assoc (r : ℂ) c x⟩
  let e' : M ≃ₗ[ℝ] N :=
    { __ := e, map_smul' := fun r x => by
        change e ((r : ℂ) • x) = (r : ℂ) • e x
        rw [map_smulₛₗ, Complex.conj_ofReal] }
  refine mul_left_cancel₀ (show finrank ℝ ℂ ≠ 0 from finrank_pos.ne') ?_
  rw [finrank_mul_finrank, finrank_mul_finrank]
  exact e'.finrank_eq

variable {G V W X Y : Type*} [Monoid G]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]
  [Module ℂ V] [Module ℂ W] [Module ℂ X] [Module ℂ Y]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

section

variable
  (τ : Representation ℂ G X) (υ : Representation ℂ G Y)
  (c : V ≃ₗ⋆[ℂ] X) (j : W ≃ₗ⋆[ℂ] Y)
  (hc : ∀ g, Semiconj c (ρ g) (τ g)) (hj : ∀ g, Semiconj j (σ g) (υ g))

@[no_expose] def equiv : ρ.IntertwiningMap σ ≃ₗ⋆[ℂ] τ.IntertwiningMap υ where
  toFun f := ⟨j.toLinearMap.comp (f.toLinearMap.comp c.symm.toLinearMap), fun g =>
      LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := c.surjective x
        change j (f (c.symm (τ g (c x)))) = υ g (j (f (c.symm (c x))))
        rw [← hc g x, c.symm_apply_apply, c.symm_apply_apply,
          IntertwiningMap.isIntertwining, hj g _]⟩
  invFun f := ⟨j.symm.toLinearMap.comp (f.toLinearMap.comp c.toLinearMap), fun g =>
      LinearMap.ext fun x => by
        change j.symm (f (c (ρ g x))) = σ g (j.symm (f (c x)))
        rw [hc g x, IntertwiningMap.isIntertwining, j.symm_apply_eq, hj g _, j.apply_symm_apply]⟩
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by
    change j.symm (j (f (c.symm (c x)))) = f x
    simp)
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun x => by
    change j (j.symm (f (c (c.symm x)))) = f x
    simp)
  map_add' f g := IntertwiningMap.ext (LinearMap.ext fun x =>
    map_add j (f (c.symm x)) (g (c.symm x)))
  map_smul' z f := IntertwiningMap.ext (LinearMap.ext fun x =>
    j.map_smulₛₗ z (f (c.symm x)))

theorem equiv_apply (f x) : equiv ρ σ τ υ c j hc hj f x = j (f (c.symm x)) := by
  unfold equiv
  simp; try rfl

end

variable (c : V ≃ₗ⋆[ℂ] V) (j : W ≃ₗ⋆[ℂ] W)
    (hc : ∀ g, Function.Commute c (ρ g)) (hj : ∀ g, Function.Commute j (σ g))

theorem equiv_sq (ε : ℂ) (hε : ε * ε = 1) (hc' : ∀ x, c (c x) = ε • x)
    (hj' : ∀ y, j (j y) = -y) :
    let e := equiv ρ σ ρ σ c j hc hj
    ∀ f, e (e f) = -ε • f := by
  change ∀ f, _ = _
  intro f
  refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := c.surjective x
  obtain ⟨x, rfl⟩ := c.surjective x
  let e := equiv ρ σ ρ σ c j hc hj
  change e (e f) (c (c x)) = -ε • f.toLinearMap (c (c x))
  erw [equiv_apply, c.symm_apply_apply, equiv_apply, c.symm_apply_apply, hj',
    hc', map_smul, smul_smul, neg_mul, hε, neg_one_smul]
  rfl

include hc hj in
theorem even (hc' : Involutive c) (hj' : ∀ y, j (j y) = -y) :
    Even (finrank ℂ (ρ.IntertwiningMap σ)) := by
  refine even_finrank (equiv ρ σ ρ σ c j hc hj).toLinearMap (fun f => ?_)
  simpa only [neg_one_smul] using! equiv_sq ρ σ c j hc hj 1 (by simp)
    (fun x => by rw [hc', one_smul]) hj' f

end OAI.NumberTheory.Langlands.AntiHom
