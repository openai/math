module

public import OAI.Analysis.Langlands.GaussDefs
public import OAI.Analysis.Langlands.SchwartzExp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Positive quadratic forms, polynomials and Gaussians
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped SchwartzMap
open scoped Real

namespace OAI.Analysis.Langlands

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]


@[elab_as_elim]
lemma IsRealPoly.induction {motive : (p : E → ℂ) → IsRealPoly p → Prop}
    (const : ∀ c, motive _ (.const c))
    (linear : ∀ L, motive _ (.linear L))
    (add : ∀ p q hp hq, motive p hp → motive q hq → motive _ (hp.add hq))
    (mul : ∀ p q hp hq, motive p hp → motive q hq → motive _ (hp.mul hq))
    {p : E → ℂ} (hp : IsRealPoly p) : motive p hp :=
  Algebra.adjoin_induction (p := motive) (by rintro _ ⟨L, rfl⟩; exact linear L) const add mul hp

lemma IsRealPoly.comp {p : F → ℂ} (hp : IsRealPoly p) (L : E →ₗ[ℝ] F) :
    IsRealPoly (fun x ↦ p (L x)) := by
  induction hp using IsRealPoly.induction with
  | const c => exact .const _
  | linear M => exact .linear (M.comp L)
  | add _ _ _ _ ih ih' => exact ih.add ih'
  | mul _ _ _ _ ih ih' => exact ih.mul ih'

lemma IsPosQuad.exists_equiv [FiniteDimensional ℝ E] {q : E → ℝ} (hq : IsPosQuad q) :
    ∃ L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ∀ x, q x = ‖L x‖ ^ 2 := by
  obtain ⟨Q, hQ, rfl⟩ := hq
  let B := QuadraticMap.associated Q
  have hB (x) : B x x = Q x := QuadraticMap.associated_eq_self_apply ℝ Q x
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y ↦ B x y
      conj_inner_symm := fun x y ↦ QuadraticMap.associated_isSymm ℝ Q y x
      re_inner_nonneg := fun x ↦ show 0 ≤ B x x from (hB x).symm ▸ hQ.nonneg x
      add_left := fun x y z ↦ show B _ _ = _ by rw [map_add]; rfl
      smul_left := fun x y r ↦ show B _ _ = _ by rw [map_smul]; rfl
      definite := fun x hx ↦ by
        by_contra h
        exact (hQ x h).ne' ((hB x).symm.trans hx) }
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore c.toCore
  let L := (stdOrthonormalBasis ℝ E).repr
  refine ⟨L.toLinearEquiv, fun x ↦ ?_⟩
  change Q x = ‖L x‖ ^ 2
  rw [L.norm_map, ← real_inner_self_eq_norm_sq]
  exact (hB x).symm

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {q : E → ℝ}

lemma IsRealPoly.hasTemperateGrowth {p : E → ℂ} (hp : IsRealPoly p) :
    Function.HasTemperateGrowth p := by
  induction hp using IsRealPoly.induction with
  | const c => fun_prop
  | linear M => exact M.toContinuousLinearMap.hasTemperateGrowth
  | add _ _ _ _ ih ih' => exact ih.add ih'
  | mul _ _ _ _ ih ih' => exact ih.mul ih'

lemma IsPosQuad.exists_equivL (hq : IsPosQuad q) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ∀ x, q x = ‖L x‖ ^ 2 := by
  obtain ⟨L, h⟩ := hq.exists_equiv
  exact ⟨L.toContinuousLinearEquiv, h⟩

lemma IsPosQuad.hasTemperateGrowth (hq : IsPosQuad q) : Function.HasTemperateGrowth q := by
  obtain ⟨L, h⟩ := hq.exists_equivL
  rw [funext h]
  exact (Function.hasTemperateGrowth_norm_sq _).comp L.toContinuousLinearMap.hasTemperateGrowth

lemma IsPosQuad.linear_bound (hq : IsPosQuad q) (a : ℝ) :
    ∃ b, ∀ x, a * ‖x‖ ≤ b + q x := by
  obtain ⟨L, h⟩ := hq.exists_equivL
  let C := ‖L.symm.toContinuousLinearMap‖
  refine ⟨(|a| * C/2)^2, fun x ↦ ?_⟩
  have hL : ‖x‖ ≤ C * ‖L x‖ := by simpa using L.symm.toContinuousLinearMap.le_opNorm (L x)
  refine (mul_le_mul (le_abs_self a) hL (norm_nonneg _) (abs_nonneg _)).trans ?_
  rw [h]
  nlinarith [sq_nonneg (|a| * C/2 - ‖L x‖)]

/-- Gaussian as an element of Schwartz space. -/
def IsPosQuad.gauss (hq : IsPosQuad q) : 𝓢(E, ℂ) :=
  expSchwartz (f := fun x ↦ ((-π * q x : ℝ) : ℂ)) (by
    have := hq.hasTemperateGrowth
    fun_prop) (by
    obtain ⟨b, h⟩ := hq.linear_bound 1
    refine ⟨π, Real.pi_pos, π * b, fun x ↦ ?_⟩
    rw [Complex.ofReal_re]
    nlinarith [h x, Real.pi_pos])

@[simp] lemma IsPosQuad.gauss_apply (hq : IsPosQuad q) (x : E) :
    hq.gauss x = (Real.exp (-π * q x) : ℂ) := (Complex.ofReal_exp _).symm

lemma IsPosQuad.gauss_mem (hq : IsPosQuad q) : hq.gauss ∈ gaussSubmodule q :=
  ⟨_, IsRealPoly.const 1, by simp⟩

end OAI.Analysis.Langlands
