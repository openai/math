module

public import OAI.CategoryTheory.Langlands.AntiUnit

/-!
# Duality on exponent spaces from covariance
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.AntiUnit

open Analysis.Langlands NumberTheory.Langlands

open scoped InnerProductSpace ComplexConjugate

variable {V W : HilbRep (Multiplicative ℝ)}
    (D : V ≃ₗᵢ⋆[ℂ] W)

def Covariant : Prop :=
  ∀ x v w, ⟪D (V.ρ x v), W.ρ x w⟫_ℂ = timeExp 1 x * ⟪D v, w⟫_ℂ

variable (hp : Covariant D)
include hp

lemma cov_symm : Covariant D.symm := by
  intro x w v
  rw [inner_symm, inner_symm, hp]

lemma orthogonal {s t : ℂ} (hne : s + t ≠ 1) {v w}
    (hv : v ∈ V.exponent s) (hw : w ∈ W.exponent t) :
    ⟪D v, w⟫_ℂ = 0 := by
  by_contra hn
  apply hne
  apply timeExp_injective
  ext x
  apply mul_right_cancel₀ hn
  rw [← hp, V.mem_exponent.mp hv x, W.mem_exponent.mp hw x,
    D.map_smulₛₗ, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [timeExp_apply, add_mul, Complex.exp_add]

variable {a b : ℝ}

lemma exponent_mem (ha : V.HasWeight a)
    {s : ℂ} {v : V} (hv : v ∈ V.exponent s) :
    D v ∈ W.exponent (1-s) := by
  by_cases h : V.exponent s = ⊥
  · have : v = 0 := by simpa [h] using hv
    simp [this]
  have hs := ha.re_eq h
  apply W.mem_exponent.mpr
  intro x
  have hne : timeExp s x ≠ 0 := Complex.exp_ne_zero _
  let U : V →ₗᵢ[ℂ] V :=
    { toLinearMap := (timeExp s x)⁻¹ • (V.ρ x).toLinearMap
      norm_map' := fun y => by
        change ‖(timeExp s x)⁻¹ • V.ρ x y‖ = _
        rw [norm_smul, ha x]
        simp [timeExp_apply, Complex.norm_exp, hs] }
  have he y : V.ρ x y = timeExp s x • U y :=
    (smul_inv_smul₀ hne _).symm
  have hv' : U v = v := smul_right_injective _ hne
    ((he v).symm.trans (V.mem_exponent.mp hv x))
  refine ext_inner_left ℂ (fun w => ?_)
  obtain ⟨y,rfl⟩ := D.surjective w
  obtain ⟨y,rfl⟩ : ∃ z, V.ρ x z = y := ⟨V.ρ x⁻¹ y, by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
  have hy : ⟪U y, v⟫_ℂ = ⟪y, v⟫_ℂ := by simpa [hv'] using U.inner_map_map y v
  rw [hp, inner_smul_right, inner_D, inner_D, he, inner_smul_left, hy, map_mul,
    starRingEnd_self_apply, ← mul_assoc]
  simp only [timeExp_apply, ← Complex.exp_add, ← add_mul, sub_add_cancel]

lemma exponent_iff (ha : V.HasWeight a) (hb : W.HasWeight b)
    (s : ℂ) (v : V) :
    v ∈ V.exponent s ↔ D v ∈ W.exponent (1-s) := by
  refine ⟨exponent_mem D hp ha, fun h => ?_⟩
  simpa using exponent_mem D.symm (cov_symm D hp) hb h

theorem perfect_exp (ha : V.HasWeight a) (hb : W.HasWeight b)
    (s : ℂ) {n : ℂ} (hn : n ≠ 0) :
    Perfect (fun (v : V.exponent s) (w : W.exponent (1-s)) =>
      n * ⟪D v.val, w.val⟫_ℂ) :=
  @perfect _ _ _ _ _ _
    (restrict D (V.exponent s) (W.exponent (1-s)) (exponent_iff D hp ha hb s))
    ((W.isClosed_exponent _).completeSpace_coe) ((V.isClosed_exponent _).completeSpace_coe)
    _ hn

end OAI.CategoryTheory.Langlands.AntiUnit
