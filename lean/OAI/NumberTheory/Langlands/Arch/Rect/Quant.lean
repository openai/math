module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectBounds
public import OAI.NumberTheory.Langlands.IwasawaWeight
public import OAI.Analysis.Langlands.SchwartzNorm
import OAI.Analysis.Langlands.SchwartzAffine
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas
import OAI.NumberTheory.Langlands.LocalChar.Exponent
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Rectangular kernel: quantitative setup and notation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

section

/-!
## Additional kernel estimates (internal interface)
-/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}

/-- Diagonal weight of Iwasawa component. -/
def H : MGL n K → ℝ :=
  iwasawaExtend diagWeight

private lemma H_ext (a b : Fin n → Kˣ) (h : ∀ i, uvol (a i) = uvol (b i)) :
    diagWeight a = diagWeight b := by
  simp [diagWeight, h]

lemma H_eq (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K) :
    H (u.val * diag a * k.val) = diagWeight a :=
  iwasawaExtend_apply _ H_ext _ _ _

lemma H_one : H (1 : MGL n K) = 1 := by
  simpa [diagWeight] using H_eq (K := K) (n := n) 1 1 1

lemma one_le_H (g : MGL n K) : 1 ≤ H g := one_le_diagWeight _

lemma H_pos (g : MGL n K) : 0 < H g := diagWeight_pos _

@[fun_prop] lemma continuous_H : Continuous (H (n := n) (K := K)) :=
  continuous_iwasawaExtend _ H_ext continuous_diagWeight

variable [IsArch K] [MeasurableSpace K] [BorelSpace K]

/-- Quantitative supplements. -/
structure Quant (m : ℕ) (ψ : AddCharacter K) : Prop where
  rapid_A (M : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Φ : 𝓢(Mat m K, ℂ)) h,
      ‖A ψ Φ h 1‖ * H h ^ M ≤ C * schwartzBound N Φ * iwasawaWeight 1 h
  bound_dAbs (b : ℝ) (χ : LocalChar K) :
    ∃ N : ℕ, ∀ W, Input m ψ b W → ∀ g, ∃ C : ℝ, 0 ≤ C ∧ ∀ Φ,
      dAbs ψ Φ W χ g ≤ C * schwartzBound N Φ

class Bounds : Prop extends HasEstimates where
  quant {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] [MeasurableSpace K]
      [BorelSpace K] (m : ℕ) {ψ : AddCharacter K} (h : ψ ≠ 1) :
    Quant m ψ

export Bounds (quant)

end

section

/-!
## Scalar factors and their growth
-/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}

/-- A determinant twist. -/
def twist (χ : LocalChar K) (s : ℂ) : MGL n K →* ℂ where
  toFun g := χ (det g) * nu s g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, Units.val_mul, map_mul, mul_mul_mul_comm]

lemma twist_apply (χ : LocalChar K) (s : ℂ) (g : MGL n K) :
    twist χ s g = χ (det g) * nu s g := rfl

@[fun_prop]
lemma continuous_twist (χ : LocalChar K) (s : ℂ) :
    Continuous (twist (n := n) χ s) := by
  change Continuous (fun g : MGL n K => χ (det g) * nu s g)
  fun_prop

/-- Outer twist. -/
abbrev zeta (m : ℕ) (χ : LocalChar K) : MGL (m+1) K →* ℂ :=
  twist χ (m / 2)

/-- Inner twist. -/
abbrev cost (m : ℕ) (χ : LocalChar K) : MGL m K →* ℂ :=
  twist χ⁻¹ (-((m+1)/2))

lemma det_le_H (g : MGL n K) : detNorm g ≤ H g ∧ (detNorm g)⁻¹ ≤ H g := by
  obtain ⟨u,a,k,rfl⟩ := iwasawa g
  have hu : detNorm u.val = 1 := by
    change uvol (det u.val) = _
    rw [det_of_mem_unip u.2, map_one]
  rw [H_eq, map_mul, detNorm_of_mem_maxK k.2, mul_one, map_mul, hu, one_mul]
  change uvol (det (diag a)) ≤ _ ∧ (uvol (det (diag a)))⁻¹ ≤ _
  rw [det_diag, map_prod, ← Finset.prod_inv_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => (uvol_pos _).le) (fun _ _ => le_max_left ..),
    Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (uvol_pos _).le)
      (fun _ _ => le_max_right ..)⟩

lemma twist_le (n : ℕ) (χ : LocalChar K) (s : ℂ) :
    ∃ d : ℕ, ∀ g : MGL n K, ‖twist χ s g‖ ≤ H g ^ d := by
  let t := χ.exponent + s.re
  obtain ⟨d,hd⟩ := exists_nat_ge |t|
  refine ⟨d, fun g => ?_⟩
  rw [twist_apply, norm_mul, χ.norm_apply, norm_nu]
  change detNorm g ^ χ.exponent * _ ≤ _
  rw [← Real.rpow_add (detNorm_pos _), ← Real.rpow_natCast]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_H g) hd)
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact Real.rpow_le_rpow (detNorm_pos _).le (det_le_H g).1 h

  · rw [abs_of_nonpos h]
    apply le_trans _ (Real.rpow_le_rpow (inv_nonneg.mpr (detNorm_pos _).le)
      (det_le_H g).2 (neg_nonneg.mpr h))
    rw [Real.inv_rpow (detNorm_pos _).le, Real.rpow_neg (detNorm_pos _).le, inv_inv]

lemma twist_decay_bound (n : ℕ) (χ : LocalChar K) (b : ℝ) :
    ∃ d : ℕ, ∀ W : MGL n K → ℂ, Decay b W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h, ‖W h * cost n χ h‖ ≤ C * H h ^ d := by
  obtain ⟨i,hi⟩ := exists_nat_gt (b + n)
  obtain ⟨j,hj⟩ := twist_le n χ⁻¹ (-((n+1)/2))
  refine ⟨i+j, fun W hW => ?_⟩
  obtain ⟨C,hC,hw⟩ := hW.crude hi 0
  refine ⟨C,hC,fun h => ?_⟩
  rw [norm_mul, pow_add, ← mul_assoc]
  have := H_pos h
  refine mul_le_mul ?_ (hj h) (norm_nonneg _) (by positivity)
  obtain ⟨u,a,k,rfl⟩ := iwasawa h
  rw [H_eq]
  simpa using hw u a k

variable [IsArch K] [MeasurableSpace K] [BorelSpace K]

lemma dFn_eq (ψ : AddCharacter K) (Φ : 𝓢(Mat n K, ℂ)) (W χ g h) :
    dFn ψ Φ W χ g h = zeta n χ g * ((W h * cost n χ h) * A ψ Φ h g) := by
  have he : (χ⁻¹ (det h) : ℂ) = (χ (det h) : ℂ)⁻¹ := Units.val_inv_eq_inv_val _
  simp only [dFn, zeta, cost, twist_apply, he]

end

section

/-! ## Pullback -/

abbrev Test (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :=
  𝓢(Mat m K, ℂ)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

/-- Right action. -/
def shift (h : MGL m K) (g : MGL (m+1) K) : Mat m K ≃L[ℝ] Mat m K :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun X := (h⁻¹).val * X * g.val
    invFun X := h.val * X * (g⁻¹).val
    left_inv X := by
      dsimp only
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc,
        Units.mul_inv, Matrix.mul_one]
    right_inv X := by
      dsimp only
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one]
    map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

/-- Pullback. -/
def pull (h : MGL m K) (g : MGL (m+1) K) : Test m K →L[ℂ] Test m K :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shift h g)

lemma pull_apply (h : MGL m K) (g : MGL (m+1) K) (Φ) (X) :
    pull h g Φ X = Φ ((h⁻¹).val * X * g.val) := rfl

lemma pull_one (Φ : Test m K) : pull 1 1 Φ = Φ := by ext; simp [pull_apply]

lemma pull_mul (h h' : MGL m K) (g g' : MGL (m+1) K) (Φ) :
    pull (h*h') (g*g') Φ = pull h g (pull h' g' Φ) := by
  ext
  simp only [pull_apply, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

@[fun_prop]
lemma continuous_pull {S : Type*} [TopologicalSpace S]
    {h : S → MGL m K} {g : S → MGL (m+1) K} {Φ : S → Test m K}
    (hh : Continuous h) (hg : Continuous g) (hc : Continuous Φ) :
    Continuous (fun s => pull (h s) (g s) (Φ s)) := by
  have he : Continuous (fun s => (shift (h s) (g s)).toContinuousLinearMap) := by
    erw [continuous_clm_apply]
    intro X
    change Continuous (fun s => ((h s)⁻¹).val * X * (g s).val)
    fun_prop
  exact continuous_iff_continuousAt.mpr fun s =>
    tendsto_schwartz_comp_equiv (he.tendsto s) (hc.tendsto s)

end

end OAI.NumberTheory.Langlands.Arch.Rect
