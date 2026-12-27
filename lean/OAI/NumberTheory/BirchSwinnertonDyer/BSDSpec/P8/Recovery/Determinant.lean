module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import Mathlib.LinearAlgebra.Transvection.Basic


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
noncomputable section
open BSD BSD.Common

namespace Multiplier
open LinearMap Module
open LinearMap (det)

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : V ≃ₗ[k] Dual k V)

omit [FiniteDimensional k V] in
lemma skew (alt : ∀ x, B x x = 0) (x y : V) : B x y = -B y x :=
  (BilinForm.IsAlt.neg_eq (B₁ := B.toLinearMap) alt y x).symm

/-- If `T+1` is invertible, the determinant follows immediately by
`(T+1)^∗ T = T+1`, star denoting left adjoint for `B`. -/
lemma cancel (T : V →ₗ[k] V) (h : ∀ x y, B (T x) (T y) = B x y)
    (ne : det (T + 1) ≠ 0) : det T = 1 := by
  have adj : (B.symm.toLinearMap ∘ₗ (T + 1).dualMap ∘ₗ B.symm.symm.toLinearMap) ∘ₗ T = T + 1 := by
    refine LinearMap.ext fun x => B.injective ?_
    change B (B.symm _) = B (T x + x)
    rw [B.apply_symm_apply, map_add]
    refine LinearMap.ext fun y => ?_
    change B (T x) (T y + y) = B (T x) y + B x y
    rw [map_add, h, add_comm]
  apply mul_left_cancel₀ ne
  rw [mul_one]
  have := congrArg det adj
  rw [det_comp, det_conj _ B.symm, det_dualMap] at this
  exact this

omit [FiniteDimensional k V] in
lemma mem (T : V →ₗ[k] V) (x : V) : x ∈ ker (T + 1) ↔ T x = -x := add_eq_zero_iff_eq_neg

lemma perturb (alt : ∀ x, B x x = 0) (T : V →ₗ[k] V)
    (h : ∀ x y, B (T x) (T y) = B x y) (hne : ker (T + 1) ≠ ⊥) :
    ∃ S : V →ₗ[k] V, det S = det T ∧ (∀ x y, B (S x) (S y) = B x y) ∧
      ker (S + 1) < ker (T + 1) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨v, hv⟩ : ∃ v, B x v ≠ 0 := by
    by_contra! r
    exact hx0 (B.injective (by rw [map_zero]; exact LinearMap.ext r))
  let U := LinearMap.transvection (B v) v
  have hu (a b) : B (U a) (U b) = B a b := by
    simp only [U, LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, alt]
    rw [skew B alt a v]
    ring
  refine ⟨U ∘ₗ T, ?_, fun a b => (hu _ _).trans (h a b), ?_⟩
  · rw [det_comp, LinearMap.transvection.det, alt, add_zero, one_mul]
  have hx' := (mem _ _).mp hx
  /- Any remaining −1-eigenvector was one already and was unaffected. -/
  have remains (y) (hy : y ∈ ker ((U ∘ₗ T) + 1)) :
      y ∈ ker (T + 1) ∧ B v (T y) = 0 := by
    have e : T y + B v (T y) • v = -y := (mem _ _).mp hy
    have z := congrArg (B x) e
    have a := h x y
    rw [hx', map_neg, LinearMap.neg_apply] at a
    rw [map_add, map_smul, smul_eq_mul, map_neg, ← a, neg_neg, add_eq_left,
      mul_eq_zero] at z
    have hz := z.resolve_right hv
    rw [hz, zero_smul, add_zero] at e
    exact ⟨(mem _ _).mpr e, hz⟩
  refine lt_of_le_not_ge (fun y hy => (remains y hy).1) (fun hle => hv ?_)
  have z := (remains x (hle hx)).2
  rwa [hx', map_neg, skew B alt v x, neg_neg] at z

lemma isometry_det (alt : ∀ x, B x x = 0) (T : V →ₗ[k] V)
    (h : ∀ x y, B (T x) (T y) = B x y) : det T = 1 := by
  induction n : finrank k (ker (T + 1)) using Nat.strong_induction_on generalizing T with
  | h _ ih =>
    by_cases ne : det (T + 1) ≠ 0
    · exact cancel B T h ne
    obtain ⟨S, e, hS, lt⟩ :=
      perturb B alt T h (det_eq_zero_iff_ker_ne_bot.mp (not_ne_iff.mp ne))
    rw [← e]
    exact ih _ (n ▸ Submodule.finrank_lt_finrank_of_lt lt) S hS rfl

lemma split [IsAlgClosed k] (d : ℕ) (hd : finrank k V = 2 * d)
    (alt : ∀ x, B x x = 0) (T : V →ₗ[k] V) (c : k) (ne : c ≠ 0)
    (h : ∀ x y, B (T x) (T y) = c * B x y) : det T = c ^ d := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have e : z⁻¹ ^ 2 = c⁻¹ := by rw [inv_pow, hz]
  have h₁ : det (z⁻¹ • T) = 1 := by
    refine isometry_det B alt _ (fun x y => ?_)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul B, LinearMap.smul_apply,
      map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, e, h,
      inv_mul_cancel_left₀ ne]
  rwa [det_smul, hd, pow_mul, e, inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ ne), eq_comm] at h₁

open scoped TensorProduct

lemma extend (alt : ∀ x, B x x = 0) (T : V →ₗ[k] V) (c : k)
    (h : ∀ x y, B (T x) (T y) = c * B x y)
    (L : Type*) [Field L] [CharZero L] [Algebra k L] :
    ∃ b : L ⊗[k] V ≃ₗ[L] Dual L (L ⊗[k] V), (∀ x, b x x = 0) ∧
      ∀ x y, b (T.baseChange L x) (T.baseChange L y) = algebraMap k L c * b x y := by
  have bc := TensorProduct.isBaseChange k V L
  let b : L ⊗[k] V ≃ₗ[L] Dual L (L ⊗[k] V) :=
    (LinearEquiv.baseChange k L _ _ B).trans bc.toDualBaseChange
  have eval (x y) : b (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap k L (B x y) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    exact (bc.toDualBaseChange_tmul _ _ _).trans (one_mul _)
  refine ⟨b, ?_, ?_⟩
  · have s : -b.toLinearMap.flip = b.toLinearMap := by
      refine bc.algHom_ext _ _ (fun x => bc.algHom_ext _ _ fun y => ?_)
      change -b (1 ⊗ₜ y) (1 ⊗ₜ x) = b (1 ⊗ₜ x) (1 ⊗ₜ y)
      rw [eval, eval, skew B alt x y, map_neg]
    exact fun x => neg_eq_self.mp (LinearMap.congr_fun₂ s x x)
  · have sim : b.toLinearMap.compl₁₂ (T.baseChange L) (T.baseChange L) =
        algebraMap k L c • b.toLinearMap := by
      refine bc.algHom_ext _ _ (fun x => bc.algHom_ext _ _ fun y => ?_)
      change b (1 ⊗ₜ T x) (1 ⊗ₜ T y) = algebraMap k L c * b (1 ⊗ₜ x) (1 ⊗ₜ y)
      rw [eval, eval, h, map_mul]
    exact LinearMap.congr_fun₂ sim

lemma similitude_det [CharZero k] (d : ℕ) (hd : finrank k V = 2 * d)
    (alt : ∀ x, B x x = 0) (T : V →ₗ[k] V) (c : k) (ne : c ≠ 0)
    (h : ∀ x y, B (T x) (T y) = c * B x y) : det T = c ^ d := by
  obtain ⟨b, a, s⟩ := extend B alt T c h (AlgebraicClosure k)
  apply (algebraMap k (AlgebraicClosure k)).injective
  rw [← det_baseChange, map_pow]
  exact split b d (by rw [finrank_baseChange, hd]) a _ _ ((map_ne_zero _).mpr ne) s

end Multiplier

section
variable {K : Type} [Field K] [CharZero K] (A : AV K) (p : Nat.Primes) (g : GalAbs K)

public lemma rational_det :
    LinearMap.det (A.ρV p g) = algebraMap ℤ_[p] ℚ_[p] (cyc K p g).val ^ A.dim := by
  obtain ⟨B, alt, h⟩ := A.exists_symplectic p
  exact Multiplier.similitude_det B A.dim (A.finrank_Vp p) alt _ _
    ((cyc K p g).isUnit.map _).ne_zero (h g)

public lemma lattice_det :
    LinearMap.det (A.ρT p g) = (cyc K p g).val ^ A.dim := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [← LinearMap.det_baseChange, map_pow]
  exact rational_det A p g

public lemma torsion_det :
    LinearMap.det (A.ρₙ p g).toLinearMap = PadicInt.toZMod (cyc K p g).val ^ A.dim := by
  rw [← map_pow, ← lattice_det, ← LinearMap.det_toMatrix (Module.finBasis _ (A.Tp p)) (A.ρT p g),
    RingHom.map_det, A.basisShort_ρₙ, LinearMap.det_toMatrix]

end

/-- A Galois element in the kernel of the cyclotomic character has
determinant 1 on both rational and mod-`p` representations. -/
public lemma polarization_det {K : Type} [Field K] [CharZero K]
    (A : AV K) (p : Nat.Primes) (g : GalAbs K) (h : cyc K p g = 1) :
    LinearMap.det (A.ρV p g) = 1 ∧ LinearMap.det (A.ρₙ p g).toLinearMap = 1 := by
  rw [rational_det, torsion_det, h]
  simp

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
