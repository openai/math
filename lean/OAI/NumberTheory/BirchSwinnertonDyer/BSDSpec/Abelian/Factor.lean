module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Frobenius and Euler factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Prolong

variable (v : FPlace K)


lemma q_eq : q v.toPrime = v.q := v.q_eq.symm

lemma dvd_q_iff (ℓ : Nat.Primes) : ℓ.val ∣ q v.toPrime ↔ ℓ = v.p := by
  rw [q_eq, v.q_eq_p_pow]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.2 v.p.2).mp (ℓ.2.dvd_of_dvd_pow h))
  · rintro rfl
    exact dvd_pow_self _ (v.inertiaDeg_pos ℚ).ne'

open scoped LocalNorm in
def canon : Prolong v.toPrime where
  abs := v.absClosure
  nonarch := by
    intro x y
    simp only [v.absClosure_apply, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  above x := by
    rw [v.absClosure_algebraMap]
    exact v.norm_le_one_iff x
  normalization p hp := ((dvd_q_iff v p).mp hp).symm ▸ v.absClosure_p

variable (w : Prolong v.toPrime)

lemma conjugate_finite {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ∃ σ : GalAbs K, ∀ x, w.abs (i x) = v.absClosure (σ (i x)) := by
  obtain ⟨u, hu⟩ := FPlace.exists_abs
    (w.abs.comp i.toRingHom.injective)
    (by
      intro x y
      change w.abs (i (x+y)) ≤ _
      rw [map_add]; exact w.nonarch _ _)
    v.p (by
      change w.abs (i _) = _
      rw [map_natCast]; exact w.normalization v.p ((dvd_q_iff _ _).mpr rfl))
  have H (x) : u.abs x = w.abs (i x) := DFunLike.congr_fun hu x
  have Hle (x : K) : (u.below K).abs x ≤ 1 ↔ v.abs x ≤ 1 := by
    rw [← u.abs_algebraMap, H, i.commutes, w.above]
    exact (v.norm_le_one_iff x).symm
  have Hlt (x : K) : (u.below K).abs x < 1 ↔ v.abs x < 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← one_lt_inv₀ ((u.below K).abs.pos hx), ← one_lt_inv₀ (v.abs.pos hx),
      ← map_inv₀, ← map_inv₀, ← not_le, Hle, not_le]
  obtain ⟨j,hj⟩ := v.exists_over (w := u) (by
    apply FPlace.asIdeal_injective
    ext x
    rw [← FPlace.abs_lt_one_iff_mem, ← FPlace.abs_lt_one_iff_mem, Hlt])
  obtain ⟨σ,e⟩ := exists_gal_postcomp i j
  exact ⟨σ, fun x => by rw [e, ← H, ← hj, v.abs_over]⟩

open Set in
lemma conjugate : ∃ σ : GalAbs K, ∀ x, w.abs x = v.absClosure (σ x) := by
  let T (x) := {σ : GalAbs K | w.abs x = v.absClosure (σ x)}
  have hc (x) : IsClosed (T x) := by
    let : TopologicalSpace (AlgebraicClosure K) := ⊥
    have : DiscreteTopology (AlgebraicClosure K) := ⟨rfl⟩
    exact isClosed_eq continuous_const
      ((continuous_of_discreteTopology (f := v.absClosure)).comp (gal_continuous_eval x))
  have hf (s : Finset _) : (univ ∩ ⋂ x ∈ s, T x).Nonempty := by
    let L := IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
    have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x)
    let := NumberField.of_module_finite K L
    obtain ⟨σ,h⟩ := conjugate_finite v w L.val
    exact ⟨σ,trivial,mem_iInter₂.mpr fun x hx =>
      h ⟨x,IntermediateField.subset_adjoin K _ hx⟩⟩
  obtain ⟨σ,_,h⟩ := isCompact_univ.inter_iInter_nonempty T hc hf
  exact ⟨σ,mem_iInter.mp h⟩

section
variable {σ : GalAbs K} (h : ∀ x, w.abs x = v.absClosure (σ x)) (τ : GalAbs K)
include h

lemma decomposition_iff :
    w.Decomposition τ ↔ σ * τ * σ⁻¹ ∈ v.decomp := by
  conv_rhs => rw [v.mem_decomp_iff, Function.Surjective.forall σ.surjective]
  simp [Decomposition, h]

lemma inertia_iff :
    w.Inertia τ ↔ σ * τ * σ⁻¹ ∈ v.inertia := by
  rw [Inertia, decomposition_iff v w h, v.mem_inertia_iff]
  apply and_congr_right
  intro _
  conv_rhs => rw [Function.Surjective.forall σ.surjective]
  simp [h]

lemma arithmetic_iff :
    w.Arithmetic τ ↔ σ * τ * σ⁻¹ * v.arithFrob⁻¹ ∈ v.inertia := by
  have h' := v.mul_arithFrob_pow_inv_mem_iff (σ * τ * σ⁻¹) 1
  simp only [pow_one] at h'
  rw [Arithmetic, decomposition_iff v w h, h', q_eq]
  apply and_congr_right
  intro _
  conv_rhs => rw [Function.Surjective.forall σ.surjective]
  simp [h]

end

lemma exists_arithmetic : ∃ τ, w.Arithmetic τ := by
  obtain ⟨σ,h⟩ := conjugate v w
  refine ⟨σ⁻¹ * v.arithFrob * σ, (arithmetic_iff v w h _).mpr ?_⟩
  convert v.inertia.one_mem using 1
  group

lemma canon_arithmetic : (canon v).Arithmetic v.arithFrob :=
  (arithmetic_iff v _ (σ := 1) (fun _ => rfl) _).mpr (by simp)

lemma canon_inertia (τ) : (canon v).Inertia τ ↔ τ ∈ v.inertia := by
  rw [inertia_iff v _ (σ := 1) (fun _ => rfl)]
  simp

end Prolong

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (v : FPlace K) (ρ : Representation ℂ (GalAbs K) V)


theorem isFactor_canon :
    IsFactor v.toPrime ρ (frobPoly true ρ v).reverse := by
  refine ⟨inferInstance, ?_⟩
  intro w τ hτ
  obtain ⟨σ,h⟩ := Prolong.conjugate v w
  let W := (inertiaSpace ρ v.inertia).comap (ρ σ)
  let e : V ≃ₗ[ℂ] V :=
    { ρ σ with invFun := ρ (σ⁻¹), left_inv := ρ.inv_self_apply σ, right_inv := ρ.self_inv_apply σ }
  let f : W ≃ₗ[ℂ] inertiaSpace ρ v.inertia := e.ofSubmodule' _
  refine ⟨W, f.symm.conj (frobOp true ρ v), ?_, ?_, ?_⟩
  · intro x
    rw [Submodule.mem_comap, mem_inertiaSpace]
    simp_rw [Prolong.inertia_iff v w h]
    conv_lhs => rw [Function.Surjective.forall (MulAut.conj σ).surjective]
    simp only [MulAut.conj_apply, map_mul, Module.End.mul_apply, Representation.inv_self_apply]
    have hi : Function.Injective (ρ σ) := e.injective
    simp [hi.eq_iff]
  · intro x
    rw [Prolong.arithmetic_iff v w h] at hτ
    have he := (mem_inertiaSpace _ _).mp x.prop _ hτ
    simp only [map_mul, Module.End.mul_apply] at he
    apply e.injective at he
    exact (ρ.inv_self_apply τ _).symm.trans (congrArg (ρ (τ⁻¹)) he)
  · rw [LinearEquiv.charpoly_conj, frobPoly_eq]

theorem isFactor_iff (D : Polynomial ℂ) :
    IsFactor v.toPrime ρ D ↔ D = (frobPoly true ρ v).reverse := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ isFactor_canon v ρ⟩
  obtain ⟨_,h⟩ := h
  obtain ⟨W,f,hW,hf,e⟩ := h _ _ (Prolong.canon_arithmetic v)
  have : W = inertiaSpace ρ v.inertia := by
    ext; simp [hW, Prolong.canon_inertia]
  subst W
  have he : f = frobOp true ρ v := LinearMap.ext fun x => Subtype.ext (hf x)
  rw [e, he, frobPoly_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
