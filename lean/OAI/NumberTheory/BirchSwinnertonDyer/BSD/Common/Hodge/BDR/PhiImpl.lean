module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.PhiSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.STPolynomial

/-!
# Constructing crystalline Frobenius
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

variable {p : Nat.Primes}

lemma extend_cris {F : ACris p →+* ACris p} (hF : ACris.LiftPhi F) :
    ∃ C : BCris p →ₐ[ℚ_[p]] BCris p,
      ∀ x, C (algebraMap _ _ x) = algebraMap _ _ (F x) := by
  let f := (algebraMap _ (BCris p)).comp F
  have hf : IsUnit (f (ACris.t p)) := by
    rw [RingHom.comp_apply, hF.map_t, map_mul, map_natCast]
    exact (natUnits ℚ_[p] _ p.2.ne_zero).mul (BCris.isUnit_t p)
  exact ⟨⟨BCris.lift f hf, BCris.lift_qp f hf (fun z => by
    rw [RingHom.comp_apply, commutes_padic F, ← IsScalarTower.algebraMap_apply])⟩,
    BCris.lift_acris f hf⟩

lemma extend_st (C : BCris p →ₐ[ℚ_[p]] BCris p) :
    ∃ S : BST p →ₐ[ℚ_[p]] BST p,
      (∀ x, S (algebraMap _ _ x) = algebraMap _ _ (C x)) ∧
      S (BST.lambda p) = (p : BST p) * BST.lambda p := by
  let f := (algebraMap _ (BST p)).comp C.toRingHom
  have hf (z : ℚ_[p]) : f (algebraMap _ _ z) = algebraMap _ _ z := by
    change algebraMap _ _ (C _) = _
    rw [C.commutes, ← IsScalarTower.algebraMap_apply]
  exact ⟨⟨BST.lift f ((p : BST p) * BST.lambda p), BST.lift_qp f hf _⟩,
    BST.lift_cris f _, BST.lift_lambda f _⟩

lemma extend_linear (S : BST p →ₐ[ℚ_[p]] BST p) :
    ∃ E : BDR p →ₗ[ℚ_[p]] BDR p,
      ∀ x, E (algebraMap _ _ x) = algebraMap _ _ (S x) := by
  let i := (IsScalarTower.toAlgHom ℚ_[p] (BST p) (BDR p)).toLinearMap
  obtain ⟨j,hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (BST.inj p))
  refine ⟨i.comp (S.toLinearMap.comp j), fun x => ?_⟩
  exact congrArg (i ∘ S) (DFunLike.congr_fun hj x)

lemma equivariant {F : ACris p →+* ACris p} (hF : ACris.LiftPhi F)
    {S : BST p →ₐ[ℚ_[p]] BST p}
    (h : ∀ x, S (algebraMap _ _ x) = algebraMap _ _ (F x))
    (hl : S (BST.lambda p) = (p : BST p) * BST.lambda p)
    (g : Gp p) (x : BST p) : S (g • x) = g • S x := by
  let σ := MulSemiringAction.toRingHom _ (BST p) g
  refine DFunLike.congr_fun (BST.hom_ext (S.toRingHom.comp σ) (σ.comp S.toRingHom) ?_ ?_) x
  · intro y
    change S (g • _) = g • S _
    rw [← algebraMap.smul', h, h, hF.map_smul, algebraMap.smul']
  change S (g • _) = g • S _
  have hp : g • (p : BST p) = (p : BST p) := map_natCast σ _
  rw [hl, smul_mul', hp, BST.smul_lambda,
    BCris.t, ← IsScalarTower.algebraMap_apply, ← algebraMap_smul ℚ_[p],
    map_add, hl, map_smul, h, hF.map_t, map_mul, map_natCast,
    mul_add, mul_smul_comm]

lemma mem_crisPlus_of_map_acris {E : BDR p →ₗ[ℚ_[p]] BDR p}
    (h : ∀ x ∈ acris p, E x ∈ acris p) {x : BDR p} (hx : x ∈ crisPlus p) :
    E x ∈ crisPlus p := by
  obtain ⟨n,hn⟩ := (mem_crisPlus _).mp hx
  have hh (y : BDR p) : y * (p : BDR p)^n = (p : ℚ_[p])^n • y := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  exact (mem_crisPlus _).mpr ⟨n, by rw [hh, ← map_smul, ← hh]; exact h _ hn⟩

public theorem phi_exists_impl (p : Nat.Primes) : ∃ E, IsPhi p E := by
  obtain ⟨F,hF⟩ := ACris.exists_phi p
  obtain ⟨C,hC⟩ := extend_cris hF
  obtain ⟨S,hS,hl⟩ := extend_st C
  obtain ⟨E,hE⟩ := extend_linear S
  have hSF (x : ACris p) : S (algebraMap _ _ x) = algebraMap _ _ (F x) := by
    rw [IsScalarTower.algebraMap_apply _ (BCris p), hS, hC, ← IsScalarTower.algebraMap_apply]
  have hEF (x : ACris p) : E (algebraMap _ _ x) = algebraMap _ _ (F x) := by
    rw [IsScalarTower.algebraMap_apply _ (BST p), hE, hSF, ← IsScalarTower.algebraMap_apply]
  have hA (x : BDR p) (hx : x ∈ acris p) : E x ∈ acris p := by
    obtain ⟨x,rfl⟩ := (mem_acris_iff p _).mp hx
    rw [hEF]; exact ACris.mem p _
  refine ⟨E, ?_⟩
  constructor
  · simpa using hE 1
  · intro x y hx hy
    obtain ⟨x,rfl⟩ := (mem_st_iff _ _).mp hx
    obtain ⟨y,rfl⟩ := (mem_st_iff _ _).mp hy
    rw [← map_mul, hE, hE, hE, map_mul, map_mul]
  · intro g x hx
    obtain ⟨x,rfl⟩ := (mem_st_iff _ _).mp hx
    rw [← algebraMap.smul', hE, hE, equivariant hF hSF hl, algebraMap.smul']
  · exact hA _
  · exact mem_crisPlus_of_map_acris hA
  · intro x hx
    obtain ⟨x,rfl⟩ := (mem_cris_iff _ _).mp hx
    rw [IsScalarTower.algebraMap_apply _ (BST p), hE, hS, ← IsScalarTower.algebraMap_apply]
    exact BCris.mem p _
  · intro x hx
    obtain ⟨x,rfl⟩ := (mem_st_iff _ _).mp hx
    rw [hE]; exact BST.mem p _
  · intro x
    rw [IsScalarTower.algebraMap_apply _ (ACris p), hEF, hF, ← IsScalarTower.algebraMap_apply]
  · rw [← ACris.algebraMap_t, hEF, hF.map_t, map_mul, map_natCast]
  · rw [← BST.algebraMap_lambda, hE, hl, map_mul, map_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
