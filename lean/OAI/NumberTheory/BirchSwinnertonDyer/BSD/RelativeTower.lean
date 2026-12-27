module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Relative decomposition and inertia in towers

Compatibility both for `restrictNormal` (passing to subextensions over the
same base) and `restrictScalars` (changing the base). Frobenius convention:
arithmetic. In `FPlace.restrictScalars_frobOver`, the exponent is the
residue degree for the change in base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open GalAbs NumberField

section Quotient

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [Normal K L] [Normal K M]

variable (L) (a : M →ₐ[K] AlgebraicClosure K)

lemma GalAbs.restrictNormal_quotient (σ : GalAbs K) :
    (quotient a σ).restrictNormal L =
      quotient (a.comp (IsScalarTower.toAlgHom K L M)) σ := by
  ext x
  apply (a.comp (IsScalarTower.toAlgHom K L M)).injective
  refine Eq.trans ?_ (quotient_apply _ σ x).symm
  change a (algebraMap L M _) = σ (a (algebraMap L M x))
  rw [AlgEquiv.restrictNormal_commutes, quotient_apply]

lemma GalAbs.map_restrictNormal_quotient (S : Subgroup (GalAbs K)) :
    (S.map (quotient a).toMonoidHom).map (AlgEquiv.restrictNormalHom L) =
      S.map (quotient (a.comp (IsScalarTower.toAlgHom K L M))).toMonoidHom := by
  rw [Subgroup.map_map]
  exact congrArg (fun f => S.map f)
    (MonoidHom.ext (restrictNormal_quotient L a))

end Quotient

variable {K : Type} [Field K] [NumberField K]
  {L : Type} [Field L] [NumberField L] [Places L]
  {M : Type} [Field M] [NumberField M] [Places M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
section Restrict

variable (K L) [IsGalois K L] [IsGalois K M]

lemma Place.map_stabilizer (w : Place M) :
    (MulAction.stabilizer Gal(M/K) w).map (AlgEquiv.restrictNormalHom L) =
      MulAction.stabilizer Gal(L/K) (w.below L) := by
  let := Places.canonical K
  obtain ⟨v,hv⟩ : ∃ v : Place K, w.below K = v := ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := v.exists_over hv
  rw [below_over_tower]
  change Subgroup.map _ ((v.over a).decompOver K) = Place.decompOver _ _
  rw [← map_decomp, ← map_decomp, map_restrictNormal_quotient]

lemma FPlace.map_decompOver (w : FPlace M) :
    (w.decompOver K).map (AlgEquiv.restrictNormalHom L) =
      (w.below L).decompOver K := by
  rw [← Place.decompOver_fin, ← Place.decompOver_fin]
  exact Place.map_stabilizer K L _

lemma FPlace.map_inertiaOver (w : FPlace M) :
    (w.inertiaOver K).map (AlgEquiv.restrictNormalHom L) =
      (w.below L).inertiaOver K := by
  let := Places.canonical K
  obtain ⟨v,hv⟩ : ∃ v : FPlace K, w.below K = v := ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := v.exists_over hv
  rw [below_over_tower, ← map_inertia, ← map_inertia, map_restrictNormal_quotient]

lemma IPlace.restrictNormal_conjOver (w : IPlace M) :
    (w.conjOver K).restrictNormal L = (w.below L).conjOver K := by
  let := Places.canonical K
  obtain ⟨v,hv⟩ : ∃ v : IPlace K, w.below K = v := ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := v.exists_over hv
  rw [below_over_tower, ← quotient_conj, ← quotient_conj, restrictNormal_quotient]

namespace FPlace

variable (w : FPlace M)

lemma restrictNormal_isArithFrobAt (σ : Gal(M/K)) (h : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    IsArithFrobAt (𝓞 K) (σ.restrictNormal L) (w.below L).asIdeal := by
  let := Places.canonical K
  rw [isArithFrobAt_iff] at h ⊢
  intro x
  rw [below_below, asIdeal_below, Ideal.mem_under, map_sub, map_pow]
  have e : algebraMap (𝓞 L) (𝓞 M) (σ.restrictNormal L • x) =
      σ • algebraMap (𝓞 L) (𝓞 M) x :=
    Subtype.ext (σ.restrictNormal_commutes L x)
  rw [e]
  exact h _

lemma restrictNormal_frobOver_spec :
    IsArithFrobAt (𝓞 K) ((w.frobOver K).restrictNormal L) (w.below L).asIdeal :=
  w.restrictNormal_isArithFrobAt K L _ (w.frobOver_spec K)

lemma restrictNormal_frobOver :
    (w.frobOver K).restrictNormal L * ((w.below L).frobOver K)⁻¹ ∈
      (w.below L).inertiaOver K :=
  IsArithFrobAt.mul_inv_mem_inertia (w.restrictNormal_frobOver_spec K L)
    ((w.below L).frobOver_spec K)

end FPlace
end Restrict

section Comap
variable (K L)
omit [NumberField K] [NumberField L] [Places L]

lemma Place.comap_stabilizer (w : Place M) :
    (MulAction.stabilizer Gal(M/K) w).comap (AlgEquiv.restrictScalarsHom K) =
      MulAction.stabilizer Gal(M/L) w := by
  ext σ
  change σ.restrictScalars K • w = w ↔ _
  rw [restrictScalars_smul]
  rfl

lemma FPlace.comap_decompOver (w : FPlace M) :
    (w.decompOver K).comap (AlgEquiv.restrictScalarsHom K) = w.decompOver L := by
  rw [← Place.decompOver_fin, ← Place.decompOver_fin]
  exact Place.comap_stabilizer K L _

lemma FPlace.comap_inertiaOver (w : FPlace M) :
    (w.inertiaOver K).comap (AlgEquiv.restrictScalarsHom K) = w.inertiaOver L := by
  ext σ
  rfl

end Comap

namespace FPlace

variable (K L) (w : FPlace M) [IsGalois K M]

lemma frobOver_pow [Places K] (n : ℕ) (x : 𝓞 M) :
    (w.frobOver K ^ n) • x - x ^ ((w.below K).q ^ n) ∈ w.asIdeal := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul]
    have h := (isArithFrobAt_iff _ _).mp (w.frobOver_spec K) ((w.frobOver K ^ n) • x)
    rw [← Ideal.Quotient.eq] at h ih ⊢
    rw [h, map_pow, map_pow (Ideal.Quotient.mk _) (x ^ _), ih]

omit [NumberField K] [IsGalois K M] in
lemma mul_inv_mem_inertiaOver_iff (σ τ : Gal(M/K)) :
    σ * τ⁻¹ ∈ w.inertiaOver K ↔ ∀ x : 𝓞 M, σ • x - τ • x ∈ w.asIdeal := by
  change (∀ x : 𝓞 M, (σ * τ⁻¹) • x - x ∈ w.asIdeal) ↔ _
  constructor
  · intro h x
    simpa only [mul_smul, inv_smul_smul] using h (τ • x)
  · intro h x
    simpa only [mul_smul, smul_inv_smul] using h (τ⁻¹ • x)

lemma mul_frobOver_pow_inv_mem_iff [Places K] (σ : Gal(M/K)) (n : ℕ) :
    σ * (w.frobOver K ^ n)⁻¹ ∈ w.inertiaOver K ↔
      ∀ x : 𝓞 M, σ • x - x ^ ((w.below K).q ^ n) ∈ w.asIdeal := by
  rw [mul_inv_mem_inertiaOver_iff]
  exact forall_congr' fun x => by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.eq,
      Ideal.Quotient.eq.mpr (w.frobOver_pow K n x)]

variable [IsGalois L M]

lemma restrictScalars_frobOver :
    (w.frobOver L).restrictScalars K * (w.frobOver K ^ (w.below L).inertiaDeg K)⁻¹ ∈
      w.inertiaOver K := by
  let := Places.canonical K
  rw [mul_frobOver_pow_inv_mem_iff, ← w.below_below K L, ← q_eq_pow]
  exact (isArithFrobAt_iff _ _).mp (w.frobOver_spec L)

end FPlace

lemma IPlace.restrictScalars_conjOver (K : Type) [Field K] [Algebra K L] [Algebra K M]
    [IsScalarTower K L M] [IsGalois L M] (w : IPlace M) (h : (w.below L).IsReal) :
    (w.conjOver L).restrictScalars K = w.conjOver K :=
  Eq.symm (conjAt_eq (show ComplexEmbedding.IsConj w.complexEmbedding
    ((w.conjOver L).restrictScalars K) from isConj_conjOver h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
