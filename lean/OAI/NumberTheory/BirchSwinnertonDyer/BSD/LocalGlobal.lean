module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Absolute to finite decomposition groups

The quotient map from an absolute Galois group, associated to a Galois
extension and embedding `a`, sends decomposition and inertia groups onto
their relative counterparts at `v.over a` (`map_decomp`, `map_inertia`).
Also `quotient_arithFrob_spec`, `quotient_conj`, and compatibility
(`quotient_loc`) with the relative identification `galEquiv` of a local
Galois group and a decomposition group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField GalAbs

lemma GalAbs.ker_quotient {F E : Type*} [Field F] [Field E] [Algebra F E] [Normal F E]
    (a : E →ₐ[F] AlgebraicClosure F)
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E) :
    (quotient a).ker = (restrict i).range := by
  rw [quotient_ker_eq a (embedding i)]
  ext σ
  rw [mem_quotient_ker, mem_range_restrict]

section Local

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
  (E : Type*) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]

variable {F E} [IsGalois F E] (a : E →ₐ[F] AlgebraicClosure F)
lemma index_localInertia_image :
    ((localInertia F).map (quotient a).toMonoidHom).index = localDeg F E := by
  rw [← Subgroup.index_comap_of_surjective _ (f := (quotient a).toMonoidHom)
    (quotient_surjective _), Subgroup.comap_map_eq, sup_comm,
    ker_quotient a (lift F E), index_range_restrict_sup_localInertia]

lemma card_localInertia_image :
    Nat.card ((localInertia F).map (quotient a).toMonoidHom) = localRam F E := by
  have := LocalFld.finiteDimensional F E
  apply Nat.eq_of_mul_eq_mul_right (localDeg_pos F E)
  rw [localRam_mul_localDeg, ← index_localInertia_image a, Subgroup.card_mul_index,
    IsGalois.card_aut_eq_finrank]

end Local

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]

namespace Place.IsCompletionTower
variable {v : Place K} {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma quotient_loc [Normal v.Completion w.Completion]
    (a : L →ₐ[K] AlgebraicClosure K)
    (b : w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion)
    (hab : ∀ x, b (algebraMap L _ x) = v.prolong (a x))
    (σ : GalAbs v.Completion) :
    quotient a (v.loc σ) = (h.galEquiv (quotient b σ)).val := by
  ext x
  refine (algebraMap L w.Completion).injective (embedding_injective b ?_)
  rw [galEquiv_apply, hab, quotient_apply, quotient_apply, hab, loc_apply]

lemma quotient_loc_range (a : L →ₐ[K] AlgebraicClosure K) (ha : v.over a = w) :
    ((quotient a).comp v.loc).range = w.decompOver K := by
  have := h.isGalois
  obtain ⟨b,hab⟩ := h.exists_embedding_of_over a ha
  apply le_antisymm
  · rintro _ ⟨σ,rfl⟩
    change quotient a (v.loc σ) ∈ _
    rw [h.quotient_loc a b hab]
    exact Subtype.property _
  · intro τ hτ
    obtain ⟨σ,e⟩ := quotient_surjective b (h.galEquiv.symm ⟨τ,hτ⟩)
    exact ⟨σ,(h.quotient_loc a b hab σ).trans (by rw [e, MulEquiv.apply_symm_apply])⟩

end Place.IsCompletionTower

lemma Place.map_decomp (v : Place K) (a : L →ₐ[K] AlgebraicClosure K) :
    v.decomp.map (quotient a).toMonoidHom = (v.over a).decompOver K := by
  let := (v.over a).completionAlg (v.below_over a)
  have h := (v.over a).isCompletionTower (v.below_over a)
  rw [← h.quotient_loc_range a rfl, decomp, ← MonoidHom.range_comp]
  rfl

lemma IPlace.map_decomp (v : IPlace K) (a : L →ₐ[K] AlgebraicClosure K) :
    v.decomp.map (quotient a).toMonoidHom = (v.over a).decompOver K :=
  (Place.infinite v).map_decomp a

lemma FPlace.map_decomp (v : FPlace K) (a : L →ₐ[K] AlgebraicClosure K) :
    v.decomp.map (quotient a).toMonoidHom = (v.over a).decompOver K :=
  ((Place.finite v).map_decomp a).trans (Place.decompOver_fin _ _)

/-! ## Conjugation -/

lemma map_pair_generator {G H : Type*} [Group G] [Group H]
    (f : G →* H) {S : Subgroup G} {T : Subgroup H} (e : S.map f = T)
    {g : G} {h : H} (hs : ∀ x, x ∈ S ↔ x = 1 ∨ x = g) (ht : ∀ y, y ∈ T ↔ y = 1 ∨ y = h) :
    f g = h := by
  subst T
  rcases (ht _).mp ⟨g,(hs _).mpr (.inr rfl),rfl⟩ with h' | h'
  · obtain ⟨x,hx,rfl⟩ := (ht h).mpr (.inr rfl)
    rcases (hs _).mp hx with rfl | rfl
    · simpa
    · rfl
  · exact h'

lemma IPlace.quotient_conj (v : IPlace K) (a : L →ₐ[K] AlgebraicClosure K) :
    quotient a v.conj = (v.over a).conjOver K :=
  map_pair_generator _ (v.map_decomp a) (fun _ => v.decomp_pair)
    (fun _ => decompOver_pair)

/-! ## Inertia and Frobenius -/

namespace FPlace

variable (v : FPlace K) (a : L →ₐ[K] AlgebraicClosure K)

private lemma map_inertia_le :
    v.inertia.map (quotient a).toMonoidHom ≤ (v.over a).inertiaOver K := by
  rintro _ ⟨σ,hσ,rfl⟩ x
  apply (abs_lt_one_iff_mem _ _).mp
  change (v.over a).abs (quotient a σ x - x) < 1
  rw [abs_over, map_sub, quotient_apply]
  exact (v.mem_inertia_iff.mp hσ).2 _ (by rw [← abs_over]; exact abs_le_one _ _)

lemma isArithFrobAt_iff (w : FPlace L) (τ : Gal(L/K)) :
    IsArithFrobAt (𝓞 K) τ w.asIdeal ↔
      ∀ x : 𝓞 L, τ • x - x ^ (w.below K).q ∈ w.asIdeal := by
  rw [q_eq, asIdeal_below, Ideal.absNorm_apply]
  rfl

lemma quotient_arithFrob_spec :
    IsArithFrobAt (𝓞 K) (quotient a v.arithFrob) (v.over a).asIdeal := by
  rw [isArithFrobAt_iff, below_over]
  intro x
  apply (abs_lt_one_iff_mem _ _).mp
  change (v.over a).abs (quotient a v.arithFrob x - (x : L) ^ v.q) < 1
  rw [abs_over, map_sub, map_pow, quotient_apply]
  exact v.arithFrob_spec _ (by rw [← abs_over]; exact abs_le_one _ _)

lemma quotient_arithFrob :
    quotient a v.arithFrob * ((v.over a).frobOver K)⁻¹ ∈ (v.over a).inertiaOver K :=
  IsArithFrobAt.mul_inv_mem_inertia (v.quotient_arithFrob_spec a)
    ((v.over a).frobOver_spec K)
end FPlace

namespace Place.IsCompletionTower

variable {v : FPlace K} {w : FPlace L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

/-- Local-to-global homomorphism on relative Galois groups. -/
def toGlobal : Gal(w.Completion/v.Completion) →* Gal(L/K) :=
  (w.decompOver K).subtype.comp h.galEquiv_fin.toMonoidHom

lemma toGlobal_injective : Function.Injective h.toGlobal :=
  Subtype.val_injective.comp h.galEquiv_fin.injective

variable [Normal v.Completion w.Completion]
variable (a : L →ₐ[K] AlgebraicClosure K)
variable (b : w.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion)
variable (hab : ∀ x, b (algebraMap L _ x) = v.prolong (a x))

omit [Normal v.Completion w.Completion] [IsGalois K L] in
lemma exists_compatible :
    ∃ a : L →ₐ[K] AlgebraicClosure K,
      v.over a = w ∧ ∀ x, b (algebraMap L _ x) = v.prolong (a x) := by
  obtain ⟨⟨a,ha⟩,hb⟩ := h.embeddingEquiv.surjective b
  exact ⟨a, finite.inj ha, fun x =>
    (DFunLike.congr_fun hb _).symm.trans (h.embeddingEquiv_algebraMap _ x)⟩

include hab

lemma quotient_loc_fin (σ : GalAbs v.Completion) :
    quotient a (v.loc σ) = h.toGlobal (quotient b σ) :=
  h.quotient_loc a b hab σ

private lemma map_inertia_eq :
    v.inertia.map (quotient a).toMonoidHom =
      ((localInertia v.Completion).map (quotient b).toMonoidHom).map h.toGlobal := by
  rw [FPlace.inertia, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun f => (localInertia v.Completion).map f)
    (MonoidHom.ext (h.quotient_loc_fin a b hab))

omit hab

omit [Normal v.Completion w.Completion] in
lemma map_inertia (ha : v.over a = w) :
    v.inertia.map (quotient a).toMonoidHom = w.inertiaOver K := by
  apply Subgroup.eq_of_le_of_card_ge
  · rw [← ha]
    exact v.map_inertia_le a
  · have hg : IsGalois v.Completion w.Completion := h.isGalois
    obtain ⟨b,hab⟩ := h.exists_embedding_of_over a (congrArg finite ha)
    rw [h.map_inertia_eq a b hab, Subgroup.card_map_of_injective h.toGlobal_injective,
      card_localInertia_image, h.localRam_eq, FPlace.card_inertiaOver]

lemma toGlobal_inertia :
    ((localInertia v.Completion).map (quotient b).toMonoidHom).map h.toGlobal =
      w.inertiaOver K := by
  obtain ⟨a,ha,hab⟩ := h.exists_compatible b
  rw [← h.map_inertia_eq a b hab]
  exact h.map_inertia a ha
lemma toGlobal_localFrob_spec :
    IsArithFrobAt (𝓞 K) (h.toGlobal (quotient b (localFrob v.Completion))) w.asIdeal := by
  obtain ⟨a,ha,hab⟩ := h.exists_compatible b
  rw [← h.quotient_loc_fin a b hab, ← ha]
  exact v.quotient_arithFrob_spec a

end Place.IsCompletionTower

namespace FPlace
variable (v : FPlace K) (a : L →ₐ[K] AlgebraicClosure K)

lemma map_inertia :
    v.inertia.map (quotient a).toMonoidHom = (v.over a).inertiaOver K := by
  let := (v.over a).completionAlg (v.below_over a)
  exact ((v.over a).isCompletionTower (v.below_over a)).map_inertia a rfl

lemma inertia_le_ker_iff :
    v.inertia ≤ (quotient a).ker ↔ (v.over a).ramificationIdx K = 1 := by
  obtain ⟨i,rfl⟩ := embedding_surjective a
  rw [ker_quotient _ i]
  exact v.inertia_le_range_iff i

lemma exists_frobOver_lift :
    ∃ σ ∈ v.inertia, quotient a (σ * v.arithFrob) = (v.over a).frobOver K := by
  have hx := v.quotient_arithFrob a
  rw [← v.map_inertia a] at hx
  obtain ⟨σ,hσ,e⟩ := hx
  change quotient a σ = _ at e
  exact ⟨σ⁻¹,v.inertia.inv_mem hσ,by rw [map_mul, map_inv, e]; group⟩

lemma quotient_arithFrob_of_unramified (he : (v.over a).ramificationIdx K = 1) :
    quotient a v.arithFrob = (v.over a).frobOver K := by
  obtain ⟨σ,hσ,e⟩ := v.exists_frobOver_lift a
  have : quotient a σ = 1 := (v.inertia_le_ker_iff a).mpr he hσ
  rw [← e, map_mul, this, one_mul]

end FPlace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
