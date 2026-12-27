module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-!
# Global compatibility

Density identifies global lower groups at a finite place with the local
ones, hence also upper groups. Thus absolute local upper groups map onto
global upper groups at finite Galois levels.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open NumberField Common.Herbrand GalAbs

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L] [IsGalois K L]

section

variable [Places K]

namespace Place.IsCompletionTower

variable {v : FPlace K} {w : FPlace L} [NormedAlgebra v.Completion w.Completion]
    (h : v.IsCompletionTower w)

section
variable [IsGalois v.Completion w.Completion]

lemma toGlobal_mem_lower (σ : Gal(w.Completion/v.Completion)) (i : ℕ) :
    h.toGlobal σ ∈ w.lower K i ↔ σ ∈ localLower v.Completion w.Completion i := by
  let := galIntAction v.Completion w.Completion
  have he (x : 𝓞 L) :
      w.intMap (h.toGlobal σ • x) = σ • w.intMap x :=
    Subtype.ext (h.galEquiv_fin_apply σ (x : L))
  rw [FPlace.mem_lower]
  simp_rw [← w.intMap_mem_pow, map_sub, he]
  constructor
  · intro hg x
    refine w.denseRange_intMap.induction_on x ?_ hg
    apply (LocalInt.isClosed_ideal _).preimage
    apply Continuous.sub _ continuous_id
    exact (LocalInt.isometry_map (σ : w.Completion →+* w.Completion)
      (norm_gal_apply _ _ σ)).continuous
  · exact fun hg x ↦ hg _


lemma toGlobal_lower (i : ℕ) :
    (localLower v.Completion w.Completion i).map h.toGlobal = w.lower K i := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr
    (fun σ hσ ↦ (h.toGlobal_mem_lower σ i).mpr hσ)) ?_
  intro g hg
  have hm := w.antitone_lower K (Nat.zero_le _) hg
  rw [FPlace.lower_zero] at hm
  obtain ⟨σ,hσ⟩ := h.galEquiv_fin.surjective ⟨g,w.inertiaOver_le K hm⟩
  have e : h.toGlobal σ = g := congrArg Subtype.val hσ
  exact ⟨σ, (h.toGlobal_mem_lower σ i).mp (e.symm ▸ hg), e⟩

lemma toGlobal_upper (r : ℝ) :
    (localUpperOver v.Completion w.Completion r).map h.toGlobal = w.upper K r :=
  map_upper _ _ _ h.toGlobal_injective h.toGlobal_lower _

end

include h in
lemma map_absUpper (a : L →ₐ[K] AlgebraicClosure K) (ha : v.over a = w) (r : ℝ) :
    (v.absUpper r).map (quotient a).toMonoidHom = w.upper K r := by
  have := h.isGalois_fin
  have := LocalFld.finiteDimensional v.Completion w.Completion
  obtain ⟨b,hab⟩ := h.exists_embedding_of_over a (congrArg finite ha)
  rw [FPlace.absUpper, ← h.toGlobal_upper, ← map_localUpper b,
    Subgroup.map_map,Subgroup.map_map]
  exact congrArg (fun f ↦ (localUpper _ r).map f)
    (MonoidHom.ext (h.quotient_loc_fin a b hab))

end Place.IsCompletionTower

lemma FPlace.map_absUpper (v : FPlace K) (a : L →ₐ[K] AlgebraicClosure K) (r : ℝ) :
    (v.absUpper r).map (quotient a).toMonoidHom = (v.over a).upper K r := by
  let := (v.over a).completionAlg (v.below_over a)
  exact ((v.over a).isCompletionTower (v.below_over a)).map_absUpper a rfl r

end

namespace FPlace

variable (K) (E : Type) [Field E] [NumberField E] [Places E]
    [Algebra K E] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]
    (w : FPlace L)

lemma map_upper_aux (r : ℝ) :
    (w.upper K r).map (AlgEquiv.restrictNormalHom E) = (w.below E).upper K r := by
  let := Places.canonical K
  obtain ⟨v,hv⟩ : ∃ v : FPlace K, w.below K = v := ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := v.exists_over hv
  rw [below_over_tower, ← map_absUpper, ← map_absUpper, map_restrictNormal_quotient]

lemma image_frobCoset_aux (n : ℤ) :
    AlgEquiv.restrictNormalHom E '' w.frobCoset K n =
      (w.below E).frobCoset K n := by
  symm
  exact frobCoset_eq_image _ _ _ (w.map_inertiaOver K E)
    (mem_frobCoset_of_isArithFrobAt _ (w.restrictNormal_frobOver_spec K E)) n

end FPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
