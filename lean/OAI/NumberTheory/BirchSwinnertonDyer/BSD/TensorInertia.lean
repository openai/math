module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early

/-!
# Inertia and Frobenius in localization squares

Local lemmas for an extension `IsCompletionTower` at finite places, and
compatibility with global prolongations (see Square).

In particular, for *any* global prolongation `i`, the restriction image
contains inertia at `v` iff the place `v.over (GalAbs.embedding i)` is
unramified (`FPlace.inertia_le_range_iff`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open scoped LocalNorm
open GalAbs

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

variable {v : FPlace K} {w : FPlace L}

namespace Place.IsCompletionTower
variable [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h

lemma localDeg_eq : localDeg v.Completion w.Completion = w.inertiaDeg K := by
  rw [localDeg_eq_iff, v.card_localRes, w.card_localRes, w.q_eq_pow K, h.below_fin]

lemma localRam_eq : localRam v.Completion w.Completion = w.ramificationIdx K := by
  rw [localRam_eq_iff, h.localDeg_eq, h.finrank_eq]

variable (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion)

lemma localDegreeMap_restrict (σ : GalAbs w.Completion) :
    localDegreeMap v.Completion (restrict j σ) =
      localDegreeMap w.Completion σ ^ w.inertiaDeg K := by
  rw [BSD.localDegreeMap_restrict, h.localDeg_eq]

omit h in
lemma comap_localInertia (_h : v.IsCompletionTower w)
    (j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion) :
    (localInertia v.Completion).comap (restrict j).toMonoidHom =
      localInertia w.Completion :=
  BSD.comap_localInertia j
lemma localInertia_le_iff :
    localInertia v.Completion ≤ (restrict j).range ↔ w.ramificationIdx K = 1 := by
  rw [BSD.localInertia_le_iff, h.localRam_eq]

lemma localInertia_le (he : w.ramificationIdx K = 1) :
    localInertia v.Completion ≤ (restrict j).range :=
  (h.localInertia_le_iff j).mpr he

lemma localFrob_restrict :
    restrict j (localFrob w.Completion) *
      (localFrob v.Completion ^ w.inertiaDeg K)⁻¹ ∈ localInertia v.Completion := by
  rw [← localDegreeMap_eq_one_iff, map_mul, h.localDegreeMap_restrict,
    map_inv, map_pow, localDegreeMap_frob, localDegreeMap_frob, mul_inv_cancel]

lemma bijective_coset_frob :
    Function.Bijective (fun k : Fin (w.inertiaDeg K) =>
      (↑(localFrob v.Completion ^ k.val) : GalAbs v.Completion ⧸
        ((restrict j).range ⊔ localInertia v.Completion : Subgroup _))) := by
  rw [← h.localDeg_eq]
  exact BSD.bijective_coset_frob j

lemma bijective_coset_frob_unramified (he : w.ramificationIdx K = 1) :
    Function.Bijective (fun k : Fin (w.inertiaDeg K) =>
      (↑(localFrob v.Completion ^ k.val) : GalAbs v.Completion ⧸ (restrict j).range)) := by
  rw [← h.localDeg_eq]
  exact BSD.bijective_coset_frob_of_unramified j (h.localRam_eq.trans he)

end Place.IsCompletionTower

namespace FPlace
variable (v)

lemma isClosed_inertia : IsClosed (v.inertia : Set (GalAbs K)) :=
  v.loc.continuous.isClosedMap _ (isClosed_localInertia _)

instance : CompactSpace v.inertia :=
  isCompact_iff_compactSpace.mp v.isClosed_inertia.isCompact

lemma loc_mem_inertia (τ : GalAbs v.Completion) :
    v.loc τ ∈ v.inertia ↔ τ ∈ localInertia v.Completion := by
  refine ⟨?_,fun h => ⟨τ,h,rfl⟩⟩
  rintro ⟨τ,h,e⟩
  exact v.loc_injective e ▸ h

private lemma loc_degree_pow_iff (τ : GalAbs v.Completion) (n : ℕ) :
    localDegreeMap v.Completion τ = ZHat.gen ^ n ↔
      ∀ x, v.absClosure x ≤ 1 →
        v.absClosure (v.loc τ x - x ^ (v.q ^ n)) < 1 := by
  rw [localDegreeMap_eq_pow_iff, v.card_localRes]
  simp only [absClosure_apply, map_sub, loc_apply, map_pow]
  refine ⟨fun h x => h _, fun h x => v.denseRange_prolong.induction_on x ?_ h⟩
  refine isClosed_imp (LocalInt.isOpen _) ?_
  have hc : Continuous τ :=
    (AddMonoidHomClass.isometry_of_norm _ τ.norm_apply).continuous
  simp only [← dist_zero_right, ← Metric.mem_ball]
  exact (IsUltrametricDist.isClosed_ball _ _).preimage
    (hc.sub (continuous_id.pow _))

lemma mul_arithFrob_pow_inv_mem_iff (σ : GalAbs K) (n : ℕ) :
    σ * (v.arithFrob ^ n)⁻¹ ∈ v.inertia ↔
      σ ∈ v.decomp ∧ ∀ x, v.absClosure x ≤ 1 →
        v.absClosure (σ x - x ^ (v.q ^ n)) < 1 := by
  by_cases h : σ ∈ v.decomp
  · rw [and_iff_right h]
    obtain ⟨τ,rfl⟩ := h
    change v.loc τ * ((v.loc _) ^ _)⁻¹ ∈ v.inertia ↔ _
    rw [← map_pow, ← map_inv, ← map_mul, loc_mem_inertia,
      ← localDegreeMap_eq_one_iff, map_mul, map_inv, mul_inv_eq_one, map_pow,
      localDegreeMap_frob]
    exact v.loc_degree_pow_iff τ n
  · refine iff_of_false (fun hm => h ?_) (fun hc => h hc.1)
    simpa using v.decomp.mul_mem (v.inertia_le_decomp hm)
      (v.decomp.pow_mem v.arithFrob_mem_decomp n)

lemma mem_inertia_iff {σ : GalAbs K} :
    σ ∈ v.inertia ↔
      σ ∈ v.decomp ∧ ∀ x, v.absClosure x ≤ 1 → v.absClosure (σ x - x) < 1 := by
  simpa using v.mul_arithFrob_pow_inv_mem_iff σ 0

lemma arithFrob_spec :
    ∀ x, v.absClosure x ≤ 1 → v.absClosure (v.arithFrob x - x ^ v.q) < 1 := by
  simpa using ((v.mul_arithFrob_pow_inv_mem_iff v.arithFrob 1).mp (by simp)).2

end FPlace

variable {i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L}

namespace Place.Square

variable [NormedAlgebra v.Completion w.Completion]
variable {j : AlgebraicClosure v.Completion →ₐ[v.Completion] AlgebraicClosure w.Completion}

section
variable {σ : GalAbs K} (s : v.Square w i j σ)
include s

lemma mem_inertia_iff (τ : GalAbs L) :
    σ * restrict i τ * σ⁻¹ ∈ v.inertia ↔ τ ∈ w.inertia := by
  by_cases hd : τ ∈ w.decomp
  · obtain ⟨τ,rfl⟩ := hd
    change σ * restrict i (w.loc τ) * σ⁻¹ ∈ v.inertia ↔ w.loc τ ∈ w.inertia
    rw [s.restrict_loc_fin, v.loc_mem_inertia, w.loc_mem_inertia,
      restrict_mem_localInertia]
  · exact iff_of_false
      (fun h => hd ((s.mem_decomp_iff τ).mp (v.inertia_le_decomp h)))
      (fun h => hd (w.inertia_le_decomp h))

lemma restrict_arithFrob :
    (σ * restrict i w.arithFrob * σ⁻¹) *
      (v.arithFrob ^ w.inertiaDeg K)⁻¹ ∈ v.inertia := by
  unfold FPlace.arithFrob
  rw [s.restrict_loc_fin, ← map_pow, ← map_inv, ← map_mul, v.loc_mem_inertia]
  exact s.tower.localFrob_restrict j

end

variable (s : v.Square w i j 1)
include s

lemma comap_inertia :
    v.inertia.comap (restrict i).toMonoidHom = w.inertia := by
  ext τ
  simpa using s.mem_inertia_iff τ

lemma inertia_le_range_iff :
    v.inertia ≤ (restrict i).range ↔ w.ramificationIdx K = 1 := by
  rw [← s.tower.localInertia_le_iff j]
  exact ⟨fun h τ hτ => (s.mem_range_one τ).mp (h ⟨τ,hτ,rfl⟩),
    fun h => by rintro _ ⟨τ,hτ,rfl⟩; exact (s.mem_range_one τ).mpr (h hτ)⟩

lemma map_inertia (he : w.ramificationIdx K = 1) :
    w.inertia.map (restrict i).toMonoidHom = v.inertia := by
  rw [← s.comap_inertia]
  exact Subgroup.map_comap_eq_self (s.inertia_le_range_iff.mpr he)

end Place.Square

namespace FPlace

lemma comap_inertia_of_abs (hi : ∀ x, w.absClosure (i x) = v.absClosure x) :
    v.inertia.comap (restrict i).toMonoidHom = w.inertia := by
  have h : w.below K = v :=
    Place.finite.inj (Place.below_of_abs i hi)
  let := w.completionAlg h
  obtain ⟨j,s⟩ := (w.isCompletionTower h).exists_square_of_abs i hi
  exact s.comap_inertia

variable (v i)

lemma inertia_le_fixingSubgroup_iff (a : L →ₐ[K] AlgebraicClosure K) :
    v.inertia ≤ a.fieldRange.fixingSubgroup ↔ (v.over a).ramificationIdx K = 1 := by
  let := (v.over a).completionAlg (v.below_over a)
  obtain ⟨i,j,s,e⟩ := ((v.over a).isCompletionTower (v.below_over a))
    |>.exists_square_of_over_fin a rfl
  have h := s.inertia_le_range_iff
  rw [range_restrict, e] at h
  exact h

lemma inertia_le_range_iff :
    v.inertia ≤ (restrict i).range ↔ (v.over (embedding i)).ramificationIdx K = 1 := by
  rw [range_restrict]
  exact v.inertia_le_fixingSubgroup_iff _

lemma inertia_le_range (he : (v.over (embedding i)).ramificationIdx K = 1) :
    v.inertia ≤ (restrict i).range :=
  (v.inertia_le_range_iff i).mpr he

end FPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
