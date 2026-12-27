module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV

/-!
Realizing positive-degree elements as Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open BSD BSD.Common Subgroup

private theorem relIndex_sup {G : Type} [Group G] (H I : Subgroup G) [I.Normal] :
    H.relIndex (H ⊔ I) = H.relIndex I := by
  rw [sup_comm]
  let e := quotientSubgroupOfEmbeddingOfLE H (le_sup_left : I ≤ I ⊔ H)
  refine (Nat.card_congr (Equiv.ofBijective e ⟨e.injective, ?_⟩)).symm
  rintro ⟨⟨g, hg⟩⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_left.mp hg
  refine ⟨QuotientGroup.mk (⟨x, hx⟩ : I), QuotientGroup.eq.mpr ?_⟩
  change x⁻¹ * (x * y) ∈ H
  rwa [inv_mul_cancel_left]

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

private theorem degree_group {j : ℕ} (hj : 0 < j)
    (J : Subgroup (GalAbs F)) [J.Normal] (hc : IsClosed (J : Set (GalAbs F)))
    (hs : J ≤ localInertia F) (hi : J.relIndex (localInertia F) ≠ 0)
    (g : GalAbs F) (hg : localDegreeMap F g = ZHat.gen ^ j) :
    ∃ H : Subgroup (GalAbs F),
      IsOpen (H : Set (GalAbs F)) ∧ g ∈ H ∧
      H ⊓ localInertia F = J ∧ (H ⊔ localInertia F).index = j := by
  let φ := ZHat.lift g
  have hgen : φ ZHat.gen = g := ZHat.lift_gen g
  have hp (x) : localDegreeMap F (φ x) = x ^ j := by
    refine ZHat.denseRange_pow_gen.induction_on x ?_ ?_
    · exact isClosed_eq ((localDegreeMap F).continuous.comp φ.continuous)
        (continuous_id'.pow j)
    · intro k
      rw [map_pow, hgen, map_pow, hg, pow_right_comm]
  let H := φ.range ⊔ J
  have cap : H ⊓ localInertia F = J := by
    refine le_antisymm ?_ (le_inf le_sup_right hs)
    rintro x ⟨hx, hi⟩
    obtain ⟨_, ⟨z, rfl⟩, y, hy, rfl⟩ := mem_sup_of_normal_right.mp hx
    change φ z * y ∈ localInertia F at hi
    rw [← localDegreeMap_eq_one_iff, map_mul, hp,
      localDegreeMap_eq_one_iff.mpr (hs hy), mul_one] at hi
    have : z = 1 := pow_left_injective hj.ne' (hi.trans (one_pow _).symm)
    rwa [this, map_one, one_mul]
  have index : (H ⊔ localInertia F).index = j := by
    have he : φ.range.map (localDegreeMap F).toMonoidHom = (ZHat.evalMul ⟨j,hj⟩).ker := by
      ext x
      refine Iff.trans ?_ (evalMul_eq_one_iff _ _).symm
      exact ⟨by rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨z,hp z⟩,
        by rintro ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,hp z⟩⟩
    unfold H
    have k : (localDegreeMap F).toMonoidHom.ker = localInertia F := ker_localDegreeMap _
    rw [sup_assoc, sup_of_le_right hs, ← k, ← comap_map_eq, he,
      index_comap_of_surjective]
    · exact index_evalMul_ker _
    · exact localDegreeMap_surjective F
  refine ⟨H, ?_, mem_sup_left ⟨_,hgen⟩, cap, index⟩
  have : H.FiniteIndex := by
    constructor
    rw [← relIndex_mul_index (le_sup_left : H ≤ H ⊔ localInertia F),
      relIndex_sup, ← inf_relIndex_right, cap, index]
    exact mul_ne_zero hi hj.ne'
  apply isOpen_of_isClosed_of_finiteIndex
  unfold H
  rw [mul_normal]
  exact ((isCompact_range φ.continuous).mul hc.isCompact).isClosed

open scoped LocalNorm

theorem realize_degree {j : ℕ} (hj : 0 < j)
    (J : Subgroup (GalAbs F)) [J.Normal] (hc : IsClosed (J : Set (GalAbs F)))
    (hs : J ≤ localInertia F) (hi : J.relIndex (localInertia F) ≠ 0)
    (w : GalAbs F) (hw : localDegreeMap F w = (ZHat.gen ^ j)⁻¹) :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : LocalFld E) (_ : NormedAlgebra F E)
      (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E),
      (localInertia E).map (GalAbs.restrict i).toMonoidHom = J ∧
      localDeg F E = j ∧
      w⁻¹ * GalAbs.restrict i (localFrob E)⁻¹ ∈ J := by
  obtain ⟨H, ho, hm, cap, index⟩ :=
    degree_group hj J hc hs hi w⁻¹ (by rw [map_inv, hw, inv_inv])
  obtain ⟨E,_,_,_,i,hr⟩ :
      ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : LocalFld E) (_ : NormedAlgebra F E)
        (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E), (GalAbs.restrict i).range = H := by
    obtain ⟨E,_,_,i,hr⟩ := AV.LocalAVImpl.realize_open (AlgebraicClosure F) H ho
    exact ⟨E,inferInstance,inferInstance,inferInstance,i,hr⟩
  have fd : localDeg F E = j := by
    rw [← index_range_restrict_sup_localInertia i, hr, index]
  refine ⟨E, inferInstance, inferInstance, inferInstance, i, ?_, fd, ?_⟩
  · rw [← comap_localInertia i, map_comap_eq]
    exact (congrArg (· ⊓ localInertia F) hr).trans cap
  · rw [← cap]
    refine ⟨H.mul_mem hm (hr.le ⟨_,rfl⟩), ?_⟩
    change _ ∈ localInertia F
    rw [← localDegreeMap_eq_one_iff, map_mul, map_inv, hw, localDegreeMap_restrict,
      map_inv, localDegreeMap_frob, fd, inv_pow, inv_mul_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
