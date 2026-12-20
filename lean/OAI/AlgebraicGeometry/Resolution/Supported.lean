module

public import OAI.AlgebraicGeometry.Resolution.Statement
import OAI.AlgebraicGeometry.Resolution.NormalCrossings
import OAI.AlgebraicGeometry.Resolution.Principalization
import OAI.AlgebraicGeometry.Smooth.Regular


universe u

open OAI.RingTheory OAI.AlgebraicGeometry.IdealSheaf

namespace OAI.AlgebraicGeometry.Resolution
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory

variable {X : Scheme.{u}}

private theorem integrallyClosed_of_stalk {I : X.IdealSheafData}
    (hic : ∀ x, IsIntegrallyClosedIdeal (stalk I x)) :
    IntegrallyClosed I := by
  intro U
  constructor
  swap
  · intro x hx
    rw [← stalk_eq I hx]
    exact hic _
  intro a ha
  rw [← Ideal.span_singleton_le_iff_mem, ← sup_eq_right, U.property.ideal_ext_iff]
  intro x hx
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_eq_right,
    Ideal.span_singleton_le_iff_mem, ← stalk_eq I hx]
  exact hic _ _ (ha.map_le _ (stalk_eq I hx).ge)

private theorem combine_marks (a : X.IdealSheafData)
    {B : Set X.IdealSheafData} (hB : B.Finite) (hs : ∀ b ∈ B, b.support ≤ a.support) :
    ∃ c : X.IdealSheafData, c.support = a.support ∧ ∀ b ∈ insert a B, b ∣ c := by
  classical
  induction B, hB using Set.Finite.induction_on with
  | empty => exact ⟨a, rfl, by simp⟩
  | @insert b B _ _ ih =>
    obtain ⟨c, hc, hd⟩ := ih (fun d h => hs _ (.inr h))
    rw [Set.insert_comm]
    refine ⟨b * c, ?_, ?_⟩
    · rw [support_mul, hc, sup_eq_right.mpr (hs b (.inl rfl))]
    · rintro d (rfl | h)
      · exact dvd_mul_right _ _
      · exact (hd d h).trans (dvd_mul_left _ _)

public theorem supported_log_resolution : SupportedLogResolution.{u} := by
  intro k _ _ hp X _ π _ _ _ a ha hr B hB hs
  have : Fact (ringChar k).Prime := ⟨CharP.char_prime_of_ne_zero k hp.ne'⟩
  obtain ⟨c, hc, hd⟩ := combine_marks a hB hs
  have hne : c ≠ ⊥ := by
    rwa [Ne, ← support_eq_top_iff, hc, support_eq_top_iff]
  obtain ⟨I, Y, f, -, hI, hf, hic, hY, hmono⟩ := exists_principalizing_blowup π c hne (hc.symm ▸ hr)

  have := hf.proper
  have := hf.integral
  have hn := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have hsmooth : Smooth (f ≫ π) :=
    OAI.AlgebraicGeometry.Smooth.smooth_of_regular _ hY

  have hS := hI.trans hc
  refine ⟨I, Y, f, hS, hf.isBlowup, ?_, fun n hn => integrallyClosed_of_stalk
    (fun x => by rw [stalk_pow]; exact hic x n hn)⟩
  rw [← hS]
  refine ⟨hf.dense, ?_, hf.proper, hf.integral, hf.dense_preimage, hf.iso,
    inferInstance, inferInstance, hsmooth, ?_⟩
  · have := hf.iso
    rw [← IsIso.inv_hom_id_assoc (f ∣_ I.support.compl) (Scheme.Opens.ι I.support.compl ≫ π),
      morphismRestrict_ι_assoc]
    infer_instance
  · have hb : (f ⁻¹ᵁ I.support.compl).compl = (c.comap f).support := by
      rw [support_comap, hI]
      ext y
      exact not_not
    rw [hb]
    apply SimpleNormalCrossingsWithMonomials.of_monomial_stalks ⟨hn, hY⟩ _ ((hB.insert a).image _)
    · rintro y _ ⟨b, hby, rfl⟩
      obtain ⟨b', hb'⟩ := hd b hby
      rw [hb', stalk_comap, stalk_comap, stalk_mul, Ideal.map_mul]
      exact dvd_mul_right _ _
    · intro y
      rw [stalk_comap]
      exact hmono y

end OAI.AlgebraicGeometry.Resolution
