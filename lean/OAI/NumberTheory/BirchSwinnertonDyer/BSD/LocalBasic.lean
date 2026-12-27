module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open scoped LocalNorm
open Common.Herbrand Filter

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

section
variable (E : Type*) [NormedField E] [IsUltrametricDist E]
  [NormedAlgebra F E] [FiniteDimensional F E]
attribute [local instance] galIntAction

lemma isLower_localLower : IsLower (localLower F E) := by
  have : ProperSpace E := FiniteDimensional.proper F E
  have : IsPrincipalIdealRing (LocalInt E) := by
    refine ⟨fun I ↦ ?_⟩
    obtain ⟨x,hx,hm⟩ := (LocalInt.isClosed_ideal I).isCompact.exists_isMaxOn
      ⟨0, I.zero_mem⟩ continuous_norm.continuousOn
    refine ⟨x, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
    intro y hy
    exact Ideal.mem_span_singleton.mpr (LocalInt.dvd_iff.mpr (hm hy))
  apply isLower_inertia _ Ideal.IsPrime.ne_top'
  intro g hg
  ext x
  change g x = x
  rcases le_total ‖x‖ 1 with h|h
  · exact congrArg Subtype.val (hg ⟨x,h⟩)
  · apply inv_injective
    rw [← map_inv₀]
    exact congrArg Subtype.val (hg ⟨x⁻¹, by change ‖x⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ h⟩)


lemma isUpper_localUpperOver : IsUpper (localUpperOver F E) :=
  (isLower_localLower F E).isUpper

lemma localUpperOver_nonpos {r : ℝ} (h : r ≤ 0) :
    localUpperOver F E r = localLower F E 0 :=
  upper_nonpos _ h

lemma mem_localLower_zero (σ) :
    σ ∈ localLower F E 0 ↔ ∀ x : E, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 := by
  rw [localLower]; simp only [Nat.reduceAdd, pow_one]
  constructor
  · intro h x hx
    exact LocalInt.mem_maximalIdeal_iff.mp (h ⟨x,hx⟩)
  · intro h x
    exact LocalInt.mem_maximalIdeal_iff.mpr (h _ x.2)

end

lemma antitone_localUpper : Antitone (localUpper F) := by
  intro r s hrs σ h
  rw [mem_localUpper] at h ⊢
  exact fun L ↦ (isUpper_localUpperOver F L).anti hrs (h L)


lemma localUpper_nonpos {r : ℝ} (h : r ≤ 0) : localUpper F r = localInertia F := by
  ext σ
  rw [mem_localUpper]
  simp only [localUpperOver_nonpos _ _ h]
  have key (L : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (x : L) :
      ‖GalAbs.quotient L.val σ x - x‖ = ‖σ (L.val x) - L.val x‖ := by
    rw [← GalAbs.quotient_apply]
    rfl
  constructor
  · intro a x hx
    let L := FiniteGaloisIntermediateField.adjoin F {x}
    let y : L := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_rfl⟩
    exact (key L y).symm.trans_lt ((mem_localLower_zero F L _).mp (a L) y hx)
  · intro a L
    refine (mem_localLower_zero F L _).mpr (fun y hy ↦ ?_)
    exact (key L y).trans_lt (a _ hy)

lemma localUpper_le_inertia (r : ℝ) : localUpper F r ≤ localInertia F :=
  (antitone_localUpper F (min_le_left r 0)).trans_eq (localUpper_nonpos F (min_le_right _ _))

lemma eventually_localUpper_le (S : Subgroup (GalAbs F)) (h : IsOpen (S : Set (GalAbs F))) :
    ∀ᶠ r in atTop, localUpper F r ≤ S := by
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_le S h
  filter_upwards [(isUpper_localUpperOver F L).eventually_bot] with r hr
  intro σ hσ
  apply hL
  have := (mem_localUpper ..).mp hσ L
  exact Subgroup.mem_bot.mp (hr.le this)

lemma exists_localUpper_le (S : Subgroup (GalAbs F)) (h : IsOpen (S : Set (GalAbs F))) :
    ∃ r, localUpper F r ≤ S :=
  (eventually_localUpper_le F S h).exists

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
