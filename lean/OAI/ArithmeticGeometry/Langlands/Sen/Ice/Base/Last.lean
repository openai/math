module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base.Cut
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.AbsGal.Abs
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import OAI.NumberTheory.Langlands.Ram.ExtensionSize

/-!
# The last positive upper ramification group not contained in a subgroup
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base

open NumberTheory.Langlands

open ClosureHom InfiniteGalois Ram

variable {p : ℕ} [Fact p.Prime] {H J : Subgroup (Gp p)} (F : Base H)

def high (g : H) (a : ℝ) : Prop :=
  ∃ σ ∈ AbsGal.upper F.K (absRamIndex F.K * a), F.map σ = g

lemma index_pos : 0 < (absRamIndex F.K : ℝ) := by exact_mod_cast absRamIndex_pos _

private lemma presented {K : Type} [Field K] [CharZero K]
    (H : Subgroup (AbsGal K)) (o : IsOpen (H : Set (AbsGal K))) :
    ∃ L : IntermediateField K (AlgClosure K),
      FiniteDimensional K L ∧ (ofIntermediate L).range = H := by
  let L := IntermediateField.fixedField H
  have e : L.fixingSubgroup = H := fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen o⟩
  have : FiniteDimensional K L := by rwa [← isOpen_iff_finite, e]
  exact ⟨L,‹_›,(ofIntermediate_range L).trans e⟩

lemma exists_field (o : Open H) : Nonempty (Base H) := by
  obtain ⟨L,_,e⟩ := presented H o
  exact ⟨⟨L,ofIntermediate L,continuous_algebraMap ..,e⟩⟩

lemma last (le : J ≤ H) (o : Open J)
    {a} (ha : 0 < a) (g : H) (hg : high F g a) (ng : (g : Gp p) ∉ J) :
    ∃ b, a ≤ b ∧ (∃ h : H, high F h b ∧ (h : Gp p) ∉ J) ∧
      ∃ L : Base J, ∀ t : H, high F t (b+a) →
        ∃ s : J, high L s a ∧ (s : Gp p) = (t : Gp p) := by
  obtain ⟨K,_,e⟩ := presented (J.comap F.f.galMap.toMonoidHom)
    (o.preimage F.f.galMap.continuous)
  let k := ofIntermediate K
  have ct : Continuous k.base := continuous_algebraMap ..
  have off : upperSize F.K K (absRamIndex F.K * a) ≠ 1 := by
    obtain ⟨σ,hσ,rfl⟩ := hg
    exact fun eq => ng (e.le ((upper_le_range_iff k ct _).mpr eq hσ))
  obtain ⟨r,hr,off,ended⟩ := exists_last _ _ off
  have nle : ¬AbsGal.upper F.K r ≤ k.range := mt (upper_le_range_iff k ct _).mp off
  obtain ⟨σ,hσ,nσ⟩ := Set.not_subset.mp nle
  let b := r / absRamIndex F.K
  have eb : absRamIndex F.K * b = r := mul_div_cancel₀ _ F.index_pos.ne'
  have hb : a ≤ b := (mul_le_mul_iff_right₀ F.index_pos).mp (by rwa [eb])
  have ha₀ := mul_pos F.index_pos ha
  let L : Base J := ⟨K,k.comp F.f,ct.comp F.ct,by
    rw [range_comp,e]
    exact Subgroup.map_comap_eq_self (le.trans F.range.ge)⟩
  refine ⟨b,hb,⟨_,⟨σ,by rwa [eb],rfl⟩,fun h => nσ (e.ge h)⟩,L,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [mul_add, eb] at ht
  obtain ⟨s,hs,rfl⟩ := upper_le_map_shift k ct (ha₀.le.trans hr) ended ha₀ ht
  refine ⟨_,⟨s,?_,rfl⟩,comp_galMap_apply k F.f s⟩
  change s ∈ AbsGal.upper K (absRamIndex K * a)
  rwa [← absRamIndex_mul F.K, Nat.cast_mul, mul_comm (absRamIndex F.K : ℝ), mul_assoc]

end OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base
