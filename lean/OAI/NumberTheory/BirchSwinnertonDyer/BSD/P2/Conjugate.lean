module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Pole

theorem hgt_conjugate (g : GQ) (x : Qbar) : hgt (g x) = hgt x := by
  rw [hgt, hgt, width_eq_add, width_eq_add]
  congr 1
  · let h := (measurePreserving_smul g AbsPlace.μ).integral_comp
      (measurableEmbedding_const_smul _)
      (fun v ↦ (growth (g x))⁺ (.inl v))
    rw [← h]
    simp only [posPart_apply, growth_inl, AbsPlace.abs_smul_apply]
  · simp

open IsDedekindDomain NumberField


lemma isIntegral_of_abs_le_one {a : Qbar} (ha : ∀ v : AbsPlace, ¬v.IsArch → v.abs a ≤ 1) :
    IsIntegral ℤ a := by
  obtain ⟨F,x,rfl⟩ := Level.exists_coe a
  apply (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mpr
  have h (p : HeightOneSpectrum (𝓞 F)) : p.valuation F x ≤ 1 := by
    obtain ⟨w,rfl⟩ := FPlace.equivPrime.surjective p
    apply (w.norm_le_one_iff x).mp
    obtain ⟨v,hv⟩ := AbsPlace.surjective_res F (.finite w)
    change v.res F = _ at hv
    have g := ha v (AbsPlace.not_isArch_of_res hv)
    rw [AbsPlace.abs_coe, hv] at g
    exact g
  obtain ⟨y,hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ h
  rw [← hy]
  exact y.prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
