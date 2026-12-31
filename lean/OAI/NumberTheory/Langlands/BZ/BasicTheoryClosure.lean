module

public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.SmRep.SmUniform
import OAI.NumberTheory.Langlands.SmRep.Factor
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.BZ.SquareUnitary
import OAI.NumberTheory.Langlands.BZ.Supercuspidal
import OAI.NumberTheory.Langlands.JacquetExact

/-!
# Closure for BasicTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem basicTheory : AllBasicTheory := by
  intro K _
  refine ⟨fun h => h.admissible_mgl, fun h => h.compact,
    fun hi hc => hc.compact.unitarizable hi,
    fun hi hc => hc.not_subquotient_of_compact (fun _ h => h.compact) hi, ?_⟩
  intro _ _ n π hi hc
  rw [cuspidal_iff_jacquet] at hc
  push Not at hc
  obtain ⟨a,b,h,ha,hb,hn⟩ := hc
  obtain ⟨ρ,f,hr,hf⟩ := (hi.fg.jacquet h).exists_irred_quot hn
  obtain ⟨σ,τ,hs,ht,⟨e⟩⟩ := hr.factor hr.admissible_prod_mgl
  have hne : e.toHom.comp f ≠ 0 := SmRep.Hom.ne_zero_of_surjective
    (e.surjective.comp hf) (e.isIso.nontrivial_iff.mp hr.nontrivial)
  exact ⟨a,b,h,ha,hb,σ,τ,hs,ht,(frobenius h).symm (e.toHom.comp f),
    hi.injective ((map_ne_zero_iff _ (frobenius h).symm.injective).mpr hne)⟩

end OAI.NumberTheory.Langlands.BZ
