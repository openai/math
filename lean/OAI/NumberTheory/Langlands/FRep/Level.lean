module

public import OAI.NumberTheory.Langlands.FRep.Artin

import OAI.NumberTheory.Langlands.FRep.GlobalRestrict
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.GermTransport

/-!
# Level maps for the Selmer tower

Package the transition, trace and conjugation maps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open FinPlace

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
    {F K L E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field L] [NumberField L] [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal F)) (T : Finset (FinPlace F))
    (i : ClosureHom F K) (j : ClosureHom K L)

/-- Restriction to a higher level. -/
def selmerUp :
    (X.galRes i).selmerOver p (above i.base T) →ₗ[E]
      (X.galRes (j.comp i)).selmerOver p (above (j.comp i).base T) :=
  ((X.galComposite i j).congrH1.toLinearMap ∘ₗ (X.galRes i).galResH1 j).restrict
    fun _ hz => (X.galComposite_mem_selmerOver ..).mpr
      (((X.galRes i).galResH1_mem_selmerOver ..).mpr hz)

lemma galAtGerm_up (z) :
    X.galAtGerm (j.comp i) (X.selmerUp p T i j z) = X.galAtGerm i z :=
  X.galAtGerm_trans ..


/-- Corestriction from a higher level. -/
def selmerDown :
    (X.galRes (j.comp i)).selmerOver p (above (j.comp i).base T) →ₗ[E]
      (X.galRes i).selmerOver p (above i.base T) :=
  ((X.galRes i).galCorH1 j ∘ₗ (X.galComposite i j).congrH1.symm).restrict fun z hz => by
    apply (X.galRes i).galCorH1_mem_selmerOver p _ j
      (z := (X.galComposite i j).congrH1.symm z)
    rwa [← X.galComposite_mem_selmerOver, LinearEquiv.apply_symm_apply]

lemma galAtGerm_down (z) [Fintype (AbsGal K ⧸ j.range)] :
    X.galAtGerm i (X.selmerDown p T i j z) =
      ∑ r : AbsGal K ⧸ j.range, X.germRep (i.galMap r.out) (X.galAtGerm (j.comp i) z) := by
  have h := X.galAtGerm_cor i j ((X.galComposite i j).congrH1.symm z)
  simp only [LinearEquiv.apply_symm_apply, finsum_eq_sum_of_fintype] at h
  exact h

variable (s : AbsGal F)

/-- Conjugate an embedding, corresponding to the conjugate subfield
in `Fᵃˡᵍ`. Same base map, transport through s on coefficients. -/
abbrev conjLevel : ClosureHom F K := i.comp (.auto s⁻¹)

omit [PeriodRings] [NumberField F] [NumberField K] in
lemma conjLevel_galMap (g) : s * i.galMap g = (conjLevel i s).galMap g * s := by
  rw [conjLevel, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply,
    inv_inv, inv_mul_cancel_right]


def conjLevelEquiv : (X.galRes i).Equiv (X.galRes (conjLevel i s)) :=
  X.conjMapEquiv _ _ s (conjLevel_galMap i s)

def selmerConj :
    (X.galRes i).selmerOver p (above i.base T) ≃ₗ[E]
      (X.galRes (conjLevel i s)).selmerOver p (above (conjLevel i s).base T) :=
  (selmerOver_functorial p _).congr (X.conjLevelEquiv i s)

lemma galAtGerm_conj (z) :
    X.galAtGerm (conjLevel i s) (X.selmerConj p T i s z) =
      X.germRep s (X.galAtGerm i z) := by
  apply (X.galResGerm_bijective (conjLevel i s)).1
  rw [galResGerm_at]
  exact (X.resGerm_rep_conjugate _ _ _ _ s (conjLevel_galMap i s)
    (X.galResGerm_at i z)).symm

end OAI.NumberTheory.Langlands.FRep
