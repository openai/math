module

public import OAI.NumberTheory.Langlands.BZTwist
public import OAI.NumberTheory.Langlands.MGL
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.SmBridge
import OAI.NumberTheory.Langlands.HilbDual.DetTwist
import OAI.NumberTheory.Langlands.ContragredientPairing
import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
import OAI.NumberTheory.Langlands.SmRep.Conjugate
import OAI.NumberTheory.Langlands.SmRep.DualBasic

/-!
# Unitary dual to BZ irreducibles

For a nonarchimedean local field, this map is injective, its image
is the unitarizable representations (given admissibility), and it
respects central characters, dual and twist. Using our Hilbert
admissibility API.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

lemma HilbRep.sm_detTwist (π : HilbRep (MGL n K)) (χ : LocalChar K) :
    (π.detTwist χ).sm.IsIso (π.sm.detTwist χ) :=
  π.sm_twist (BZ.detChar χ)

lemma BZ.Irr.exists_toIrr (x : BZ.Irr K) (hr : x.rank = n)
    (hu : x.rep.Unitarizable) (ha : x.rep.Admissible) :
    ∃ π : HilbDual (MGL n K), π.toIrr = x := by
  subst n
  obtain ⟨π, e⟩ := hu.exists_hilbDual ha x.irred
  exact ⟨π, (ofRep_congr e.symm).trans x.ofRep_rep⟩

namespace HilbDual

open Langlands

variable [HasNonarchAdmissibility] (π : HilbDual (MGL n K))

lemma unitarizable_toIrr : π.toIrr.rep.Unitarizable :=
  π.rep_toIrr.unitarizable_iff.mpr π.unitary.sm_unitarizable

lemma toIrr_injective : Function.Injective (toIrr (K := K) (n := n)) :=
  fun π σ h => eq_of_sm π.sm_admissible
    ((BZ.Irr.ofRep_eq_ofRep_iff π.sm_irred σ.sm_irred).mp h)

lemma toIrr_eq_iff (x : BZ.Irr K) (hr : x.rank = n) :
    π.toIrr = x ↔ π.rep.sm.IsIso (x.repAt hr) :=
  BZ.Irr.ofRep_eq_iff π.sm_irred hr

lemma toIrr_detTwist (χ : LocalChar K) (hχ : χ.IsUnitary) :
    (π.detTwist χ hχ).toIrr = π.toIrr.twist χ :=
  BZ.Irr.ofRep_congr ((π.rep_detTwist χ hχ).sm.trans
    ((π.rep.sm_detTwist χ).trans (π.rep_toIrr.symm.twist (BZ.detChar χ))))

lemma toIrr_dual : π.dual.toIrr = π.toIrr.dual :=
  BZ.Irr.ofRep_congr ((π.rep_dual.trans π.unitary.conj_iso_dual).sm.trans
    ((π.rep.sm_dual π.sm_admissible).trans π.rep_toIrr.symm.dual))

lemma toIrr_dual_eq_conjugate : π.dual.toIrr = π.toIrr.conjugate :=
  BZ.Irr.ofRep_congr (π.rep_dual.sm.trans
    (π.rep.sm_conj.trans π.rep_toIrr.symm.conjugate))

lemma central_toIrr : π.toIrr.central = π.central := by
  have h : BZ.HasCentral π.rep.sm π.central :=
    fun a x => π.rep.smVal_injective (π.ρ_scalar a (π.rep.smVal x))
  exact π.toIrr.central_eq (h.of_iso π.rep_toIrr.symm)

lemma slope_toIrr : π.toIrr.slope = 0 :=
  π.toIrr.slope_of_unitary π.unitarizable_toIrr

end HilbDual
end OAI.NumberTheory.Langlands
