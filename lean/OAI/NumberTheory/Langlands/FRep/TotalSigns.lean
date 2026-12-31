module

public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.GeoSign

import OAI.NumberTheory.Langlands.FRep.InductionLoc
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.SignTrace
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Sum of signatures after induction to ℚ
-/

public section
namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.NumberField
open scoped Classical

variable {k F : Type} [Field k] [Field F] [NumberField F]


variable (X : FRep k (AbsGal F)) (e : ClosureHom ℚ F) (v : InfinitePlace ℚ)

lemma plusDim_galInd_rat : (X.galInd e).plusDim v = ∑ w, X.plusDim w := by
  let i (w : InfinitePlace F) : v.toPlace.over e.base :=
    ⟨w.toPlace, (Place.mem_over ..).mpr (congrArg Place.infinite (Subsingleton.elim ..))⟩
  have h := Iso.homDim (.refl 1) (X.loc_galInd_place e v.toPlace)
  refine h.trans ?_
  rw [homDim_pi_right]
  symm
  refine Finset.sum_bij (fun w _ => i w) (fun w _ => Finset.mem_univ _)
    (fun _ _ _ _ hw => Place.infinite.inj (congr_arg Subtype.val hw)) ?_ ?_
  · rintro ⟨w|w, hw⟩ -
    · cases (Place.mem_over ..).mp hw
    · exact ⟨w, Finset.mem_univ _, rfl⟩
  · intro w _
    rw [galInd, homDim_ind, comp_one]

variable [CharZero k]

lemma char_galInd_galConj_rat : (X.galInd e).char v.galConj =
    ∑ w : InfinitePlace F, if w.IsReal then X.char w.galConj else 0 := by
  have h := (X.galInd e).twice_plusDim v
  rw [plusDim_galInd_rat, dim_galInd X e e.finite, Subsingleton.elim e.base (algebraMap ℚ F),
    RingHom.degree_algebraMap, ← InfinitePlace.sum_mult_eq] at h
  push_cast at h
  rw [← sub_eq_of_eq_add' h, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w.IsReal
  · have hm : w.mult = 1 := InfinitePlace.mult_isReal ⟨w, hw⟩
    rw [ite_eq_left hw, hm, twice_plusDim]
    simp
  · have hm : w.mult = 2 :=
      InfinitePlace.mult_isComplex ⟨w, w.isReal_or_isComplex.resolve_left hw⟩
    rw [ite_eq_right hw, hm, plusDim_complex _ _ (w.absDegree_comp.trans hm)]
    simp

end OAI.NumberTheory.Langlands.FRep
