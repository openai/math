module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.CategoryTheory CategoryTheory Log Common
open P3.Raw (Sheet)

variable {C : Context} (P : Pool C) {Y : Primary} (m : Marking Y)

/-- Integral Lie quotient is unchanged under a marking. -/
lemma isIso_mark_mapJ : IsIso (P.mapJ m.ι) :=
  P.isIso_mapJ m.ι m.π m.designated (Coeff.DRWeights.trivial _)

lemma isIso_mark_mapJ_real : IsIso (P.mapJ m.ι).real := by
  have := P.isIso_mark_mapJ m
  infer_instance

/-- The archimedean Lie column of a marking. -/
def wickCol : (Sheet.base C).lamp.real ⟶ (P.J Y).real :=
  have := P.isIso_mark_mapJ_real m
  (Sheet.flame C).hom.real ≫
    P.pathCol m.E (fun i => .const _ (m.lift i)) ≫ (P.projJ m.E).real ≫ inv (P.mapJ m.ι).real

@[reassoc] lemma wickCol_mapJ :
    P.wickCol m ≫ (P.mapJ m.ι).real =
      (Sheet.flame C).hom.real ≫
        P.pathCol m.E (fun i => .const _ (m.lift i)) ≫ (P.projJ m.E).real := by
  simp only [wickCol, Category.assoc, IsIso.inv_hom_id, Category.comp_id]


theorem wickCol_marking (A : AV ℚ) [A.BlochSetup] (i : A.MarkIdx) :
    P.wickCol (A.marking i) =
      (Sheet.flame C).hom.real ≫ P.archVector A.G (A.markLog i) := by
  have := P.isIso_mark_mapJ_real (A.marking i)
  rw [← cancel_mono (P.mapJ (A.marking i).ι).real, wickCol_mapJ, Category.assoc]
  refine congrArg _ (P.pathCol_archVector (A.mark i) (A.markLog i)
    (fun j => .const _ ((A.marking i).lift j)) fun _ => ?_)
  change (A.mark i).per (fun j => ((A.marking i).lift j : ℂ)) = _
  erw [← OneMotive.perZ_eq, A.marking_lift, OneMotive.perZ_single, one_smul]
  exact A.mark_log i ()

lemma wickCol_marking_row (A : AV ℚ) [A.BlochSetup] (i : A.MarkIdx) (l : Module.Dual ℚ A.G.Lie) :
    P.wickCol (A.marking i) ≫ (P.archLie A.G.emptyMotive).row l =
      (A.G.lieDualOver ℝ l (A.markLog i)) • (Sheet.flame C).hom.real := by
  rw [wickCol_marking, Category.assoc, archVector_row, Linear.comp_smul, Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
