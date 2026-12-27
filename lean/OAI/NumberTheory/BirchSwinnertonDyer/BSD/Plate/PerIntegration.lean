module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmComparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSCompare

/-!
# Smooth periods are integration

The smooth-global comparison agrees, on all diagrams, with evaluation
on smooth cubes by integration. This follows from the ladder of comparisons:
after mapping to derived sections of smooth cube cochains both comparison
maps are the one induced by the unit from the constant sheaf.

In particular for singletons we deduce the formula for the value
of the Betti period on a smooth homology class.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Theory Sing

variable (D : Dia StageCat)

namespace GSS

private lemma compare_ct (M : Type) [AddCommGroup M] (x) :
    (fromSS M).ev D ((SS.restrict M).ev D
      ((D.metrizable_map _ StageCat.space_metrizable).ctPer M x)) =
      (fromCS M).ev D x := by
  rw [← DG.Hom.comp_apply, ← Hom.ev_comp, ← restrict_fromSing,
      ← restrict_fromCS, Hom.ev_comp, Hom.ev_comp,
      DG.Hom.comp_apply, DG.Hom.comp_apply]
  exact congrArg _ ((D.metrizable_map _ StageCat.space_metrizable).fromSing_ctPer x)

private lemma compare_smPer (x) :
    (fromSS ℂ).ev D ((SS.restrict ℂ).ev D (D.smPer x)) = integrate.ev D x := by
  obtain ⟨y,rfl⟩ := (Sm.unit_bijective D).2 x
  rw [D.smPer_unit, compare_ct,
      ← DG.Hom.comp_apply, ← Hom.ev_comp, integrate_unit]

end GSS

namespace Dia

/-- The period on global smooth de Rham agrees with integration. -/
theorem restrict_globPer (x) :
    (SS.restrict ℂ).ev D (D.globPer x) = SS.integrate.ev D x := by
  apply ((GSS.fromSS ℂ).ev_bijective D (fun _ => GSS.fromSS_qi _ _)).1
  rw [← D.smPer_fromGlob, GSS.compare_smPer, ← DG.Hom.comp_apply,
      ← Hom.ev_comp, GSS.integrate_fromGlob, Hom.ev_comp, DG.Hom.comp_apply]

theorem restrict_globPer_raw (x) :
    (SS.restrict ℂ).ev D (D.globPer x) =
      (SS.quotient ℂ).ev D (SmRawTh.integrate.ev D x) := by
  rw [restrict_globPer, ← DG.Hom.comp_apply, ← Hom.ev_comp, SS.quotient_integrate]

end Dia

namespace SS

variable (M : Type) [AddCommGroup M]

theorem restrict_ev_bijective : Bijective ((restrict M).ev D) :=
  (restrict M).ev_bijective D (fun _ => restrict_qi _ _)

theorem quotient_ev_bijective : Bijective ((quotient M).ev D) :=
  (quotient M).ev_bijective D (fun _ => quotient_qi _ _)

theorem integrate_ev_bijective : Bijective (integrate.ev D) := by
  have e : ⇑(integrate.ev D) = ((restrict ℂ).ev D) ∘ D.globPer :=
    funext fun x => (D.restrict_globPer x).symm
  rw [e]
  exact (restrict_ev_bijective D _).comp D.globPer_bijective

theorem integrate_qi (X : StageCat) : (integrate.app X).QI :=
  integrate_ev_bijective (.of X)

end SS

namespace SmRawTh

variable (M : Type) [AddCommGroup M]

theorem restrict_ev_bijective : Bijective ((restrict M).ev D) :=
  (restrict M).ev_bijective D (fun _ => restrict_qi _ _)

theorem integrate_ev_bijective : Bijective (integrate.ev D) := by
  rw [← (SS.quotient_ev_bijective D ℂ).of_comp_iff']
  change Bijective (((SS.quotient ℂ).ev D).comp (integrate.ev D))
  rw [← Hom.ev_comp, SS.quotient_integrate]
  exact SS.integrate_ev_bijective D

theorem integrate_qi (X : StageCat) : (integrate.app X).QI :=
  integrate_ev_bijective (.of X)

end SmRawTh

namespace Stage

variable {X : Type} [TopologicalSpace X] (A : Stage X)

theorem toSm_per (b) :
    (toSm A ℂ).H (A.per b) = (Sing.integrate A).H b :=
  Dia.restrict_globPer (.of (.of A)) b

theorem toSm_per_raw (b) :
    (toSm A ℂ).H (A.per b) = (smQ A ℂ).H ((integrateRaw A).H b) :=
  Dia.restrict_globPer_raw (.of (.of A)) b

theorem bEval_per (a) (ha : A.dR.Cycle a) (x) (hx : (SmCh A).Cycle x) :
    bEval X ℂ (A.per (A.dR.cl a ha))
      ((Ch X).cl (forgetCh A x) ((forgetCh A).cycle hx)) =
      integrateRaw A a x := by
  refine bEval_smQ _ ((integrateRaw A).cycle ha) _ ?_ _ hx
  rw [toSm_per_raw, DG.Hom.H_cl, DG.Hom.H_cl]

end Stage

namespace Sing

variable {X : Type} [TopologicalSpace X] (A : Stage X)

theorem integrate_qi : (integrate A).QI :=
  SS.integrate_qi (.of A)

theorem integrateRaw_qi : (integrateRaw A).QI :=
  SmRawTh.integrate_qi (.of A)

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
