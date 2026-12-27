module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossZ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc

/-!
# Kummer in coordinates
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CRep
open scoped TensorProduct

variable (Y : GS ℚ) [Y.IsSemiAV] (p : Nat.Primes)
  {K : Type} [Field K] [CharZero K]
  (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

def kummerCofZ : Y.pts K →+ (Y.cof.over p i).toCRep.H1 :=
  (h1Congr (Y.tpCofIsoOver p i.toRatAlgHom)).symm.toLinearMap.toAddMonoidHom.comp
    ((Y.bc (algebraMap ℚ K)).kummer p)

lemma tpCof_kummerCofZ (x : Y.pts K) :
    h1Congr (Y.tpCofIsoOver p i.toRatAlgHom) (Y.kummerCofZ p i x) =
      (Y.bc (algebraMap ℚ K)).kummer p x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerCofZ_eq_mk_iff (x : Y.pts K) (z : (Y.cof.over p i).toCRep.Z1) :
    Y.kummerCofZ p i x = H1.mk z ↔
      Y.IsKummerLoc p i.toRatAlgHom x (fun g ↦ Y.tateCofEquiv p (z g)) := by
  rw [← (h1Congr (Y.tpCofIsoOver p i.toRatAlgHom)).injective.eq_iff, tpCof_kummerCofZ,
    h1Congr_apply, Hom.H1_mk, kummer_eq_mk_iff]
  rfl

def kummerCofQ : Y.pts K →+ (Y.cof.over p i).V.H1 :=
  (Y.cof.over p i).inc.H1.toAddMonoidHom.comp (Y.kummerCofZ p i)

lemma kummerCofQ_apply (x) :
    Y.kummerCofQ p i x = (Y.cof.over p i).inc.H1 (Y.kummerCofZ p i x) := by rfl

/-- Global Kummer in integral coordinates. -/
def kummerCofGlobalZ : Y.pts ℚ →+ (Y.cof.matRep p).toCRep.H1 :=
  (h1Congr (Y.tpCofIso p)).symm.toLinearMap.toAddMonoidHom.comp (Y.kummer p)

def kummerCofGlobalQ : Y.pts ℚ →+ (Y.cof.matRep p).V.H1 :=
  (Y.cof.matRep p).inc.H1.toAddMonoidHom.comp (Y.kummerCofGlobalZ p)

lemma kummerCofGlobalQ_apply (x) :
    Y.kummerCofGlobalQ p x = (Y.cof.matRep p).inc.H1 (Y.kummerCofGlobalZ p x) := by rfl

lemma tpCof_kummerCofGlobalZ (x) :
    h1Congr (Y.tpCofIso p) (Y.kummerCofGlobalZ p x) = Y.kummer p x :=
  LinearEquiv.apply_symm_apply _ _

lemma kummerCofGlobalZ_eq_mk_iff (x : Y.pts ℚ) (z : (Y.cof.matRep p).toCRep.Z1) :
    Y.kummerCofGlobalZ p x = H1.mk z ↔
      Y.IsKummer p x (fun g ↦ Y.tateCofEquiv p (z g)) := by
  rw [← (h1Congr (Y.tpCofIso p)).injective.eq_iff, tpCof_kummerCofGlobalZ,
    h1Congr_apply, Hom.H1_mk, kummer_eq_mk_iff]
  rfl

lemma rest_kummerCofGlobalZ (x) :
    (Y.cof.matRep p).toCRep.restH1 (GalAbs.ratRest i) (Y.kummerCofGlobalZ p x) =
      Y.kummerCofZ p i (Y.extend ℚ K x) := by
  obtain ⟨z,h⟩ := H1.mk_surjective (Y.kummerCofGlobalZ p x)
  rw [← h, restH1_mk]
  let z' := (Y.cof.matRep p).toCRep.restZ1 (GalAbs.ratRest i) z
  apply Eq.symm
  apply (Y.kummerCofZ_eq_mk_iff p i (Y.extend ℚ K x) z').mpr
  exact ((Y.kummerCofGlobalZ_eq_mk_iff p x z).mp h.symm).loc i.toRatAlgHom

lemma rest_kummerCofGlobalQ (x) :
    (Y.cof.matRep p).V.restH1 (GalAbs.ratRest i) (Y.kummerCofGlobalQ p x) =
      Y.kummerCofQ p i (Y.extend ℚ K x) := by
  obtain ⟨z,h⟩ := H1.mk_surjective (Y.kummerCofGlobalZ p x)
  rw [kummerCofGlobalQ_apply, kummerCofQ_apply, ← rest_kummerCofGlobalZ, ← h,
    SHom.H1_mk, restH1_mk, restH1_mk]
  exact ((Y.cof.over p i).inc.H1_mk ((Y.cof.matRep p).toCRep.restZ1 _ z)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
