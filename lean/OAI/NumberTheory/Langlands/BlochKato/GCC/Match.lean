module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Response
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext
import OAI.NumberTheory.Langlands.ParamBridge

/-! # Curve response ↔ isobar matching; finite-place local-global actuation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

variable [PeriodRings] [LocalWDData]
  [Weak K] [LiftAPI K] [FinMatch K] [LocCompatible K]
  {w : ℤ}

variable (K e)

lemma locFin_response (hg : X.Geometric) (hw : X.HasWeight ι w) (v : FinPlace F) :
    (response K ι e X).locFin v = (normalizedWD ι X w v).toParam := by
  rw [response_eq_twist K ι e hg hw, normalizedWD, WD.toParam_twist,
    FinMatch.toParam (K := K) e hg hw, Param.locFin_twist]

variable [IsobarReciprocity]

theorem actuation [GeoWeightPurity] (ι : QpBar p ≃+* ℂ) : Actuation K ι := by
  intro F _ _ e X hg hs
  obtain ⟨hw, hwa⟩ := geometricWeight_spec ι hg hs
  refine ⟨hwa, rep_response K ι e X, locFin_response K e hg hw, ?_⟩
  obtain ⟨I, hI⟩ := (IsobarReciprocity.result hg hw).1.exists
  have h := hI.spec hg hw
  intro v
  change (normalizedWD ι X _ v).cl = (normalizedWD ι X _ v).toParam.wd
  rw [h.toParam, h.actual hs.semisimple]

variable [LocSM1 K] [HasCoeff K] [ParamCorr K] {I : Isobar F}


lemma coeff_response (hg : X.Geometric) (hw : X.HasWeight ι w)
    (h : IsobarMatch ι X w I) :
    I.globalParam K e = response K ι e X := by
  apply LocSM1.ext_aFrob
  apply Filter.Eventually.of_forall
  intro v
  suffices H : (I.globalParam K e).locFin v = (response K ι e X).locFin v from
    congrArg (fun P => P.char (WeilDegree.frob _, 1)) H
  rw [locFin_response K e hg hw, (h.spec hg hw).toParam,
    ParamCorr.params K e, Param.locFamily_finite]

lemma match_response [Corr K] (hg : X.Geometric) (hw : X.HasWeight ι w) :
    IsobarMatch ι X w I ↔ I.globalParam K e = response K ι e X := by
  refine ⟨coeff_response K e hg hw, fun h => ?_⟩
  obtain ⟨J, hJ⟩ := (IsobarReciprocity.result hg hw).1.exists
  have : I = J := Isobar.globalParam_injective K e (h.trans (coeff_response K e hg hw hJ).symm)
  exact this ▸ hJ

end OAI.NumberTheory.Langlands.BlochKato.GCC
