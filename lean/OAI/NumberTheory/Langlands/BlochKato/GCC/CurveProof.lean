module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Curve
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Match
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-! # Response for the dual and curve coefficient identification -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open GlobalLanglandsGroup GaloisReciprocity

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

variable [PeriodRings] [Weak K] [LiftAPI K] [SatakeAPI K]

variable (K ι)

lemma response_dual (e : ClosureHom ℚ F) (h : X.Geometric) :
    response K ι e X.dual = (response K ι e X).dual := by
  simp only [response, Param.dual_comp, (satake K e ι h).dual.aut_eq]

variable [LocalWDData] [IsobarReciprocity] [FinMatch K] [LocCompatible K]
  [GeoWeightPurity] [GeoAPI] [LocSM1 K] [HasCoeff K] [ParamCorr K]

theorem curveSystem_of : CurveSystem K ι := by
  intro F _ _ e X hg hs
  have hw := geometricWeight_spec ι hg hs
  refine ⟨hw, simple_curveType K ι e hg hs, continuous_curveType K ι e X, ?_⟩
  obtain ⟨I, hI⟩ := (IsobarReciprocity.result hg.dual hw.1.dual).1.exists
  have sp := hI.spec hg.dual hw.1.dual
  have hd : I.rank = X.dim := by simpa using sp.rank
  have : NeZero X.dim := ⟨hs.dim_pos.ne'⟩
  obtain ⟨π, rfl⟩ := (I.cuspidal_iff_of hd).mp (sp.cuspidal.mpr hs.dual)
  refine ⟨π, this, fun τ => ⟨fun h => (Isobar.of_inj _ _).mp
    (h.unique hI hg.dual hw.1.dual), fun h => h.symm ▸ hI⟩, ?_⟩
  have h := coeff_response K e hg.dual hw.1.dual hI
  rw [response_dual K ι e hg, Isobar.globalParam, Isobar.coeff_of] at h
  refine (coeff K e π).dual.rep_toParam.symm.trans ?_
  rw [URep.Class.toParam_dual, h, Param.dual_dual]
  exact rep_response ..

end OAI.NumberTheory.Langlands.BlochKato.GCC
