module

public import OAI.NumberTheory.Langlands.BlochKato.CentralMultiplicity
public import OAI.NumberTheory.Langlands.BlochKato.CentralLaw
public import OAI.NumberTheory.Langlands.HarmonicLaw
import OAI.NumberTheory.Langlands.Representation.Stationary
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Harmonic multiplicity
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands
open Langlands.GlobalLanglandsGroup Langlands.HeckeLFunctions Langlands.EulerData

variable [PeriodRings] [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [FullLocal K] [HasLoc K] [EulerBounds K] [CentralLaw K]
    (H : HilbRep (TimeGroup K)) [HarmonicLaw H]

theorem centralMultiplicity (spectral : SpectralAnalyticTheorem)
    (bridge : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
      (P : Param (ZF K e)), P.fullEuler = P.locFamily.euler) :
    CentralMultiplicity H := by
  constructor
  intro F _ _ e p _ ι X h w R u g
  obtain ⟨Y,i⟩ := u
  have t := (H.resTime (KF K e)).rep.homFromCongr i.some
  have : FiniteDimensional ℂ (Y.rep.ρ.IntertwiningMap (H.resTime (KF K e)).rep) :=
    HarmonicLaw.finite_from H _ Y
  have q : (Y.cl.toParam).char = R.char := by
    rw [URep.Class.char_toParam,URep.char_cl,i.char,Y.char_rep]
  refine ⟨t.symm.finiteDimensional, ?_⟩
  rw [t.finrank_eq]
  refine (HarmonicLaw.center_L H spectral Y).symm.trans ?_
  rw [URep.Class.euler,bridge]
  apply CentralLaw.ord e h w
  rw [URep.Class.toParam_dual]
  rcases g with g|g
  · right; rw [Param.ext (q.trans g)]
  · left; rw [Param.ext (q.trans g),Param.dual_dual]

end OAI.NumberTheory.Langlands.BlochKato
