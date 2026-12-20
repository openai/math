module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.LeafService
public import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.LimitAtom

/-! # Realization service from the geometry and numerical calibration -/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room

public theorem service [LeafService] [Calib.Service] : Service where
  exists_room hG _ R _ _ L _ S _ h := by
    obtain ⟨r, eq, rfl, actual⟩ := LeafService.actual hG R L S h
    obtain ⟨secants, calib⟩ := Calib.Service.finish r
    exact ⟨r, eq, {
      toQueryLaw := actual.toQueryLaw
      toTrialLaw := actual.toTrialLaw
      toSecants := secants
      skyLaw := inferInstance
      atomLaw := r.limit_atomLaw actual.stable actual.diag
      calib := calib
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Room
