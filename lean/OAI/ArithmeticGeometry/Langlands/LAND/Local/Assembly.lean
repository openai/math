module

public import OAI.ArithmeticGeometry.Langlands.LAND.LocalAPI.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Horizon
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
import OAI.ArithmeticGeometry.Langlands.LAND.Local.Kit
import OAI.ArithmeticGeometry.Langlands.LAND.Local.Sampling
import OAI.ArithmeticGeometry.Langlands.LAND.Local.PulseLight

/-! # Extracting light from slot samples -/

namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

public theorem assembly [Serre.Available.{0}] [LMS.RevalueAPI.{0}] [HasHorizons]
    [HasWireExtensions.{0}] [LMS.VLimitTheory.{0}] : LocalAPI := by
  intro C _ _ _ _ _ E _ _ K R _ v e F hK exact len pure supply
  obtain ⟨σ, ⟨Z⟩⟩ := Sampling.sample e.system supply
  let s : Loom Sampling.clock.U (Sampling.tests E) C e :=
    ⟨pure, σ, Z.refines, F, AF.scales_one_iff.mpr ⟨exact,len⟩⟩
  let k : Kit (c := Sampling.clock) s E := ⟨K, hK, Sampling.layout, Z⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Station s))
  exact k.pulse.light S

end OAI.ArithmeticGeometry.Langlands.LAND.Local
