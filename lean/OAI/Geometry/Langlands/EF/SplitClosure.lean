module

public import OAI.Geometry.Langlands.EF.SplitAPI.SplitAPI
public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.Split.Recurse
import OAI.Geometry.Langlands.EF.Split.Pack
import OAI.Geometry.Langlands.EF.BV.Arithmetic

/-! Split API proof from Compactor API. -/

public section

namespace OAI.Geometry.Langlands.EF

theorem splitAPI [Compactor.API] : SplitAPI := by
  obtain ⟨C⟩ := Compactor.API.exists_compactor
  refine ⟨Split.radix C ?_, Split.pack C⟩
  exact @BV.tc_ule

end OAI.Geometry.Langlands.EF
