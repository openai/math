module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.CoverageChecks
import OAI.Tactic.SIMD.Tactic

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof

-- Check the fields sequentially to limit peak memory.
set_option Elab.async false in
public theorem coverage_checks : CoverageChecks where
  tickets := by simd
  queen := by simd
  corners := by simd
  spread := by simd
  paths := by simd
  prefixEq := by simd

end OAI.Geometry.PlaneColoring.Book.AtlasProof
