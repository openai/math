module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.IncidenceChecks
import OAI.Tactic.SIMD.ForallCodec
import OAI.Tactic.SIMD.Tactic

open OAI.Tactic

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open SIMD

-- Check the fields sequentially to limit peak memory.
set_option Elab.async false in
public theorem incidence_checks : IncidenceChecks where
  rays := by simd
  orientations := by refine all_codec₂ ?_; simd
  costs := by simd
  links := by simd
  bars := by simd

end OAI.Geometry.PlaneColoring.Book.AtlasProof
