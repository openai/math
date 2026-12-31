module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.Symmetry
import OAI.Tactic.SIMD.ForallCodec
import OAI.Tactic.SIMD.Tactic

open OAI.Tactic

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open SIMD

public theorem sym_check : SymCheck := by
  refine all_codec₂ ?_
  simd

end OAI.Geometry.PlaneColoring.Book.AtlasProof
