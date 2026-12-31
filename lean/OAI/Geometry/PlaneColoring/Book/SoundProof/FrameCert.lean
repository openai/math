module

public import OAI.Geometry.PlaneColoring.Book.SoundProof.FrameChecks
import OAI.Tactic.SIMD.ForallCodec
import OAI.Tactic.SIMD.Tactic

open OAI.Tactic

namespace OAI.Geometry.PlaneColoring.Book.SoundProof
open SIMD

-- Check the fields sequentially to limit peak memory.
set_option Elab.async false in
public theorem frame_checks : FrameChecks where
  base := by refine all_codec ?_; simd
  colors := by refine all_codec₂ ?_; simd
  low := by refine all_codec₂ ?_; simd
  high := by refine all_codec₃ ?_; simd
  stab := by refine all_codec₂ ?_; simd

end OAI.Geometry.PlaneColoring.Book.SoundProof
