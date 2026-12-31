module

public import OAI.Geometry.PlaneColoring.Book.SoundProof.PipeChecks
import OAI.Tactic.SIMD.ForallCodec
import OAI.Tactic.SIMD.Tactic

open OAI.Tactic

namespace OAI.Geometry.PlaneColoring.Book.SoundProof
open SIMD

-- Check the fields sequentially to limit peak memory.
set_option Elab.async false in
public theorem pipe_checks : PipeChecks where
  stock := by refine all_codec ?_; simd
  spines := by refine all_codec₂ ?_; simd
  masks := by refine all_codec₂ ?_; simd
  short := by refine all_codec₃ ?_; simd
  long := by refine all_codec₂ ?_; simd
  strict := by simd

end OAI.Geometry.PlaneColoring.Book.SoundProof
