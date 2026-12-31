module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameReturn.FrameReturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSuffices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop
import OAI.NumberTheory.Langlands.Base.Good

/-! The point from any frame follows by extraction after toric return. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Toric

theorem pointFrame [FrameReturn] [ExtractAPI] : FrameSuffices where
  point {B} _ _ {G} _ _ {_ _ s} v p := by
    obtain ⟨_,⟨r⟩⟩ := B.ordinary
    obtain ⟨a,b⟩ := FrameReturn.returns r v p
    have k : 0 < s.g := Nat.cast_pos.mpr Nat.card_pos
    exact ExtractAPI.point r s.ray s.split v.ray
      (fun m => v.away m rfl) (fun _ m => Pulse.batch (p.mono m) k) a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
