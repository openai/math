module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationScreenBands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureScreenBands

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

/-- On any ordinary display, including that in every edition. -/
theorem Ordinary.Correct.bands [HaveSun] {B : Base} [B.Valid] {T C o}
    {D : Ordinary B T C o} (h : D.Correct) : First.ScreenBands D.screen := by
  have := h.lift
  have := h.mirror
  let := First.screenBandsAPI
  exact First.ScreenBandsAPI.bands D.lift _ h.screen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
