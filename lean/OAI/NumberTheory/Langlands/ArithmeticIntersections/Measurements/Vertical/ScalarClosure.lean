module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Factor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal Bose

public theorem stripAPI [Tensor.ScoreAPI] [Process] [Helpers] [ScalarAPI] [NuAPI] :
    StripAPI where
  center {p} _ {N} _ c o r h {t} times gap d hd := by
    obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
    apply Strip.center (a := a) h times gap hd
    exact Strip.factors c o r t d a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
