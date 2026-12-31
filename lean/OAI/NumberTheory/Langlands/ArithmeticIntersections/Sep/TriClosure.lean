module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Ready.Exposure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Single
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Triangle

/-!
# Volume APIs from score rules
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

attribute [local instance] scoreAPI

theorem volXAPI : VolXAPI where
  price hi hl hn := Runway.Good.volLaw ⟨hi,hl,hn⟩
  mean hi h hn := Runway.Ready.meanLaw (h.mono fun _ hg => ⟨hi,hg,hn⟩)
  triangle h hr _ _ _ _ _ _ _ _ _ _ A _ _ _ ha hx hy _ := h.triangle A hr ha hx hy

theorem volAPI : VolAPI :=
  letI := volXAPI
  VolXAPI.legacy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
