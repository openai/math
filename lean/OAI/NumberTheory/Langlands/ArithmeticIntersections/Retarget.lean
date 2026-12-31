module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid

/-! # Changing just the physical script's assertion tower -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Meters Arith

lemma Meters.Physical.Test.change {T p A}
    {x y : Term Physical.samples Physical.shots p A} {d}
    (h : Physical.Test T .always x y d) (T') : Physical.Test T' .always x y d := by
  cases h with
  | dist _ hu hv => exact .dist _ hu hv
  | direct _ _ hu hv => exact .direct _ _ hu hv
  | project _ _ _ hu => exact .project _ _ _ hu
  | act _ _ _ _ _ a b c d => exact .act _ _ _ _ _ a b c d

namespace Selection.Run
variable {B : Base} [HaveSys] {T : PlaceTower} {F : Regs finiteKit.groupoid B.R}

def retarget [LengthComplete B.R.G] (P : Run B (Physical.script T) F)
    (T' : PlaceTower) : Run B (Physical.script T') F where
  line := P.line
  shot := P.shot
  sample := P.sample

variable [Coherent B.R] {P : Run B (Physical.script T) F} {k : PosReal}

lemma Fired.retarget {E r} (h : P.Fired E r k) (T') : (P.retarget T').Fired E r k where
  lines := h.lines
  smooth := h.smooth
  sampleGaussian := h.sampleGaussian
  shotGaussian := h.shotGaussian
  height := h.height

lemma Level.retarget (h : P.Level k) (T') : (P.retarget T').Level k := h

end Selection.Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections
