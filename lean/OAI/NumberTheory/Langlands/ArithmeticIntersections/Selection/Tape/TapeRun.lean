module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Anchor
import OAI.NumberTheory.Langlands.LMS.RailPull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape

open Arith Meters

variable {B : Base} {K : LabelKit} {o : Loom K} {T : Script K} [HaveSys]

def run [LengthComplete B.R.G] {S : Stage B o} (P : Tape S T) (t : PosReal) :
    Run B T (S.regs t) where
  line := S.anchor t
  shot := P.shot t
  sample := P.sample t

variable [Coherent B.R] {S : Stage B o}

def Level (P : Tape S T) : Prop :=
  ∀ t, (P.run t).Level t

lemma Fired.run (hS : S.Valid) {P : Tape S T} {E} (h : P.Fired E) (t : PosReal) :
    (P.run t).Fired E o.rate t where
  lines := {
    rail := hS.rail.pull (o.grid.part t)
    speed := hS.anchor_speed t
    gaussian := hS.anchor_gaussian t
    clear := hS.anchor_clear t
  }
  smooth := h.smooth t
  sampleGaussian := h.sampleGaussian t
  shotGaussian := h.shotGaussian t
  height := h.height t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape

