module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Wide
public import OAI.NumberTheory.Langlands.GaussianDefs

/-!
# The backing setup for selection

An ordinary stage has public labels on an OrdFrame. A physical
stage works exactly the same way: it uses e.g. an OrdFrame
with one copy, the multiplicity being put into rate functors.

The backing setup before selection comprises registers on a
much larger kit: all internal finite labels (without rate bound).
On an enlargement of the finite-rate kit where a copy is
replaced by many slots, we have arithmetic anchor flags.

See `Tape` for payloads to be selected on this stage.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Arith

/-- The slot repetition setup before choosing any registers.
Use `OrdFrame.loom`. By working abstractly over the loom,
we also keep the public kit abstract. -/
structure Loom (K : LabelKit) where
  proto : OrdFrame
  grid : Grid K proto.kit
  rate : Lab K → ℝ
  rate_part (t : Time) (A : Lab K) :
    proto.labScale.rate (grid.part t A) = t.val * rate A

variable {K : LabelKit}

structure Stage (B : Base) (o : Loom K) [LengthComplete B.R.G] where
  wide : Regs o.proto.wide.groupoid B.R
  line (A : Lab o.proto.kit) : ℝ → B.R.generic (wide.row (o.proto.enlarge A))

namespace Stage

variable {B : Base} {o : Loom K}

section
variable [LengthComplete B.R.G] (S : Stage B o)

/-- Registers on all finite-rate proto labels. -/
@[instance_reducible]
def proto : Regs o.proto.kit.groupoid B.R :=
  S.wide.pull o.proto.enlarge.sg

/-- Registers on public labels. -/
@[instance_reducible]
def regs (t : PosReal) : Regs K.groupoid B.R :=
  S.proto.pull (o.grid.part t).sg

abbrev row (t : PosReal) (A : Lab K) := (S.regs t).row A

/-- The public line. -/
def anchor (t : PosReal) (A : Lab K) : ℝ → B.R.generic (S.row t A) :=
  S.line (o.grid.part t A)

end

open ProbabilityTheory

/-- Validity of the anchor data. -/
structure Valid [Coherent B.R] (S : Stage B o) : Prop where
  rail : LMS.Rail B.R.generic S.proto.toSGFun S.line
  speed (A) : dist (S.line A 1) 0 ^ 2 = o.proto.labScale.rate A
  gaussian (A r) : displacement 0 (S.line A r) =
    gaussianReal 0 (dist (S.line A r) 0 ^ 2).toNNReal
  clear (A r) : B.R.rowCost (S.line A r) = 0

end Stage
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
