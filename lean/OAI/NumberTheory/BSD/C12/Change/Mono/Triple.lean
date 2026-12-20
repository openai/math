module
public import OAI.NumberTheory.BSD.C06.Poly.Tests
public import OAI.NumberTheory.BSD.AG.Widths.Sq
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.C06.Poly.Extend
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Row

/-!
# Axes and ray blocks for changing the curve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Change

/-- Original axis and test axes. -/
structure Triple where
  x : Axis
  t : EP.Test
  div_x : x.div = true
  color : x.color = t.a.color
  fresh : x ∉ t.scope

namespace Triple

variable (P : Triple)

abbrev scope : Scope := {P.x} ∪ P.t.scope

theorem parts : FParts₂ {P.x} P.t.scope P.scope :=
  .of_disjoint (by simpa using P.fresh)

theorem x_mem : P.x ∈ P.scope := P.parts.left (by simp)
theorem a_mem : P.t.a ∈ P.scope := P.parts.right P.t.a_mem
theorem b_mem : P.t.b ∈ P.scope := P.parts.right P.t.b_mem

theorem allDiv_x : AllDiv {P.x} := fun _ hi => Finset.mem_singleton.mp hi ▸ P.div_x

theorem allDiv : AllDiv P.scope := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact P.allDiv_x h
  · exact P.t.allDiv h

/-- Diagonal on the three axes. -/
def diag (d a b : ℚ) : Width := d • P.x.sq + P.t.diag a b

def base : Width := P.diag 5 (-1) 1

def delta : Width := FMat.outer (P.x.row - P.t.a.row)

/-- Special widths, to be used for any c and positive u. -/
def ray (c u : ℚ) : Width := c • P.base + u • P.delta

theorem valid_x (d : ℚ) : GoodWidthIn {P.x} (d • P.x.sq) :=
  .qsmul (.sq (by simp) P.div_x) P.allDiv_x _

theorem diag_valid (d a b : ℚ) : GoodWidthIn P.scope (P.diag d a b) :=
  ((P.valid_x d).mono P.parts.left).add ((P.t.good_diag a b).mono P.parts.right)

theorem base_valid : GoodWidthIn P.scope P.base :=
  P.diag_valid ..

theorem row_valid : GoodRowIn P.scope P.t.a.color (P.x.row - P.t.a.row) :=
  (GoodRowIn.axis P.x_mem P.color P.div_x).sub (.axis P.a_mem rfl P.t.div_a)

theorem delta_valid : GoodWidthIn P.scope P.delta :=
  P.row_valid.outer

theorem ray_valid (c u : ℚ) : GoodWidthIn P.scope (P.ray c u) :=
  (P.base_valid.qsmul P.allDiv _).add (P.delta_valid.qsmul P.allDiv _)

theorem ray_eq (c u : ℚ) :
    P.ray c u = P.diag (5*c) (-c) c + u • P.delta := by
  simp only [ray, base, diag, EP.Test.diag, Rat.cast_smul_eq_qsmul]
  module

end Triple
end OAI.NumberTheory.BSD.C12.Change
