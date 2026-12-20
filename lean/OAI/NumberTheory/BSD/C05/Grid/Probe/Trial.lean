module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Defs
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Score
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Line

/-!
# Two-pair test specification for the selection proof

A trial at thickness L consists of a test diagram and a point at which
to freeze. Its required properties (`Trial.Spec`) are:

* on the open box, lower bound in terms of charge for full grids;
* with first diagonal widths at least one, OK probe (score upper bound);
* rough upper estimate without the box constraint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe


open ShaFiniteness Stage

structure Trial where
  test : DTest Ax
  point : DFace Line
  isPoint : point.Point

namespace Trial
variable (t : Trial) (L : ℝ) {C : Stage}

@[implicit_reducible]
def probe (X : DWidth Ax) : Probe where
  test := t.test
  width := L • X
  fee := L^4 * charge (X false) (X true)
  rate := (L^4)⁻¹
  rate_nonneg := by positivity
  point := t.point
  isPoint := t.isPoint

structure Spec (M : MarkAlg) (k : C.Scalars Kalg) : Prop where
  ample (X : DWidth Ax) (hx : ∀ b, OpenBox (X b)) (d : GDiag M Ax C)
      (hd : d.Grid k 1) (full : ∀ f, d.FullAt 1 f) :
      L^4 * charge (X false) (X true) ≤ t.test.vol d (L • X)
  ok (X : DWidth Ax) (hx : ∀ b, OpenBox (X b)) (hw : ∀ b, 1 ≤ L * X b 0 0) :
      (t.probe L X).OK M k
  bound (X : DWidth Ax) {r : ℝ} (hr : 1 ≤ r) (hx : ∀ b i, X b i i ≤ r)
      (d : GDiag M Ax C) (hd : d.Grid k 1) :
      t.test.vol d (L • X) ≤ L^4 * (10 * r)

end Trial
end OAI.NumberTheory.BSD.C05.Probe
