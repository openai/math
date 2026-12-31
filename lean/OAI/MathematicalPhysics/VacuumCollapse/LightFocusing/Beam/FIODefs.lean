module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Rad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.LeadDef

/-!
# The atlas operator class

We work on the *single* Fourier torus of the packed presentation.
Besides ordinary pseudodifferential operators (`StdOp`) we have
transfers between overlapping charts. Composition does not lead to
longer and longer paths as far as canonical relations are concerned:
the chart transitions form a groupoid with finite orbits.

`FIO Y r b m` is the relevant small class of Fourier integral operators.
It consists of finite (standard size) sums. For a term using the transfer
from mailbox j to mailbox i, we specify the amplitude as a standard-class
operator acting *before* transfer, microsupported on the corresponding
overlap. Central advantages:

* Simple exact algebra by Egorov.
* The frequency leakage is controlled by the actual distortion of
  transitions (even for long compositions).
* We can localize to one mailbox to recover the ordinary calculus there.

The radius tracks where transfers are allowed. E.g. to commute through
`FIO` of radius r with a gain of one order, a scalar-principal-symbol
operator should have symbol compatible with transitions on disks through
that radius; no condition towards the full disk boundaries.

`FTop` is for an operator which, at principal level, is still local:
it differs by lower order (`FIO`) from a standard quantization.

As in Micro, the operators are total linear maps on arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {I J : Type} [Fintype I] [Fintype J]

/-- Atlas operator of order `m`. -/
inductive FIO (Y : Mfd 3) [Pack Y] (r : Rad) (b : Budget) (m : ℝ) :
    Hy (FOp 3 I J) → Prop where
  | of_std {A : Hy (FOp 3 I J)} : StdOp b m A → FIO Y r b m A
  | send (i j : Disk Y) {A : Hy (FOp 3 I J)} : PZone b m {z | Overlap j i r z.1} A →
      FIO Y r b m (deliver i j ∘ₗ A)
  | add {A B : Hy (FOp 3 I J)} : FIO Y r b m A → FIO Y r b m B → FIO Y r b m (A + B)

/-- Slot paint using the atlas calculus. -/
abbrev paint (Y : Mfd 3) [Pack Y] (r : Rad) : Stat.Rf.Paint where
  valid := FIO Y r

/-- Operator with principal symbol `a` and lower-order atlas remainder. -/
abbrev FTop (Y : Mfd 3) [Pack Y] (r : Rad) (b : Budget) (m : ℝ)
    (A : Hy (FOp 3 I J)) (a : Hy (MSym 3 I J)) : Prop :=
  Stat.Rf.Lead (paint Y r) b m A a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
