module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Res
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# A slice of the gas

We build exact vacuum data sequences in 'packed' form; `Folio` and
`Sheet` are the types of our inputs and geometric outputs.

All fields are on the single Fourier torus, where coherence is required
on mailbox overlaps (with tensorial change of components). We leave
a margin; constructed fields are coherent only on the smaller radius
0.52, still ample for extracting data on the manifold, and for applying
a window of radius 0.5 to get initial data in the evolution procedure.

Here `d : Pair` consists of a Riemannian metric and a second fundamental
form in SB's conventions. `gas` uses SB's convention of past-pointing
covectors. Besides `Folio.Well` we will impose that the initial ADM
constraint residual agrees with the gas (see `Balance`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix
open SmoothBranching.Constraint Pack SmoothBranching.Micro Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

structure Folio (Y : Mfd 3) where
  base : Pair
  gas : PS 3 → ℝ
  D : Set Y

/-- Tensorial coherence on overlaps. -/
def Consistent (Y : Mfd 3) [Pack Y] (r : ℝ) (d : Pair) : Prop :=
  ∀ ⦃i j : Disk Y⦄ ⦃x⦄, Overlap i j r x →
    pull (d (move i j x)).1 (jmat i j x) = (d x).1 ∧
    pull (d (move i j x)).2 (jmat i j x) = (d x).2

variable {Y : Mfd 3} [Pack Y]

def Folio.support (f : Folio Y) : Set Y :=
  closure {p | ∃ (i : Disk Y) (x η : V 3),
    x ∈ disk i 0.9 ∧ (patch i).symm x = p ∧ f.gas (x, η) ≠ 0}

structure Folio.Well (f : Folio Y) : Prop where
  valid : Valid f.base
  per : TPer f.base
  cd : ContDiff ℝ ∞ f.base
  consistent : Consistent Y 0.9 f.base
  gas_per (η) : TPer (fun x => f.gas (x, η))
  gas_cd : ContDiff ℝ ∞ f.gas
  gas_consistent {i j : Disk Y} {z : PS 3} :
    Overlap i j 0.9 z.1 → f.gas (jumpP i j z) = f.gas z
  band : ∃ r R, 0 < r ∧ ∀ z, f.gas z ≠ 0 → ‖z.2‖ ∈ Icc r R
  nn : 0 ≤ f.gas
  openD : IsOpen f.D
  contained : f.support ⊆ f.D

structure Sheet (f : Folio Y) (d : Pair) : Prop where
  valid : Valid d
  per : TPer d
  cd : ContDiff ℝ ∞ d
  consistent : Consistent Y 0.52 d
  solved {i : Disk Y} {x} : x ∈ disk i 0.52 → Res 0 d x = 0
  fixed {i : Disk Y} {x} :
    x ∈ disk i 0.52 → (patch i).symm x ∉ f.D → d x = f.base x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
