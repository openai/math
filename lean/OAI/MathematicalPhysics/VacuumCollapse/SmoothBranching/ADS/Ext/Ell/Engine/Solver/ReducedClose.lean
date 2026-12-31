module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver.ReducedEnds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ShootTheory

/-!
# Nonlinear response on the whole bolt problem

Compact real sources on the stationary belt, in the symmetry class.
Existence, quantitative bounds for sources possibly concentrating in
a meridian, and local-to-global recovery. The providers here use the
linear a priori bounds and the linear Schwarzschild solver.

This is related to the ADS manuscript — in
particular, reducing at Kerr, recovering gauge via vector inversion,
decay with weight -4/5, and bolt regularity. Rather than proving
that proposition literally (e.g., its L⁸ theory), we prove what's
needed including a nonlinear solution theory in weighted Hölder
norms. As in the manuscript we use Schwarzschild inversion as an
input to handle small spin. Here that input is `GlobalTheory` and
`ShootTheory`. The step from bolt regularity up to the horizon to
extension across it isn't in this folder; see `Ell.Chart`.

Reading map (in this folder; within-file section titles also used).
The main proof files are Core (including Picard and Variation),
Geometry (including Atlas and Source), Response (including
Bootstrap and Params), Uniform, and Ends (including Decay and
Corona):

* `Space`: Definitions of the linear equations, bolt problem,
  spaces, weights, Hölder norms, meridian scale. `Cost`:
  microscope test for the cost.
* `Poly`, `Gauge`, `Theory`: Plain formulas in jets; gauge identities;
  naturality under chart switching.
* `Geometry`: Nonlinear equations we actually solve. The
  cosmological term is cut off conservatively (lapse cutoff)
  towards the asymptotically flat end. A pair of fields on linked
  charts, centered at the rotating solution. `Bootstrap`: regularity.
* `Picard`: We've lifted the norms to arrays; each slot is
  a value and a finite difference quotient of jets at a pair of
  points (weighted at the first point). The Schwarzschild inverse
  has an extension to this (even bigger) array space with uniform
  norm; it gives the correct answer on genuine solutions.
* `Variation`, `Core`, `Atlas`: Smoothness of the nonlinear residual
  in the slot variables for exactly our weights. `Params`:
  Lift and contract. `Response`: Picard iteration and limit on
  genuine smooth fields too.
* `Uniform`: estimates for real compact sources, edit uniqueness.
  Smooth dependence in array variables gives Taylor approximation.
  Also on the gauge defect: the same contraction estimate (now
  covector rank) for the operator in the conservation law.
* `Decay`: Regularity at infinity and the missing input to
  the gauge argument (finiteness of the norm).
* `Corona`, `Ends`: propagation by cutting at an intermediate
  collar and using the global estimate, then conclusions at both ends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

variable [GlobalTheory] [ShootTheory] [ReductionTheory]

lemma inputs : Inputs where
  linear k := ⟨fun α => by
    obtain ⟨C,p,e⟩ := GlobalTheory.bolt_full k α.property
    refine ⟨C,p.le,?_⟩
    intro h u f o _ eq fin D b
    obtain ⟨_,x⟩ := fin
    exact e h.property (Zone.Bound.nonneg b.snd wickTrim_nonempty) o x.faded.fades eq b⟩
  shoot := ⟨fun α => ShootTheory.bolt α.property⟩
  profiles := Solver.profiles

attribute [local instance] respond

variable [GaugeTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory]
  [RegTheory] [CurvatureAPI]

theorem provideMore : MoreTheory := more_theory inputs

variable [EE.Theory]

theorem provideRaw : RawTheory := raw_theory inputs drift_finite
theorem provideFar : FarTheory := far_theory inputs
theorem provideWarm : WarmTheory := warm_theory inputs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Ell.Engine.Solver.provideMore
  SmoothBranching.ADS.Ext.Ell.Engine.Solver.provideRaw
  SmoothBranching.ADS.Ext.Ell.Engine.Solver.provideFar
  SmoothBranching.ADS.Ext.Ell.Engine.Solver.provideWarm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver
