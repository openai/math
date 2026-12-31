module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Layout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Outputs of the physical reduction

These algebraic functions build the evolution RHS. `tors m (a,De)` is
torsion, up to time derivatives; `sqSpin a a` the quadratic spin term;
`hout m r` extracts the evolution and charge slots from curvature `r`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix SmoothBranching.VRing

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.CEFE.Wave

def tors (m : Mat 4 4) (x : In₀) : Out₁ :=
  x.2 + w11 LorAlg.act x.1 (colegs m)

def hread (m : Mat 4 4) (h : Tri HP) : Out₀ :=
  (EA m h, h 0)

def hout (m : Mat 4 4) (r : Two LorAlg) : Out₀ :=
  hread m (hWedge (colegs m) r)

def sqSpin (a b : Spin) : Two LorAlg :=
  (2 : ℝ)⁻¹ • w11 LorAlg.br a b

lemma sqSpin_diag (a : Spin) : sqSpin a a = lSquare a := by vring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
