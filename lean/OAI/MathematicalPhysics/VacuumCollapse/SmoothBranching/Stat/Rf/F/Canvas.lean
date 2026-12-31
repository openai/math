module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Slab

/-!
# Fitting a canvas to an effective slab
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Canvas

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open DeckStat Filter

structure Fits (c : Canvas) (s : Slab) (δ : ℝ) (a : Long) : Prop where
  bg {z} : z ∈ Slab.slab → c.bg =ᶠ[𝓝 z] s.u
  aux {z} : z ∈ Slab.slab → c.aux =ᶠ[𝓝 z] s.Y
  gas {z} : z ∈ Slab.slab → c.gas =ᶠ[𝓝 z] s.gasY
  threshold (z) : (c.base z).threshold = δ / 2
  safe {z} : z ∈ s.guard → (fun y => (c.base y).B) =ᶠ[𝓝 z] 0
  long : c.long = a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Canvas
