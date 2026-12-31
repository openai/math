module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Rechart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs

/-!
# Spaciousness of the expanding chamber

As the steering amplitude tends to zero the metric before neck
stretching tends to a spherical model with an exact double. Use
this for a past cone expansion test on every long ray. Combined
with slow escape through the rear band (a separate clock
calculation after steering) this supplies `HasRoom`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ultra Cyl World World.Signal
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

class RoomAPI : Prop where
  near_double {S : Stage} {n : ℕ} (v : S.Valid n) (hm : S.m = 0)
    {s : Hy ℝ} {g : Hy Fabric}
    (tiny : Near (𝓝[>] 0) s)
    (reg : Ev (Base g ∧ Render.IsCSS g ∧ ContDiffOn ℝ 3 g X))
    (rear : Ev (Base ((Rechart.neck s).fabric g) ∧
      ContDiffOn ℝ 3 ((Rechart.neck s).fabric g) X))
    (lim : TendsCOn 3 uf @g S.g X)
    (slow : ∀ b : ℝ, 0 < b → Ev (∀ t t', SlowExit (ge ((Rechart.neck s).fabric g)) t t' b)) :
    Ev (HasRoom (ge ((Rechart.neck s).fabric g)))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
