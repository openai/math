module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Gale

/-!
# The comparison machines

Compare two operators of divergence form, one with actual principal matrix,
one with a comparison matrix supplied in the chamber. Both have the
same (base) divergence-form drift and zero potential. See PRS III.G1.

`PipeAPI`: both machines are suitable and the `Gale` solution certificate
holds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

structure Pipe (K : Hy ℝ) (p : Hy ℕ) (R : Hy (V 4 → ℝ)) (A₀ : Hy (V 4 → Mat 4 4))
    (L L₀ : Hy (Ground (LC SymIx ℝ))) : Prop where
  actual : Bill (Budget.poly 0 K) p L.uncurry
  project : Bill (Budget.poly 0 K) p L₀.uncurry
  smooth : Ev (Clear ∞ p L₀.uncurry)
  patch : Bill (Budget.poly 0 K) p A₀ ∧ Ev (Clear ∞ p A₀)
  ballast : Ballast K (shift p) L ∧ Ballast K (shift p) L₀
  gale {r : Hy ℝ} {z : Hy ℂ} : Std 1 r → Ev (r ∈ Icc 0.120 0.130) →
    Ev (1 ≤ ‖z‖) → ‖z‖ ≲[Budget.poly 0 K] 1 → Gale K r (shift p) z R L L₀

class PipeAPI : Prop where
  gale {D : Desk} {R} {G : Hy Fabric}
      (h : D.RawOK) (hs : D.Stock) (hr : D.WeightOK R) (hg : D.Gust G R)
      (b : Bool) {A : Hy (V 4 → Mat 4 4)} (ha : Patch D b (R b) A) :
    Pipe D.K D.p (R b) (expand D.base b A)
      (q b D.base D.d (aof b G)).lc
      (q b D.base D.d (expand D.base b A)).lc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
