module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Picard

/-!
# A weighted iteration

Inner cap of PRS I.I.4; vacuum solve V.D. To solve with a core attached
to a station we use the iteration with a weighted operator; the
degree of accuracy required of the proposal, and the budgets on the
iteration variables and defect, are as in the station iteration.
Here is the interface specifying that this works. The waves are in the
same variables as for the station, and are to vanish on a region where
the weight is allowed to differ from one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Render.ModuleShortcut
open Cyl Set Filter

/-- Gauge-fixed equation in the weighted variables. -/
@[irreducible]
def white (Ω : Weight) (d : Core) (x : Tensor) (y : Y) : Force :=
  let h := Ω.val • pert x y
  (Ω.val⁻¹ • (grav (d.g + h) + gaugeZ d.block (gaugeC d.block h - Ω.val • y.a)), 0)

/-- Equation, model, response parameter and splitting offset. -/
def imprinting (Ω : Weight) (op : Op) (z : Y) : Page.Form where
  lin := op
  vac := white Ω
  tint := {
    toFun := fun y => Ω.val • y.u
    map_add' := fun y z => by rw [map_add, smul_add]
    map_smul' := fun c y => by rw [map_smul]; exact smul_comm ..
  }
  offset := z

class FormAPI : Prop where
  start [Freq] [Later] {l : Hy ℕ} {t : Stat.D.Tune} {D : Hy Page}
      {Ω : Hy Weight} {r : Hy ℝ} {op : Hy Op}
      {p : Hy Proposal} {pipe : Hy Page.Pipe} :
    Calendar.Good (Calendar.one l D.d) → t.Good →
    Ev (HatchOp D.d Ω r op) → Std 1 Ω →
    GoodProposalWith op (Calendar.one l D.d) t p pipe →
    Ready (Calendar.one l D.d) t D.d D.X D.V →
    Ev (∀ y x, rad x ≤ 2*r → D.X y x = 0) →
    Page.Good (Calendar.one l D.d) t p pipe D (imprinting Ω op 0) t.k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell
