module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDiv

/-!
# Conormal coordinate calculations on the drum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Drum
open SmoothBranching
variable (d)

section
variable [UIdx]

theorem represents_jt :
    Zone.Represents d.jt.run (fun z => z 0) :=
  Jet.represents_of _

theorem represents_jx : Zone.Represents d.jx.run x := Jet.represents_of _

theorem represents_jang : Zone.Represents d.jang.run ang := Jet.represents_of _
end

theorem Z_jt (a : Axis) : d.jt.Z a = if a = .time then 1 else 0 := by
  apply Jet.ext; intro i z
  rw [← (d.represents_jt.kerrZ a).eq, Z_coord]
  cases a <;> rfl

theorem Z_jx (a : Axis) : d.jx.Z a = if a = .radial then d.jx else 0 := by
  apply Jet.ext; intro i z
  rw [← (d.represents_jx.kerrZ a).eq]
  have hz := d.good.x_lt z.property
  cases a with
  | time => exact Z_time_x hz
  | radial => exact Z_radial_x hz
  | ang i => exact Z_ang_x i hz

theorem Z_time_jang : d.jang.Z .time = 0 := by
  apply Jet.ext; intro i z
  rw [← (d.represents_jang.kerrZ .time).eq]
  exact Z_time_ang (d.good.x_lt z.property)

theorem Z_radial_jang : d.jang.Z .radial = 0 := by
  apply Jet.ext; intro i z
  rw [← (d.represents_jang.kerrZ .radial).eq]
  exact Z_radial_ang (d.good.x_lt z.property)

theorem Z_ang_jang [UIdx] (i : Fin 3) (z : d.zone.Loc) :
    d.jang.Z (.ang i) z = Pi.single i 1 ⨯₃ ang z.val := by
  rw [← (d.represents_jang.kerrZ (.ang i)).eq]
  exact Z_ang_ang i (d.good.x_lt z.property)

theorem div_vec [UIdx] (a : Axis) (z : d.zone.Loc) :
    (d.vec a).div z = if a = .radial then 1 - 2 * x z.val / (2 - x z.val) else 0 := by
  rw [Jet.run_div]
  have e (i : Fin 4) : Jet.P i (d.vec a) z = pd i a.vec z.val :=
    (((d.represents_vec a).P i).eq z).symm
  simp_rw [e]
  cases a with
  | time => exact div_time_vec _
  | radial => exact div_radial_vec (d.good.x_lt z.property)
  | ang i => exact div_ang_vec i _

end Drum

namespace Jet

theorem Z_time (f : Jet d.zone E) : f.Z .time = P 0 f := by
  apply Jet.ext; intro i z
  exact congrArg (f.jac z) (Axis.time_vec z.val)

end Jet
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
