module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Rep
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Comm

/-!
# Commutator relations for rotation derivatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Jet
open Far

variable (a : Axis) (f : Jet d.zone E)

theorem Z_comm_time :
    (f.Z .time).Z a = (f.Z a).Z .time := by
  have h : (d.vec .time).Z a = (d.vec a).Z .time := by
    apply ext; intro i z
    rw [← ((d.represents_vec .time).kerrZ a).eq, ← ((d.represents_vec a).kerrZ .time).eq]
    exact vec_bracket_time (d.good.x_lt z.property) a
  unfold Jet.Z at *
  rw [← sub_eq_zero, D_comm, h, sub_self, D_zero_left]

theorem Z_comm_radial :
    (f.Z .radial).Z a = (f.Z a).Z .radial := by
  have h : (d.vec .radial).Z a = (d.vec a).Z .radial := by
    apply ext; intro i z
    rw [← ((d.represents_vec .radial).kerrZ a).eq,
      ← ((d.represents_vec a).kerrZ .radial).eq]
    exact vec_bracket_radial (d.good.x_lt z.property) a
  unfold Jet.Z at *
  rw [← sub_eq_zero, D_comm, h, sub_self, D_zero_left]

theorem Z_comm_ang (i j : Fin 3) :
    (f.Z (.ang j)).Z (.ang i) - (f.Z (.ang i)).Z (.ang j) =
      -(∑ k, eps i j k • f.Z (.ang k)) := by
  have h : (d.vec (.ang j)).Z (.ang i) - (d.vec (.ang i)).Z (.ang j) =
      -(∑ k, eps i j k • d.vec (.ang k)) := by
    apply ext; intro n z
    rw [run_sub, run_neg, run_sum,
      ← ((d.represents_vec (.ang j)).kerrZ (.ang i)).eq,
      ← ((d.represents_vec (.ang i)).kerrZ (.ang j)).eq]
    exact vec_bracket_ang i j _
  unfold Jet.Z at *
  rw [D_comm, h, D_neg_left, D_sum_left]
  simp only [D_real_smul_left]

end Jet
namespace Far.Rep

variable (σ : Rep E) (a : Axis) (f : Jet d.zone E)

theorem Y_comm_time : σ.Y a (σ.Y .time f) = σ.Y .time (σ.Y a f) := by
  rw [Y_time, Y_time, Y, Y, Jet.Z_comm_time]
  unfold Jet.Z
  rw [Jet.D_sub, Jet.D_const_ap]

theorem Y_comm_radial : σ.Y a (σ.Y .radial f) = σ.Y .radial (σ.Y a f) := by
  rw [Y_radial, Y_radial, Y, Y, Jet.Z_comm_radial]
  unfold Jet.Z
  rw [Jet.D_sub, Jet.D_const_ap]

theorem Y_comm_ang (h : σ.Valid) (i j : Fin 3) :
    σ.Y (.ang i) (σ.Y (.ang j) f) - σ.Y (.ang j) (σ.Y (.ang i) f) =
      -(∑ k, eps i j k • σ.Y (.ang k) f) := by
  simp_rw [Y, smul_sub, Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg (∑ k, _) (∑ k, _),
    ← Jet.Z_comm_ang, Jet.Z, Jet.D_sub, Jet.D_const_ap]
  apply Jet.ext; intro n z
  simp only [Jet.run_sub, Jet.run_add, Jet.run_ap, Jet.run_const, op_ang, map_sub,
    Jet.run_sum, Jet.run_real_smul, ← h i j]
  abel

end Far.Rep
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
