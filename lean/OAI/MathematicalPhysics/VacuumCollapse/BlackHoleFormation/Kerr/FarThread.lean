module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisCoord
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.ThreadJet

/-!
# Conormal decomposition of the threading vector
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

public section
open SmoothBranching
open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

lemma Thread.X_axes {z : V 4} (hx : x z ≠ 0) :
    X z = Axis.time.vec z + (1/4 - 1/16 * (x z)⁻¹) • Axis.radial.vec z := by
  have hs : -speed (x z) = (1/4 - 1/16 * (x z)⁻¹) * (-x z) := by
    unfold speed
    field_simp
    ring
  rw [X, Axis.vec, Axis.vec, ← tx_smul, ← tx_add, mul_zero, add_zero, zero_add, hs, mul_smul]

lemma Jet.D_thread {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Jet d.zone E) :
    D d.thread f = f.Z .time + ((1/4 : ℝ) • (1 : Jet d.zone ℝ) - (1/16 : ℝ) • d.jxi) • f.Z .radial := by
  apply Jet.ext
  intro i z
  change f.jac z (Thread.X z.val) =
    _ + ((1/4 : ℝ) * 1 - _) • _
  rw [Thread.X_axes (d.good.x_pos z.property).ne', map_add, map_smul, mul_one]
  rfl

lemma Drum.D_thread_jang (d : Drum) : Jet.D d.thread d.jang = 0 := by
  rw [Jet.D_thread, d.Z_time_jang, d.Z_radial_jang, smul_zero, zero_add]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
