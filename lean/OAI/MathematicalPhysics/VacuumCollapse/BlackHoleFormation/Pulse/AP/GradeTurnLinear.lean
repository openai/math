module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic

/-! # Linear spin action -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

@[expose] public section
namespace Conn
variable (d : ℂ)

attribute [local simp] turn_a turn_b turn_c turn_t turn_q

lemma turn_add (s t : Conn) : (s + t).turn d = s.turn d + t.turn d := by
  apply ext <;> funext i <;> simp [mul_add]

lemma turn_smul (r : ℝ) (s : Conn) : (r • s).turn d = r • s.turn d := by
  apply ext <;> funext i <;> simp [mul_left_comm]

def turnL : Conn →L[ℝ] Conn :=
  fdCLM _ (turn_add d) (turn_smul d)

@[simp] lemma turnL_apply (s : Conn) : turnL d s = s.turn d := rfl

@[simp] lemma turn_one (s : Conn) : s.turn 1 = s := by
  apply ext <;> funext i <;> simp

lemma turn_mul (c d : ℂ) (s : Conn) : s.turn (c * d) = (s.turn d).turn c := by
  apply ext <;> funext i <;> simp [rot_mul, mul_zpow, mul_assoc]

end Conn
namespace State
variable (d : ℂ)

lemma turn_add (s t : State) : (s + t).turn d = s.turn d + t.turn d := by
  apply ext_ψ
  · simp only [turn_conn, add_conn, Conn.turn_add]
  · intro j _; simp only [turn_ψ, add_ψ, mul_add]

lemma turn_smul (r : ℝ) (s : State) : (r • s).turn d = r • s.turn d := by
  apply ext_ψ
  · simp only [turn_conn, smul_conn, Conn.turn_smul]
  · intro j _; simp only [turn_ψ, smul_ψ, mul_smul_comm]

def turnL : State →L[ℝ] State :=
  fdCLM _ (turn_add d) (turn_smul d)

@[simp] lemma turnL_apply (s : State) : turnL d s = s.turn d := rfl

@[simp] lemma turn_one (s : State) : s.turn 1 = s := by
  apply ext_ψ
  · rw [turn_conn, Conn.turn_one]
  · intro j _; rw [turn_ψ, rot_one, one_zpow, one_mul]

lemma turn_mul (c d : ℂ) (s : State) : s.turn (c * d) = (s.turn d).turn c := by
  apply ext_ψ
  · simp only [turn_conn, Conn.turn_mul]
  · intro j _; simp only [turn_ψ, rot_mul, mul_zpow, mul_assoc]

@[simp] lemma turn_inv_turn {d : ℂ} (hd : d ≠ 0) (s : State) : (s.turn d).turn d⁻¹ = s := by
  rw [← turn_mul, inv_mul_cancel₀ hd, turn_one]

@[simp] lemma turn_turn_inv {d : ℂ} (hd : d ≠ 0) (s : State) : (s.turn d⁻¹).turn d = s := by
  rw [← turn_mul, mul_inv_cancel₀ hd, turn_one]

end State
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
