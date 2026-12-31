module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-! # Spin action on AP fields -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

public section

namespace Conn
variable (d : ℂ) (s : Conn) (i : Fin 4)

lemma turn_a : (s.turn d).a i = rot d ^ (0 + wt i) * s.a i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma turn_b : (s.turn d).b i = rot d ^ (1 + wt i) * s.b i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma turn_c : (s.turn d).c i = rot d ^ (-1 + wt i) * s.c i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma turn_t : (s.turn d).t i = rot d ^ (1 + wt i) * s.t i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma turn_q : (s.turn d).q i = rot d ^ (0 + wt i) * s.q i := by
  fin_cases i
  · change Complex.ofReal (rot d ^ (0 : ℤ) * Complex.ofReal _).re =
      rot d ^ (0 : ℤ) * Complex.ofReal _
    rw [zpow_zero, one_mul, Complex.ofReal_re]
  · rfl
  · change conj (rot d ^ (-1 : ℤ) * _) = rot d ^ (1 : ℤ) * conj _
    rw [map_mul, zpow_neg, zpow_one, map_inv₀]
    simp only [rot, map_div₀, starRingEnd_self_apply, inv_div]
    rfl
  · exact (mul_zero _).symm

end Conn

namespace State
variable (d : ℂ) (s : State) (i : Fin 4)

lemma turn_conn : (s.turn d).conn = s.conn.turn d := rfl

lemma turn_a : (s.turn d).a i = rot d ^ (0 + wt i) * s.a i :=
  s.conn.turn_a d i

lemma turn_b : (s.turn d).b i = rot d ^ (1 + wt i) * s.b i :=
  s.conn.turn_b d i

lemma turn_c : (s.turn d).c i = rot d ^ (-1 + wt i) * s.c i :=
  s.conn.turn_c d i

lemma turn_t : (s.turn d).t i = rot d ^ (1 + wt i) * s.t i :=
  s.conn.turn_t d i

lemma turn_q : (s.turn d).q i = rot d ^ (0 + wt i) * s.q i :=
  s.conn.turn_q d i

lemma turn_ψ (j : ℕ) :
    (s.turn d).ψ j = rot d ^ ((j : ℤ) - 2) * s.ψ j := by
  unfold ψ
  split
  · rfl
  · rw [mul_zero]

end State
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
