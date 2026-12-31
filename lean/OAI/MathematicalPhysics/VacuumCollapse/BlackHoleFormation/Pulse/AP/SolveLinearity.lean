module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic

/-!
# Semilinearity in curvature

The frame and hence the symbol are unchanged when varying curvature with connection
fixed. The lower part then depends linearly on curvature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public section

/-- The frame data are identical; curvature may differ. -/
@[expose] def SameFrame (s t : State) : Prop := s.conn = t.conn

namespace SameFrame

variable {s t : State} (h : SameFrame s t)
include h

theorem k : s.k = t.k := by unfold State.k State.a State.q; rw [h]
theorem z : s.z = t.z := by unfold State.z State.b State.t; rw [h]
theorem det : s.det = t.det := by unfold State.det; rw [h.z]
theorem good : s.Good = t.Good := by unfold State.Good; rw [h.det]
theorem Z : s.Z = t.Z := by unfold State.Z; rw [h.k, h.z, h.det]
theorem Y : s.Y = t.Y := by unfold State.Y; rw [h.Z, h.k, h.z]
theorem Zw : s.Zw = t.Zw := by unfold State.Zw; rw [h.k, h.Z]
theorem Yw : s.Yw = t.Yw := by unfold State.Yw; rw [h.Zw, h.k, h.z]
theorem speed : s.speed = t.speed := by unfold State.speed; rw [h.Y, h.Z]
theorem rad : s.conRad = t.conRad := by unfold State.conRad; rw [h.Yw, h.Zw]
theorem symbol : s.symbol = t.symbol := by unfold State.symbol; rw [h.Y, h.Z]

end SameFrame

end

private def fdCLMOfAxpy {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (f : E → F) (h : ∀ (r : ℝ) u v, f (r • u + v) = r • f u + f v) : E →L[ℝ] F :=
  have ha u v : f (u + v) = f u + f v := by simpa only [one_smul] using h 1 u v
  fdCLM f ha fun r u => add_right_cancel ((ha _ u).symm.trans (h r u u))

variable (c : Conn) (x l r : ℝ) (u v : Fin 5 → ℂ)

section
local notation "s" => State.ofConn c

private theorem same (v) : SameFrame (s v) (s 0) := by rfl

private theorem axpy_ψ (j) :
    (s (r • u + v)).ψ j = r • (s u).ψ j + (s v).ψ j := by
  unfold State.ψ; split
  · rfl
  · rw [smul_zero, add_zero]

private theorem axpy_nab (j) :
    (s (r • u + v)).nabLow x j = r • (s u).nabLow x j + (s v).nabLow x j := by
  funext i
  simp only [State.nabLow, State.ofConn_a, State.ofConn_c, State.ofConn_t, axpy_ψ,
    fun v => (same c v).k, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

private theorem axpy_lower :
    ((s (r • u + v)).lower x l).psi = r • ((s u).lower x l).psi + ((s v).lower x l).psi := by
  funext j
  simp only [State.lower, State.ofConn_psi, Pi.add_apply, Pi.smul_apply, axpy_nab,
    fun v => (same c v).Y, fun v => (same c v).Z,
    pair_add_left, pair_real_smul_left, Complex.real_smul]
  rw [mul_add, add_add_add_comm (_ * _)]
  congr 1 <;> split <;> ring

private theorem axpy_L (j) :
    (s (r • u + v)).L x l j = r • (s u).L x l j + (s v).L x l j := by
  funext i
  simp only [State.L, Pi.add_apply, Pi.smul_apply, axpy_ψ,
    fun v => (same c v).z, Complex.real_smul]
  ring

private theorem axpy_radial :
    (s (r • u + v)).radial x l = r • (s u).radial x l + (s v).radial x l := by
  simp only [State.radial, ← Conn.mk_smul, ← Conn.mk_add, axpy_L, rc_add, rc_real_smul,
    smul_add, smul_sub, smul_neg]
  congr 1
  all_goals first | rw [smul_comm _ r] | abel

end

/-- Bundled lower part, as a linear map in curvature. -/
public def Conn.lower (c : Conn) (x l : ℝ) : (Fin 5 → ℂ) →L[ℝ] State :=
  fdCLMOfAxpy (fun v => (State.ofConn c v).lower x l) fun r u v => State.ext (by
    simp only [State.lower, State.ofConn_conn, axpy_radial, neg_add, smul_neg, State.add_conn,
      State.smul_conn]) (axpy_lower ..)

public theorem Conn.lower_apply :
    c.lower x l v = (State.ofConn c v).lower x l := by rfl

public theorem State.lower_eq (u : State) :
    u.lower x l = u.conn.lower x l u.psi := by rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
