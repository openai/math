module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCurvature
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemSmooth

/-! # Radial equations -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section
open AP.Extensions

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace State
variable (s : State) (w l : ℝ)

@[simp] theorem L_3 (j) : s.L w l j 3 = 0 := by
  simp [L, rc_3]

theorem chi_3 (j i) : s.chi w l j 3 i = -s.L w l (j + 1) i := by
  simp only [chi, wed, y_3, z_3, rc_3, map_zero, x_3, mul_zero, zero_mul, mul_one,
    sub_zero, zero_sub, mul_neg, zero_add, ← neg_add]
  rfl

theorem radial_a : (s.radial w l).a = w • s.L w l 2 := by simp [radial]
theorem radial_b : (s.radial w l).b = w ^ 2 • s.L w l 3 := by simp [radial]
theorem radial_c : (s.radial w l).c = -s.L w l 1 := by simp [radial]
theorem radial_t : (s.radial w l).t = w • s.L w l 3 := by simp [radial]
theorem radial_q : (s.radial w l).q = -s.L w l 2 - rc (s.L w l 2) := by
  refine Conn.mk_q (by simp [rc_3]) ?_
  simp only [rc_add, rc_neg, rc_rc, sub_eq_add_neg, add_comm]

end State

variable {e : ℝ} {l : Pt → ℝ} {s : Pt → State} {p : Pt}

theorem curl_3 {f : Pt → Row} (hf : DifferentiableAt ℝ f p) (hz : ∀ q, f q 3 = 0) (i) :
    curl e f p 3 i = fderiv ℝ f p dw i := by
  simp only [curl, D_3, fderiv_slot hf, hz, D_const, Pi.zero_apply, sub_zero]

section
variable (hs : DifferentiableAt ℝ s p)
include hs

theorem F_radial_a (i) :
    F e l s p 3 i 0 = ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p)).a i := by
  rw [F_0, Fa, curl_3 hs.state_a (fun _ => rfl), fderiv_state_a hs, Conn.sub_a,
    State.conn_a, State.radial_a]
  simp [State.fa, State.chi_3, wed, basis_apply, sub_eq_add_neg]

theorem F_radial_b (i) :
    F e l s p 3 i 1 = ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p)).b i := by
  rw [F_1, Fb, curl_3 hs.state_b (fun _ => rfl), fderiv_state_b hs, Conn.sub_b,
    State.conn_b, State.radial_b]
  simp [State.fb, State.chi_3, wed, sub_eq_add_neg]

theorem F_radial_c (i) :
    F e l s p 3 i 2 = ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p)).c i := by
  rw [F_2, Fc, curl_3 hs.state_c (fun _ => rfl), fderiv_state_c hs, Conn.sub_c,
    State.conn_c, State.radial_c]
  simp [State.fc, State.chi_3, wed]

theorem F_radial_t (i) :
    F e l s p 3 i 3 = ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p)).t i := by
  rw [F_3, Ft, curl_3 hs.state_t (fun _ => rfl), fderiv_state_t hs, Conn.sub_t,
    State.conn_t, State.radial_t]
  simp [State.ft, State.chi_3, wed, rc_3, sub_eq_add_neg]

theorem F_radial_q (i) :
    F e l s p 3 i 4 = ((fderiv ℝ s p dw).conn - (s p).radial p.w (l p)).q i := by
  rw [F_4, Fq, curl_3 hs.state_q (fun _ => rfl), fderiv_state_q hs, Conn.sub_q,
    State.conn_q, State.radial_q]
  simp [State.fq, State.chi_3, wed, rc_apply, sub_eq_add_neg]
  exact add_comm ..
end

theorem F_radial_y (hl : DifferentiableAt ℝ l p) (i) :
    F e l s p 3 i 5 = y (fderiv ℝ l p dw) i := by
  rw [F_5, Fy, curl_3 hl.ap_y (fun _ => rfl), fderiv_ap_y hl]
  simp [State.fy, wed, rc_3]

theorem sub_radial (hs : DifferentiableAt ℝ s p) :
    (fderiv ℝ s p dw).conn - (s p).radial p.w (l p) = Conn.mk
      (fun i => F e l s p 3 i 0)
      (fun i => F e l s p 3 i 1)
      (fun i => F e l s p 3 i 2)
      (fun i => F e l s p 3 i 3)
      (fun i => F e l s p 3 i 4) := by
  simp only [F_radial_a hs, F_radial_b hs, F_radial_c hs,
    F_radial_t hs, F_radial_q hs, Conn.mk_self]

theorem radial_of_F (hs : DifferentiableAt ℝ s p) (h : ∀ i, F e l s p 3 i = 0) :
    (fderiv ℝ s p dw).conn = (s p).radial p.w (l p) := by
  rw [← sub_eq_zero, sub_radial (e := e) hs]
  simp only [h, Pi.zero_apply]
  exact (0 : Conn).mk_self

theorem F_radial_iff (hs : DifferentiableAt ℝ s p) (hl : DifferentiableAt ℝ l p) :
    (∀ i, F e l s p 3 i = 0) ↔
      (fderiv ℝ s p dw).conn = (s p).radial p.w (l p) ∧ fderiv ℝ l p dw = 0 := by
  constructor
  · intro h
    constructor
    · exact radial_of_F hs h
    · apply Complex.ofReal_eq_zero.mp
      rw [← y_0, ← F_radial_y (e := e) (s := s) hl, h]; rfl
  · rintro ⟨hs', hl'⟩ i
    rw [← sub_eq_zero] at hs'
    funext k
    cases k using FslotCases
    · rw [F_radial_a hs, hs', Conn.zero_a]; rfl
    · rw [F_radial_b hs, hs', Conn.zero_b]; rfl
    · rw [F_radial_c hs, hs', Conn.zero_c]; rfl
    · rw [F_radial_t hs, hs', Conn.zero_t]; rfl
    · rw [F_radial_q hs, hs', Conn.zero_q]; rfl
    · rw [F_radial_y hl, hl', show y 0 = 0 from yL.map_zero]; rfl

theorem FullAt.radial (h : FullAt e l s p) (hs : DifferentiableAt ℝ s p) :
    (fderiv ℝ s p dw).conn = (s p).radial p.w (l p) :=
  radial_of_F hs (h.curv 3)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
