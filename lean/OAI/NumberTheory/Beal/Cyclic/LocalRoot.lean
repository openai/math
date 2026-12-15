module

public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Jets.Peel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

theorem Jet.proxy_nat {p : ℕ} [Fact p.Prime] (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  ⟨(JBound.natCast n).val, by rw [sub_zero]; exact (JBound.natCast n).der j⟩

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

theorem wild_nonneg : 0 ≤ s.wild p := by unfold wild; split <;> norm_num

theorem wild_le : s.wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vd_nonneg : 0 ≤ s.vd p := by
  have := s.wild_nonneg p
  cases s <;> simp [vd] <;> linarith

theorem vd_le : s.vd p ≤ 1 := by
  have := s.wild_le p
  cases s <;> simp [vd] <;> linarith

theorem vf_nonneg (b : Bool) : 0 ≤ s.vf p b := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem vf_le (b : Bool) : s.vf p b ≤ s.vd p := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem depth_pos (b : Bool) {m : ℝ} (h : s.vd p < m - s.wild p) :
    0 < s.depth p b m := by unfold depth; linarith [s.vf_le p b]

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

theorem exact_eps (b : Bool) : JExact (ε b : PadicAlgCl p) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

/-- Velocity of row coordinate 2. -/
def vel {K : Type*} [Field K] (w : K) : K := w + s.e

/-- Determinant of the rows at 0 and infinity. -/
def det {K : Type*} [Field K] (w : K) : K := w + s.vel w

theorem row_zero {K : Type*} [Field K] (w z : K) : s.row w z 0 = 1 - z := rfl

theorem row_one {K : Type*} [Field K] (w z : K) :
    s.row w z 1 = w + s.vel w * z := by simp [row, vel]; ring

variable {s p} {w : PadicAlgCl p}

theorem Root.padicUnit (hw : s.Root w) : VExact p w 0 := by
  have h : VExact p (w ^ s.n) 0 := by
    cases s <;> simp [n] <;> simp [Root, e] at hw
    · rw [show w^2 = -1 by linear_combination hw]
      exact VExact.one.neg
    · rw [show w^3 = 1 by linear_combination (w-1)*hw]
      exact VExact.one
  simpa using h.of_pow s.n_pos.ne'

theorem Root.val_det (hw : s.Root w) : VExact p (s.det w) (s.vd p) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := VExact.two.mul hw.padicUnit
    rw [add_zero] at h
    exact h
  | hex =>
    have h : VExact p ((hex.det w)^2) (hex.wild p) := by
      have hs : (hex.det w)^2 = -(hex.n : PadicAlgCl p) := by
        simp [Root, det, vel, e, n] at *
        linear_combination 4*hw
      rw [hs]
      exact (hex.val_n p).neg
    simpa [vd] using h.of_pow (by decide)

theorem Root.jet (hw : s.Root w) : JExact w 0 (-s.vd p) := by
  refine ⟨hw.padicUnit, fun j ↦ ?_⟩
  apply hw.val_det.coe.cancel_left
  rw [add_neg_cancel]
  have h₁ := j.proxy hw.padicUnit.bound
  have h₂ := h₁.pow 2
  have h₃ := (j.proxy_nat s.e).mul h₁
  rw [mul_zero] at h₂
  rw [add_zero] at h₃
  have h := (h₂.add h₃).add Jet.Proxy.one
  unfold Root at hw
  rw [hw] at h
  apply ((h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)).congr
  simp [PadicComplex.coe_eq, det, vel]
  ring

theorem Root.jet_vel (hw : s.Root w) : JBound (s.vel w) 0 (-s.vd p) :=
  hw.jet.bound.add ((JBound.natCast s.e).mono le_rfl (neg_nonpos.mpr (s.vd_nonneg p)))

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

theorem Root.jet_det (hw : s.Root w) : JExact (s.det w) (s.vd p) (s.vd p - 1) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := (JExact.two_of VExact.two).mul_loss hw.loss
    rw [add_zero] at h
    exact h
  | hex =>
    apply ((hw.jet.bound.add hw.jet_vel).exact hw.val_det).mono
    simp only [vd]
    linarith [hex.wild_le p]

end Cyclic.Shape
end OAI.NumberTheory.Beal
