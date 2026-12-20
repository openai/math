module
public import OAI.NumberTheory.BSD.C06.Poly.Tests

import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.C12.QBasis

/-!
# Rotating probes: covariance of cycles and readings

Auxiliary lemmas at polynomial level.
-/

public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.EP

@[simp] theorem phase_E (r : UQuat) : phase r .E = r := rfl
@[simp] theorem phase_M (r : UQuat) : phase r .M = 1 := rfl
theorem phase_one (c : Color) : phase 1 c = 1 := by cases c <;> simp
theorem phase_mul (r s : UQuat) (c : Color) :
    phase (r*s) c = phase r c * phase s c := by cases c <;> simp
theorem phase_inv (r : UQuat) (c : Color) :
    phase r⁻¹ c = (phase r c)⁻¹ := by cases c <;> simp

namespace Test

theorem rotate_q (r : UQuat) (t : Test) :
    (t.rotate r).q = phase r t.b.color * t.q * (phase r t.a.color)⁻¹ := rfl

@[simp] theorem rotate_diag (r : UQuat) (t : Test) : (t.rotate r).diag = t.diag := rfl

@[simp] theorem rotate_one (t : Test) : t.rotate 1 = t := by
  refine Test.ext rfl rfl ?_
  simp [rotate_q, phase_one]

theorem rotate_mul (r s : UQuat) (t : Test) :
    t.rotate (r*s) = (t.rotate s).rotate r := by
  refine Test.ext rfl rfl ?_
  simp [rotate_q, phase_mul, mul_assoc]

theorem rotate_injective (r : UQuat) : Function.Injective (Test.rotate r) := by
  apply Function.LeftInverse.injective (g := Test.rotate r⁻¹)
  intro t
  simp [← rotate_mul]

end Test

private theorem trace_conj (g x : UQuat) :
    ((g * x * g⁻¹ : UQuat) : ℍ).re = (x : ℍ).re := by
  rw [mul_assoc, UQuat.coe_mul, qre_mul_comm, ← UQuat.coe_mul,
    mul_assoc, inv_mul_cancel, mul_one]

variable {t u v : Test} {P : Poly} {r : UQuat}

theorem Single.of_rotate (h : Single (t.rotate r) P) : Single t P where
  diag := h.diag
  tr eq := by
    simpa only [Test.rotate_a, Test.rotate_b, Test.rotate_q, eq, trace_conj]
      using h.tr eq
  cm ha hb := by
    simpa only [Test.rotate_a, Test.rotate_b, Test.rotate_q, ha, hb, phase_M,
      inv_one, one_mul, mul_one] using h.cm ha hb

theorem Cycle₂.of_rotate (h : Cycle₂ (t.rotate r) (u.rotate r) P) :
    Cycle₂ t u P where
  tr e d := by
    have hq : (u.rotate r).q * (t.rotate r).q =
        phase r t.a.color * (u.q * t.q) * (phase r t.a.color)⁻¹ := by
      simp [Test.rotate_q, e, d, mul_assoc]
    simpa only [Test.rotate_a, Test.rotate_b, ← UQuat.coe_mul, hq, trace_conj]
      using h.tr e d
  aligned e d := by
    have hq : (u.rotate r).q⁻¹ * (t.rotate r).q =
        phase r t.a.color * (u.q⁻¹ * t.q) * (phase r t.a.color)⁻¹ := by
      simp [Test.rotate_q, e, d, mul_assoc]
    simpa only [Test.rotate_a, Test.rotate_b, Test.rotate_op, ← UQuat.inv_eq_star,
      ← UQuat.coe_inv, ← UQuat.coe_mul, hq, trace_conj] using h.aligned e d

theorem Cycle₃.of_rotate (h : Cycle₃ (t.rotate r) (u.rotate r) (v.rotate r) P) :
    Cycle₃ t u v P := by
  intro a b c
  have hq : (v.rotate r).q * (u.rotate r).q * (t.rotate r).q =
      phase r t.a.color * (v.q * u.q * t.q) * (phase r t.a.color)⁻¹ := by
    simp [Test.rotate_q, a, b, c, mul_assoc]
  simpa only [Test.rotate_a, Test.rotate_b, ← UQuat.coe_mul, hq, trace_conj]
    using h a b c

section

variable {b s : Scope} {f f' : Test → Poly} {W : Width} {g g' : QPair}
  (h : ReadsOn b s f W g) (h' : ReadsOn b s f' W g')
  (e : ∀ t : Test, Disjoint b t.scope → f' t = f (t.rotate r⁻¹))

include h h' e

/-- Rotation of entries on real rows of specified colors. -/
theorem ReadsOn.rotate
    {c d} {x y : MarkRow} (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    g' x.toQ y.toQ = phase r c * g x.toQ y.toQ * star (phase r d : ℍ) := by
  apply qb_re_ext
  intro i
  obtain ⟨t, ht, rfl, rfl, hq⟩ := fresh c d (UQuat.mk _ (qb.norm_eq_one i)) b
  have lhs := h'.spec t ht hx hy
  have rhs := h.spec (t.rotate r⁻¹) ht hx hy
  rw [e t ht, hq, UQuat.coe_mk] at lhs
  rw [Test.rotate_op, ← lhs, Test.rotate_q, hq, phase_inv, phase_inv, inv_inv] at rhs
  have hq := (mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) rhs).symm
  rw [hq, UQuat.coe_mul, UQuat.coe_mul, UQuat.coe_mk, UQuat.coe_inv, UQuat.inv_eq_star,
    mul_assoc, mul_assoc, qre_mul_comm (star _)]
  simp only [mul_assoc]

theorem ReadsOn.rotate_entry (i j : Axis) :
    g'.entry i j = phase r i.color * g.entry i j * star (phase r j.color : ℍ) := by
  by_cases hi : i ∈ (s.filter fun i => i.div = true)
  swap
  · rw [h.supp hi, h'.supp hi, mul_zero, zero_mul]
  by_cases hj : j ∈ (s.filter fun i => i.div = true)
  swap
  · have herm (p : QPair) : p.entry i j = star (p.entry j i) := (p.herm ..).symm
    rw [herm g', herm g, h.supp hj, h'.supp hj, star_zero, mul_zero, zero_mul]
  rw [Finset.mem_filter] at hi hj
  simpa only [Axis.toQ_row, QPair.entry] using h.rotate h' e
    (RealRowIn.axis hi.1 rfl hi.2) (RealRowIn.axis hj.1 rfl hj.2)

end

end OAI.NumberTheory.BSD.EP
