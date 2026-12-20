module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Tensoring rational maps
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Rational
variable (h : W.Rational A B f)
include h

section
variable (k : W.Rational C D g)
include k

@[wt] theorem mul : W.Rational (A * C) (B * D) (f * g) :=
  (h.below.mul k.below).rational (h.integral.mul k.integral)

theorem below_domain_mul :
    W.Below (W.domain A B f * W.domain C D g) (W.domain (A * C) (B * D) (f * g)) :=
  (h.below.mul k.below).below_domain (h.integral.mul k.integral)

theorem pole_mul :
    W.pole (A * C) (B * D) (f * g) ≤ W.r A * W.pole C D g + W.pole A B f * W.r C := by
  refine ((h.below.mul k.below).pole_le (h.integral.mul k.integral)).trans_eq ?_
  rw [W.d_mul h.left, W.d_mul h.below.left, h.below.r, k.below.r, h.pole_eq, k.pole_eq]
  ring

end

private theorem sat_graph' :
    W.Saturated (A ⊞ B)
      ((W.incl (W.domain A B f) A).pair (W.lift (W.domain A B f) B f)).im :=
  h.sat_graph ▸ h.graph.saturated

variable (c : W.Bundle C)
include c

theorem domain_mul_id :
    W.domain (A * C) (B * C) (f * (W.η.ob C).id) = W.domain A B f * C := by
  have i := W.integral_id c
  apply (h.below.mul c.below).domain_eq (h.integral.mul i)
  rwₒ [h.below.incl_mul c.below, W.incl_self c, h.integral.lift_mul i, W.lift_id c,
    ← Ob.plusMul_pair (show _ = A by wt) (show _ = B by wt) (show _ = C by wt),
    Arr.im_comp, Arr.im_mul, Ob.im_id]
  exact (h.sat_graph'.mul_full c).map_of_iso (by wt) (by wt)

theorem domain_id_mul :
    W.domain (C * A) (C * B) ((W.η.ob C).id * f) = C * W.domain A B f := by
  have i := W.integral_id c
  apply (c.below.mul h.below).domain_eq (i.mul h.integral)
  rwₒ [c.below.incl_mul h.below, W.incl_self c, i.lift_mul h.integral, W.lift_id c,
    ← Ob.mulPlus_pair (show _ = A by wt) (show _ = B by wt) (show _ = C by wt),
    Arr.im_comp, Arr.im_mul, Ob.im_id]
  exact (h.sat_graph'.full_mul c).map_of_iso (by wt) (by wt)

theorem pole_mul_id :
    W.pole (A * C) (B * C) (f * (W.η.ob C).id) = W.pole A B f * W.r C := by
  rw [(h.mul (W.integral_id c).rational).pole_eq, h.domain_mul_id c, h.pole_eq,
    W.d_mul h.left, W.d_mul h.below.left, h.below.r]
  ring

theorem pole_id_mul :
    W.pole (C * A) (C * B) ((W.η.ob C).id * f) = W.r C * W.pole A B f := by
  rw [((W.integral_id c).rational.mul h).pole_eq, h.domain_id_mul c, h.pole_eq,
    W.d_mul c, W.d_mul c, h.below.r]
  ring

theorem integral_mul_id (ne : W.r C ≠ 0) :
    W.Integral (A * C) (B * C) (f * (W.η.ob C).id) ↔ W.Integral A B f := by
  rw [← (h.mul (W.integral_id c).rational).pole_zero_iff, h.pole_mul_id c,
    mul_eq_zero, or_iff_left ne, h.pole_zero_iff]

theorem integral_id_mul (ne : W.r C ≠ 0) :
    W.Integral (C * A) (C * B) ((W.η.ob C).id * f) ↔ W.Integral A B f := by
  rw [← ((W.integral_id c).rational.mul h).pole_zero_iff, h.pole_id_mul c,
    mul_eq_zero, or_iff_right ne, h.pole_zero_iff]

end Rational
end OAI.NumberTheory.BSD.RADCOM.Coh
