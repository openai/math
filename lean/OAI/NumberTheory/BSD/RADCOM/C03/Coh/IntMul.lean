module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Integral maps, tensor and tags
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Integral

private theorem mul_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) ∧
      W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) := by
  apply W.integral_and_lift (h.left.mul k.left) (h.right.mul k.right) (by wt)
  rwₒ [W.η.arr_mul, h.eta_lift, k.eta_lift]

theorem mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) :=
  (mul_both h k).1

theorem lift_mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) :=
  (mul_both h k).2

end Integral

theorem Isom.mul (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom (A*C) (B*D) (f*g) := by
  refine ⟨h.toIntegral.mul k.toIntegral, ?_⟩
  rw [h.lift_mul k.toIntegral]
  exact h.iso_lift.mul k.iso_lift

theorem Below.mul (h : W.Below A B) (k : W.Below C D) : W.Below (A*C) (B*D) := by
  refine ⟨?_⟩
  rwₒ [W.η.ob_mul, id_mul]
  exact h.toIntegral.mul k.toIntegral

theorem Below.incl_mul (h : W.Below A B) (k : W.Below C D) :
    W.incl (A*C) (B*D) = W.incl A B * W.incl C D := by
  rwₒ [incl, W.η.ob_mul, id_mul]
  exact h.lift_mul k.toIntegral

variable (W)

theorem isom_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Isom (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) :=
  W.isom (ha.mul hb) (by wt) (iso_swap A B) (by rwₒ [W.η.arr_swap])

theorem lift_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) = A.swap B :=
  W.lift_eq (ha.mul hb) (hb.mul ha) (by wt) (by rwₒ [W.η.arr_swap])

@[simp] theorem bundle_tag (r) :
    W.Bundle (A.tag r) ↔ W.Bundle A :=
  (W.bundle_iso (by wt) (iso_enter A r)).symm

theorem isom_enter (ha : W.Bundle A) (r) :
    W.Isom A (A.tag r) ((W.η.ob A).enter r) :=
  W.isom ha (by wt) (iso_enter A r) (by rwₒ [W.η.arr_enter])

theorem lift_enter (ha : W.Bundle A) (r) :
    W.lift A (A.tag r) ((W.η.ob A).enter r) = A.enter r :=
  W.lift_eq ha ((W.bundle_tag r).mpr ha) (by wt) (by rwₒ [W.η.arr_enter])

variable {W}

@[wt] theorem Bundle.tag (h : W.Bundle A) (r) : W.Bundle (A.tag r) :=
  (W.bundle_tag r).mpr h

theorem Below.tag (h : W.Below A B) (r) : W.Below (A.tag r) (B.tag r) := by
  refine ((W.isom_enter h.left r).below_congr ?_).mp h
  rw [h.eta]
  exact W.isom_enter h.right r

theorem Below.tag_incl (h : W.Below A B) (r) :
    W.incl (A.tag r) (B.tag r) ⊚ A.enter r = B.enter r ⊚ W.incl A B := by
  apply (h.right.tag r).ext (A := A) (by wt) (by wt)
  rwₒ [W.η.arr_compT, W.η.arr_compT, (h.tag r).eta_incl, h.eta_incl,
    id_comp, W.η.arr_enter, W.η.arr_enter, h.eta, comp_id]

/-- Generic apartness lifts to bundles (swap is identity). -/
theorem Bundle.apart (ha : W.Bundle A) (hb : W.Bundle B)
    (h : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B := by
  have i := W.isom_swap ha hb
  rwₒ [h.swap, ← W.η.ob_mul] at i
  rwₒ [Ob.Apart, ← W.lift_swap ha hb, h.swap, ← W.η.ob_mul, ← i.eq]
  exact W.lift_id (ha.mul hb)

end OAI.NumberTheory.BSD.RADCOM.Coh
