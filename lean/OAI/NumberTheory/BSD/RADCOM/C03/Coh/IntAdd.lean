module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral

/-!
# Integral maps on biproducts
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

theorem integral_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral (A ⊞ B) A ((W.η.ob A).fst (W.η.ob B)) :=
  W.integral (ha.plus hb) ha (by wt) (W.η.arr_fstT A B)

theorem lift_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A ⊞ B) A ((W.η.ob A).fst (W.η.ob B)) = A.fst B :=
  W.lift_eq (ha.plus hb) ha (by wt) (W.η.arr_fstT A B)

theorem integral_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral (A ⊞ B) B ((W.η.ob A).snd (W.η.ob B)) :=
  W.integral (ha.plus hb) hb (by wt) (W.η.arr_sndT A B)

theorem lift_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A ⊞ B) B ((W.η.ob A).snd (W.η.ob B)) = A.snd B :=
  W.lift_eq (ha.plus hb) hb (by wt) (W.η.arr_sndT A B)

theorem integral_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A (A ⊞ B) ((W.η.ob A).inl (W.η.ob B)) :=
  W.integral ha (ha.plus hb) (by wt) (W.η.arr_inlT A B)

theorem lift_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A (A ⊞ B) ((W.η.ob A).inl (W.η.ob B)) = A.inl B :=
  W.lift_eq ha (ha.plus hb) (by wt) (W.η.arr_inlT A B)

theorem integral_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral B (A ⊞ B) ((W.η.ob A).inr (W.η.ob B)) :=
  W.integral hb (ha.plus hb) (by wt) (W.η.arr_inrT A B)

theorem lift_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift B (A ⊞ B) ((W.η.ob A).inr (W.η.ob B)) = A.inr B :=
  W.lift_eq hb (ha.plus hb) (by wt) (W.η.arr_inrT A B)

variable {W}

namespace Integral

private theorem pair_both (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A (B ⊞ D) (f.pair g) ∧
      W.lift A (B ⊞ D) (f.pair g) = (W.lift A B f).pair (W.lift A D g) := by
  apply W.integral_and_lift h.left (h.right.plus k.right) (by wt)
  rwₒ [W.η.arr_pair, h.eta_lift, k.eta_lift]

theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A (B ⊞ D) (f.pair g) :=
  (pair_both h k).1

theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A (B ⊞ D) (f.pair g) = (W.lift A B f).pair (W.lift A D g) :=
  (pair_both h k).2

private theorem copair_both (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral (A ⊞ C) B (f.copair g) ∧
      W.lift (A ⊞ C) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) := by
  apply W.integral_and_lift (h.left.plus k.left) h.right (by wt)
  rwₒ [W.η.arr_copair, h.eta_lift, k.eta_lift]

theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral (A ⊞ C) B (f.copair g) :=
  (copair_both h k).1

theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift (A ⊞ C) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) :=
  (copair_both h k).2

private theorem plus_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A ⊞ C) (B ⊞ D) (f ⊞ g) ∧
      W.lift (A ⊞ C) (B ⊞ D) (f ⊞ g) = (W.lift A B f) ⊞ (W.lift C D g) := by
  apply W.integral_and_lift (h.left.plus k.left) (h.right.plus k.right) (by wt)
  rwₒ [W.η.arr_plus, h.eta_lift, k.eta_lift]

theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A ⊞ C) (B ⊞ D) (f ⊞ g) :=
  (plus_both h k).1

theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A ⊞ C) (B ⊞ D) (f ⊞ g) = (W.lift A B f) ⊞ (W.lift C D g) :=
  (plus_both h k).2

end Integral

theorem Isom.plus (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom (A ⊞ C) (B ⊞ D) (f ⊞ g) := by
  refine ⟨h.toIntegral.plus k.toIntegral, ?_⟩
  rw [h.lift_plus k.toIntegral]
  exact h.iso_lift.plus k.iso_lift

namespace Below

theorem plus (h : W.Below A B) (k : W.Below C D) : W.Below (A ⊞ C) (B ⊞ D) := by
  refine ⟨?_⟩
  rw [W.η.ob_plusT, ← id_plus_id]
  exact h.toIntegral.plus k.toIntegral

theorem incl_plus (h : W.Below A B) (k : W.Below C D) :
    W.incl (A ⊞ C) (B ⊞ D) = W.incl A B ⊞ W.incl C D := by
  rw [incl, W.η.ob_plusT, ← id_plus_id]
  exact h.lift_plus k.toIntegral

end Below

end OAI.NumberTheory.BSD.RADCOM.Coh
