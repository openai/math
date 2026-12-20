module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul

/-!
# Integral retracts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Arr Ob

/-- Generic retract with both arrows integral on specified bundles. -/
structure IRetract (W : Coh) (A B : W.C.Ob) (i p : W.G.Arr) : Prop where
  inc : W.Integral A B i
  proj : W.Integral B A p
  comp : p ⊚ i = (W.η.ob A).id

/-- Restricted bundle for integral generic projector with splitting (`exists_iRetract`). -/
def retract (W : Coh) (B : W.C.Ob) (i p : W.G.Arr) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨0⟩
  Classical.epsilon fun A => W.IRetract A B i p

namespace IRetract

variable {W : Coh} {A B C D : W.C.Ob} {i p j q : W.G.Arr}
  (R : W.IRetract A B i p)

theorem refl (h : W.Bundle A) : W.IRetract A A (W.η.ob A).id (W.η.ob A).id :=
  ⟨W.integral_id h, W.integral_id h, by rwₒ [comp_id]⟩

include R

theorem left : W.Bundle A := R.inc.left

theorem right : W.Bundle B := R.inc.right

theorem projector : W.Integral B B (i ⊚ p) := R.inc.comp R.proj

theorem gen : Retract (W.η.ob A) (W.η.ob B) i p := ⟨R.inc.on, R.proj.on, R.comp⟩

theorem lift : Retract A B (W.lift A B i) (W.lift B A p) :=
  ⟨by wt, by wt, by rw [← R.proj.lift_comp R.inc, R.comp, W.lift_id R.left]⟩

theorem trans (S : W.IRetract B C j q) : W.IRetract A C (j ⊚ i) (p ⊚ q) :=
  ⟨S.inc.comp R.inc, R.proj.comp S.proj, (R.gen.trans S.gen).comp⟩

theorem mul [W.Strict] (S : W.IRetract C D j q) :
    W.IRetract (A * C) (B * D) (i * j) (p * q) := by
  refine ⟨R.inc.mul S.inc, R.proj.mul S.proj, ?_⟩
  rwₒ [(R.gen.mul S.gen).comp, W.η.ob_mul]

theorem sq_iff (S : W.IRetract C D j q)
    {f g} (hf : f :ₒ A ⟶ C) (hg : g :ₒ B ⟶ D) :
    R.lift.Sq S.lift f g ↔ R.gen.Sq S.gen (W.η.arr f) (W.η.arr g) := by
  constructor
  · intro h
    refine ⟨by wt, by wt, ?_, ?_⟩
    · rwₒ [← R.inc.eta_lift, ← S.inc.eta_lift, ← W.η.arr_compT, ← W.η.arr_compT, h.left]
    · rwₒ [← R.proj.eta_lift, ← S.proj.eta_lift, ← W.η.arr_compT, ← W.η.arr_compT, h.right]
  · intro h
    refine ⟨hf, hg, S.right.ext (A := A) (by wt) (by wt) ?_,
      S.left.ext (A := B) (by wt) (by wt) ?_⟩
    · rwₒ [W.η.arr_compT, W.η.arr_compT, S.inc.eta_lift, R.inc.eta_lift, h.left]
    · rwₒ [W.η.arr_compT, W.η.arr_compT, S.proj.eta_lift, R.proj.eta_lift, h.right]

/-- The sliced arrow. -/
theorem sq_slice (S : W.IRetract C D j q)
    {f} (hf : f :ₒ B ⟶ D)
    (e : W.η.arr f ⊚ i ⊚ p = (j ⊚ q) ⊚ W.η.arr f) :
    R.gen.Sq S.gen (W.η.arr (W.lift D C q ⊚ f ⊚ W.lift A B i)) (W.η.arr f) := by
  rwₒ [W.η.arr_compT, W.η.arr_compT, S.proj.eta_lift, R.inc.eta_lift]
  exact R.gen.sq_slice S.gen (by wt) e

theorem sub (S : W.IRetract C D j q) {f g : W.G.Arr}
    (hg : W.Integral B D g)
    (h : R.gen.Sq S.gen f g) : W.Integral A C f :=
  h.eq_slice.symm ▸ S.proj.comp (hg.comp R.inc)

theorem below (S : W.IRetract C B i p) : W.Below A C :=
  ⟨R.comp ▸ S.proj.comp R.inc⟩

theorem unique [W.Strict] (S : W.IRetract C B i p) : A = C :=
  (R.below S).antisymm (S.below R)

end IRetract
end OAI.NumberTheory.BSD.RADCOM.Coh
