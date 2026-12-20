module

public import OAI.NumberTheory.BSD.C04.Wall.Defs

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped GOp

/-- Interface for the intersection formula. -/
class WallMeetGap : Prop where
  meet {ι R : Type} [Finite ι] [Field R] [LinearOrder R]
      [StarRing R] [TrivialStar R] [StarOrderedRing R]
      [Algebra R ℝ] {C : Stage} [C.Strict] {c : ℝ}
      (W : WallSys ι R C c) (p q : WallPos ι R) (A : Herm ι R) :
    (W.D (p ⊔ q)).range A = (W.D p).range A ⊓ (W.D q).range A

namespace WallPos
variable {ι R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

theorem sup_single_single {a b : Wall ι} (hne : a ≠ b) (s t : Thick R) :
    single a s ⊔ single b t = single a s + single b t := by
  classical
  refine Subtype.ext (Finsupp.ext ?_)
  intro w
  change ((single a s).val ⊔ (single b t).val) w = ((single a s).val + (single b t).val) w
  simp only [Finsupp.sup_apply, Finsupp.add_apply, single_val, Finsupp.single_apply]
  by_cases h : a = w
  · rw [← h, ite_eq_left rfl, ite_eq_right hne.symm, add_zero, sup_eq_left.mpr s.prop]
  rw [ite_eq_right h, zero_add]
  split
  · exact sup_eq_right.mpr t.prop
  · exact sup_idem _

end WallPos

namespace WallSys
variable [WallMeetGap]
variable {ι R : Type} [Finite ι] [Field R] [LinearOrder R]
    [StarRing R] [TrivialStar R] [StarOrderedRing R]
    [Algebra R ℝ] {C : Stage} [C.Strict] {c : ℝ}
    (W : WallSys ι R C c)

theorem range_sup (p q : WallPos ι R) (A : Herm ι R) :
    (W.D (p ⊔ q)).range A = (W.D p).range A ⊓ (W.D q).range A :=
  WallMeetGap.meet W p q A

theorem range_inf_range {a b : Wall ι} (hne : a ≠ b) (s t : Thick R) (A : Herm ι R) :
    (W.D.single a s).range A ⊓ (W.D.single b t).range A =
      (W.D.single a s * W.D.single b t).range A := by
  rw [WallAct.single, WallAct.single, ← W.range_sup, WallPos.sup_single_single hne, W.D.add]

end WallSys

end OAI.NumberTheory.BSD
