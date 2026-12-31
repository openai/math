module

public import OAI.NumberTheory.Langlands.WallDimmer
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict

/-!
# Pullback along a saturated mono on local metric systems
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete] (v : R.Place)
  {A B : Row R.B} {i : Mor A.bdl.obj B.bdl.obj} (hi : i.SatMono)

def pull (hi : i.SatMono) (y : v.system B) : v.system A :=
  ((v.dimmer hi).restrict ⟨y⟩).val

lemma continuous_pull : Continuous (v.pull hi) :=
  Weight.uniformContinuous_val.continuous.comp
    ((v.dimmer hi).continuous_restrict.comp Weight.uniformContinuous_mk.continuous)

lemma pull_zero : v.pull hi 0 = 0 :=
  congrArg Weight.val (v.dimmer hi).restrict_base

lemma pull_shift (y : v.system B) (a : ℝ) :
    v.pull hi (BT.shift y a) = BT.shift (v.pull hi y) a :=
  congrArg Weight.val ((v.dimmer hi).restrict_shift ⟨y⟩ a)

lemma pull_inf (y z : v.system B) :
    v.pull hi (y ⊓ z) = v.pull hi y ⊓ v.pull hi z :=
  congrArg Weight.val ((v.dimmer hi).restrict_inf ⟨y⟩ ⟨z⟩)

lemma monotone_pull : Monotone (v.pull hi) :=
  fun _ _ h => Weight.val_le.mpr ((v.dimmer hi).monotone_restrict h)

private lemma code_pull (f : BT.Frame) (x : v.Wall B f.w) :
    v.wallCode f A ((v.dimmer hi).pull f.w x) =
      ((v.reduce _ _).map i).pull (v.wallCode f B x) := by
  apply eq_of_forall_le_iff
  intro y
  obtain ⟨z,rfl⟩ := (v.wallCode f A).surjective y
  rw [OrderIso.le_iff_le, ← Mor.push_le_iff, ← code_reach, OrderIso.le_iff_le]
  exact ((v.dimmer hi).adjoint f.w z x).symm

lemma pull_grow (a b : ℝ) (Y : Sb (v.reduce a b B.bdl.obj)) :
    v.pull hi (v.grow a b B.bdl Y).pt =
      (v.grow a b A.bdl (((v.reduce a b).map i).pull Y)).pt := by
  rcases lt_or_ge a b with h|h
  · obtain ⟨f,rfl,rfl⟩ : ∃ f : BT.Frame, a = f.lo ∧ b = f.hi :=
      ⟨⟨a,⟨b-a,sub_pos.mpr h⟩⟩, rfl, (add_sub_cancel ..).symm⟩
    obtain ⟨x,rfl⟩ := (v.wallCode f B).surjective Y
    rw [← code_pull v hi, pt_grow_code, pt_grow_code]
    exact congrArg Weight.val ((v.dimmer hi).restrict_make f x)
  · have k (C : Row R.B) (X : Sb (v.reduce a b C.bdl.obj)) :
        v.grow a b C.bdl X = v.scalarLat C.bdl b := by
      apply le_antisymm (v.grow_upper _ _ _ _)
      simpa only [min_eq_right h] using v.grow_lower a b C.bdl X
    rw [k, k, Lat.pt_scalarLat, Lat.pt_scalarLat, pull_shift, pull_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
