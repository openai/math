module

public import OAI.NumberTheory.Langlands.DG.Vec.Action
public import OAI.NumberTheory.Langlands.DG.TwSeq

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open _root_.CategoryTheory Limits

variable {X Y Z : vec.Obj}

@[instance_reducible] def shiftedGr (X : vec.Obj) (n : ℤ) : Gr :=
  { (tw.regrade X.toGr (-n)) with carrier := X, add := X.add, module := X.module }

theorem shiftedGr_deg (X : vec.Obj) (n m : ℤ) (x : X) :
    @Deg (shiftedGr X n) m x ↔ Deg (n+m) x := by
  change X.wt x + ((-n : ℤ):ℚ) • x = (m:ℚ) • x ↔ _
  rw [← eq_sub_iff_add_eq,← sub_smul,← Int.cast_sub,
    show m - -n = n+m by omega]
  rfl

@[instance_reducible] def shifted (X : vec.Obj) (n : ℤ) : vec.Obj :=
  { toGr := shiftedGr X n
    d := sign n • X.d
    d_deg := by
      intro m x h
      rw [shiftedGr_deg] at h
      rw [shiftedGr_deg,← add_assoc]
      exact h.d.smul _
    dd := by
      intro x
      change sign n • X.d (sign n • X.d x) = 0
      rw [map_smul,X.dd,smul_zero,smul_zero] }

theorem shifted_deg (n m : ℤ) (x : X) :
    @Deg (shifted X n).toGr m x ↔ Deg (n+m) x :=
  shiftedGr_deg ..

theorem shifted_d (n : ℤ) (x : X) :
    (shifted X n).d x = sign n • X.d x := rfl

def up (X : vec.Obj) (n : ℤ) : vec.hom X (shifted X n) :=
  lift (.id : X →ₗ[ℚ] X) (-n) (by
    intro m x h
    apply (shifted_deg n _ x).mpr
    rw [← add_assoc,add_neg_cancel,zero_add]
    exact h)

def down (X : vec.Obj) (n : ℤ) : vec.hom (shifted X n) X :=
  lift (.id : X →ₗ[ℚ] X) n (fun {_ _} => (shifted_deg n _ _).mp)

theorem act_up (X : vec.Obj) (n : ℤ) (x : X) : act (up X n) x = x := rfl
theorem act_down (X : vec.Obj) (n : ℤ) (x : X) : act (down X n) x = x := rfl

theorem up_deg (X : vec.Obj) (n : ℤ) : Deg (-n) (up X n) := lift_deg ..
theorem down_deg (X : vec.Obj) (n : ℤ) : Deg n (down X n) := lift_deg ..

def shift (X : vec.Obj) (n : ℤ) : vec.Shift X n where
  obj := shifted X n
  to_ := up X n
  from_ := down X n
  to_deg := up_deg ..
  from_deg := down_deg ..
  d_to := ext (by
    intro x
    rw [act_d (up_deg ..),act_up,act_up,shifted_d,sign_neg,
        sub_self,map_zero]
    rfl)
  left_inv := rfl
  right_inv := rfl

end Vec
end OAI.NumberTheory.Langlands.DG
