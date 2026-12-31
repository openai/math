module

public import OAI.NumberTheory.Langlands.TensorMk

/-!
# Projective tensor product as coproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper PTensor

namespace Arena

variable {A B C D : Arena} {σ : ℂ →+* ℂ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

section

variable [CompleteSpace W] [RingHomIsometric σ]

/-- Bilinear lift. -/
def lift (f : A →SL[σ] B →SL[σ] W) : A.tensor B →SL[σ] W := PTensor.lift f

@[simp] lemma lift_box (f : A →SL[σ] B →SL[σ] W) (x y) :
    lift f (box x y) = f x y := lift_tmul f x y

lemma lift_pres {w : CGrade W} {f : A →SL[σ] B →SL[σ] W}
    (hf : ∀ j k x y, A.gr.Homog j x → B.gr.Homog k y → w.Homog (j+k) (f x y)) :
    (A.tensor B).gr.Pres w (lift f) := by
  intro i a ha
  refine A.homog_tensor_induction B (P := fun a => w.Homog i (lift f a)) ha ?_ ?_ ?_
  · exact (w.isClosed i).preimage (lift f).continuous
  · rintro j k x y hx hy rfl
    rw [lift_box]; exact hf j k x y hx hy
  · intro x y hx hy
    rw [map_add]; exact hx.add hy

/-- Tensor of bounded maps. -/
def both (f : A →SL[σ] C) (g : B →SL[σ] D) :
    A.tensor B →SL[σ] C.tensor D :=
  lift (box.bilinearComp f g)

@[simp] lemma both_box (f : A →SL[σ] C) (g : B →SL[σ] D) (x y) :
    both f g (box x y) = box (f x) (g y) := by simp [both]

lemma both_pres {f : A →SL[σ] C} {g : B →SL[σ] D}
    (hf : A.gr.Pres C.gr f) (hg : B.gr.Pres D.gr g) :
    (A.tensor B).gr.Pres (C.tensor D).gr (both f g) :=
  lift_pres fun _ _ _ _ hx hy => homog_box (hf hx) (hg hy)

end

@[ext] lemma box_ext {f g : A.tensor B →SL[σ] W}
    (h : ∀ x y, f (box x y) = g (box x y)) : f = g :=
  PTensor.ext h

variable (A B)

/-- Include the first factor. -/
def left : A.Hom (A.tensor B) where
  L := box.flip 1
  one' := rfl
  mul' x y := by
    change box (x*y) 1 = box x 1 * box y 1
    rw [box_mul B.homog_one]
    simp
  pres i x hx := (add_zero i) ▸ homog_box hx B.homog_one

/-- Include the second factor. -/
def right : B.Hom (A.tensor B) where
  L := box 1
  one' := rfl
  mul' x y := by
    induction x using B.gr.induction with
    | homog i x _ _ hx => rw [box_mul hx,map_one (A.bend i),one_mul]
    | add x z hx hz => rw [add_mul,map_add,map_add,hx,hz,add_mul]
  pres i y hy := (zero_add i) ▸ homog_box A.homog_one hy

variable {A B}

lemma left_mul_box (x z : A) (w : B) :
    left A B x * box z w = box (x*z) w := by
  change box x 1 * box z w = _
  rw [box_mul B.homog_one,one_mul,bend_zero]

lemma left_right (x : A) (y : B) :
    left A B x * right A B y = box x y := by
  change left A B x * box 1 y = _
  rw [left_mul_box, mul_one]

lemma box_mul_right (x : A) (y w : B) :
    box x y * right A B w = box x (y*w) := by
  rw [← left_right, mul_assoc, ← map_mul, left_right]

lemma left_apply (x : A) : left A B x = box x 1 := rfl
lemma right_apply (y : B) : right A B y = box 1 y := rfl

lemma tensor_ext {f g : SHom σ (A.tensor B) C}
    (h : ∀ x, f (left A B x) = g (left A B x))
    (k : ∀ y, f (right A B y) = g (right A B y)) : f = g :=
  SHom.ext (box_ext fun x y => by simp [← left_right,h,k])

lemma SHom.bend (f : SHom σ A B) (i x) :
    B.bend i (f x) = f (A.bend i x) := by
  induction x using A.gr.induction with
  | homog j x _ _ hx =>
    rw [bend_homog _ (f.homog hx), bend_homog _ hx, map_smulₛₗ, sgn, map_zpow₀,
      map_neg,map_one]
  | add _ _ hx hy => simp [hx,hy]

variable [RingHomIsometric σ]

/-- Combine two maps by multiplication. -/
def merge (f : SHom σ A C) (g : SHom σ B C) : SHom σ (A.tensor B) C where
  L := lift (C.mul.bilinearComp f.L g.L)
  one' := by rw [← box_one,lift_box]; simp
  pres := lift_pres fun _ _ _ _ hx hy => C.homog_mul (f.homog hx) (g.homog hy)
  mul' x y := by
    induction x using A.box_induction B with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ ha hb => rw [add_mul,map_add,map_add,ha,hb,add_mul]
    | box i j x z _ hz =>
      induction y using A.tensor_induction B with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
      | box y w =>
        rw [box_mul hz]
        simp only [lift_box, ContinuousLinearMap.bilinearComp_apply, SHom.L_coe, mul_apply,
          map_mul, ← f.bend]
        rw [mul_assoc, ← mul_assoc _ (g z), ← C.comm_bend (g.homog hz), mul_assoc,
          ← mul_assoc (f x)]

@[simp] lemma merge_box (f : SHom σ A C) (g : SHom σ B C) (x y) :
    merge f g (box x y) = f x * g y :=
  lift_box (C.mul.bilinearComp f.L g.L) _ _

@[simp] lemma merge_left (f : SHom σ A C) (g : SHom σ B C) (x) :
    merge f g (left A B x) = f x := by simp [left_apply]

@[simp] lemma merge_right (f : SHom σ A C) (g : SHom σ B C) (y) :
    merge f g (right A B y) = g y := by simp [right_apply]

def tensMap (f : SHom σ A C) (g : SHom σ B D) :
    SHom σ (A.tensor B) (C.tensor D) :=
  merge ((left C D).comp f) ((right C D).comp g)

@[simp] lemma tensMap_box (f : SHom σ A C) (g : SHom σ B D) (x y) :
    tensMap f g (box x y) = box (f x) (g y) := by simp [tensMap,left_right]

@[simp] lemma tensMap_left (f : SHom σ A C) (g : SHom σ B D) (x) :
    tensMap f g (left A B x) = left C D (f x) := by simp [tensMap]

@[simp] lemma tensMap_right (f : SHom σ A C) (g : SHom σ B D) (y) :
    tensMap f g (right A B y) = right C D (g y) := by simp [tensMap]

lemma tensMap_L (f : SHom σ A C) (g : SHom σ B D) :
    (tensMap f g).L = both f.L g.L := box_ext fun x y => by simp

end Arena
end OAI.NumberTheory.Langlands
