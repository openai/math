module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Adjoint

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid.Graph

variable {R A B C D : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  {P : FrameGrid R A B} {Q : FrameGrid R C D} {f : A →+ C} {g : D →+ B}
  (u : P.Graph Q f g) {x : P.E} {y : Q.E}

def push (x d) (e : P.snd x = g d) : Q.E := (u.forth _ _ e).exists.choose

theorem rel_push (x d) (e : P.snd x = g d) : u.rel x (u.push x d e) :=
  (u.forth _ _ e).exists.choose_spec.2

@[simp] theorem fst_push (x d) (e : P.snd x = g d) :
    Q.fst (u.push x d e) = f (P.fst x) := u.fst (u.rel_push ..)

@[simp] theorem snd_push (x d) (e : P.snd x = g d) :
    Q.snd (u.push x d e) = d := (u.forth _ _ e).exists.choose_spec.1

theorem push_eq (h : u.rel x y) {d} (e : P.snd x = g d) (b : Q.snd y = d) :
    u.push x d e = y :=
  u.right_unique (u.rel_push ..) h (by simp [b])

def pushHom (d : D) : P.h.Slice (g d) →+ Q.h.Slice d :=
  AddMonoidHom.mk'
    (fun z => ⟨u.push z.val d z.eq, by simp⟩)
    (fun z w => Side.Slice.ext
      (u.push_eq (u.add_h (u.rel_push _ _ z.eq) (u.rel_push _ _ w.eq) (by simp))
        (by simp) (by simp)))

theorem rel_pushHom (d z) : u.rel z.val (u.pushHom d z).val := u.rel_push _ _ z.eq

theorem rel_of_pushHom (d) (z : P.h.Slice (g d)) (w : Q.h.Slice d)
    (e : u.pushHom d z = w) : u.rel z.val w.val := by subst w; exact u.rel_pushHom ..

theorem pushHom_eq (d) (z : P.h.Slice (g d)) (w : Q.h.Slice d)
    (h : u.rel z.val w.val) : u.pushHom d z = w :=
  Side.Slice.ext (u.push_eq h z.eq w.eq)

theorem zero_h (d) : u.rel (P.h.zero (g d)) (Q.h.zero d) :=
  u.rel_of_pushHom _ 0 0 (map_zero _)

theorem mul_h (n : ℤ) (h : u.rel x y) :
    u.rel (P.h.mul n x) (Q.h.mul n y) := by
  let z : P.h.Slice (g (Q.snd y)) := ⟨x,u.snd h⟩
  let w : Q.h.Slice (Q.snd y) := ⟨y,rfl⟩
  simpa only [Side.val_zsmul,z,w] using
    u.rel_of_pushHom _ (n • z) (n • w) (by rw [map_zsmul, u.pushHom_eq _ z w h])

variable {ι : Type} [Fintype ι]

theorem sum_h {x : ι → P.E} {y : ι → Q.E} (h : ∀ i, u.rel (x i) (y i))
    {d} (e : ∀ i, Q.snd (y i) = d) :
    u.rel (P.h.sum (g d) x) (Q.h.sum d y) := by
  let z (i) : P.h.Slice (g d) := ⟨x i, by rw [u.snd (h i), e]⟩
  let w (i) : Q.h.Slice d := ⟨y i,e i⟩
  have k (i) : u.pushHom d (z i) = w i := u.pushHom_eq _ _ _ (h i)
  simpa only [Side.val_sum,z,w] using
    u.rel_of_pushHom d (∑ i, z i) (∑ i, w i) (by simp_rw [map_sum,k])

theorem zero_v (a) : u.rel (P.v.zero a) (Q.v.zero (f a)) := u.flip.zero_h a

theorem mul_v (n : ℤ) (h : u.rel x y) :
    u.rel (P.v.mul n x) (Q.v.mul n y) := u.flip.mul_h n h

theorem sum_v {x : ι → P.E} {y : ι → Q.E} (h : ∀ i, u.rel (x i) (y i))
    {a} (e : ∀ i, P.fst (x i) = a) :
    u.rel (P.v.sum a x) (Q.v.sum (f a) y) := u.flip.sum_h h e

theorem ratio {x' y'} (h : u.rel x y) (h' : u.rel x' y')
    (e : P.fst x = P.fst x') (k : Q.snd y = Q.snd y') :
    P.ratio x x' = Q.ratio y y' := by
  apply Q.eq_ratio
  have t := u.smul (P.ratio x x') h'
  rw [P.ratio_smul e (by rw [u.snd h,u.snd h',k])] at t
  exact u.right_unique t h (by simp [k])

end FrameGrid.Graph
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
