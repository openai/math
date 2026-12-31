module

public import OAI.NumberTheory.Langlands.EN.Motion
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Partial motion algebra
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Motion

open Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K} {m n p : Motion G}

lemma one_left (x : State G (A.prod B)) : (1 : Motion G).left x = x := rfl

lemma mul_left (m n : Motion G) (x : State G (A.prod B)) :
    (m*n).left x = m.left (n.left x) := rfl

lemma one_whole (x : State G A) : (1 : Motion G).whole x = x := push_push_symm _ _

lemma mul_whole (m n : Motion G) (x : State G A) :
    (m*n).whole x = m.whole (n.whole x) := by
  rw [whole, whole, whole, push_symm_push, mul_left]

lemma one_second (x : State G (A.prod (B.prod C))) :
    (1 : Motion G).second x = x :=
  push_symm_push (.swap12 A B C) _

lemma mul_second (m n : Motion G) (x : State G (A.prod (B.prod C))) :
    (m*n).second x = m.second (n.second x) := by
  unfold second
  rw [← Gate.swap12_symm B A, push_symm_push, mul_left]

lemma Compatible.one_left : (1 : Motion G).Compatible n := fun _ => rfl

lemma Compatible.one_right : m.Compatible 1 := by
  intro _ _ _ x
  rw [one_second, one_second]

lemma Compatible.mul_left (hm : m.Compatible n) (hp : p.Compatible n) :
    (m*p).Compatible n := by
  intro _ _ _ x
  rw [Motion.mul_left, hp, hm, Motion.mul_left]

lemma Compatible.mul_right (hn : m.Compatible n) (hp : m.Compatible p) :
    m.Compatible (n*p) := by
  intro _ _ _ x
  rw [mul_second, hn, hp, mul_second]

namespace Lawful

lemma one : (1 : Motion G).Lawful where
  left_zero _ _ := rfl
  dist_left _ _ := rfl
  left_warm _ _ := rfl
  natural _ _ _ := rfl
  spectator _ _ := rfl
  diagonal _ := by rw [one_second, one_left, one_left]

lemma mul (hm : m.Lawful) (hn : n.Lawful) (hc : n.Compatible m) :
    (m*n).Lawful where
  left_zero _ _ := by rw [mul_left, hn.left_zero, hm.left_zero]
  dist_left _ _ := by rw [mul_left, mul_left, hm.dist_left, hn.dist_left]
  left_warm _ _ := by rw [mul_left, hn.left_warm, hm.left_warm, mul_left]
  natural _ _ _ := by rw [mul_left, hn.natural, hm.natural, mul_left]
  spectator _ _ := by rw [mul_left, hn.spectator, hm.spectator, mul_left]
  diagonal _ := by rw [mul_left, hm.diagonal, hn.diagonal, ← hc, mul_left, mul_second]

lemma dist_whole (hm : m.Lawful) (x y : State G A) :
    dist (m.whole x) (m.whole y) = dist x y := by
  rw [whole, whole, dist_push, hm.dist_left, dist_push]

lemma pass (hm : m.Lawful) (e : Gate (B.prod C) D)
    (f : Gate ((A.prod B).prod C) (A.prod D))
    (h : ∀ z, f z = (z.1.1, e (z.1.2, z.2))) (x : State G (A.prod B)) (y : State G C) :
    m.left (push f (x ⊗ₑ y)) = push f (m.left x ⊗ₑ y) := by
  rw [show f = (Gate.assoc A B C).trans ((Gate.refl A).prod e) from Gate.ext h,
    push_trans, hm.natural, hm.spectator, push_trans]

lemma left_tens (hm : m.Lawful) (x : State G A) (y : State G B) :
    m.left (x ⊗ₑ y) = m.whole x ⊗ₑ y := by
  have := hm.pass (.unitProd B) ((Gate.prodUnit A).prod (.refl _))
    (fun _ => rfl) (push (Gate.prodUnit A).symm x) y
  rwa [push_prod, push_push_symm, push_prod, push_refl] at this

lemma left_shuffle (hm : m.Lawful) (x : State G (A.prod B)) (y : State G (C.prod D)) :
    m.left (push (.shuffle ..) (x ⊗ₑ y)) = push (.shuffle ..) (m.left x ⊗ₑ m.left y) := by
  apply push_injective (.assoc A C (B.prod D))
  rw [hm.diagonal, ← push_trans, ← push_trans]
  let f := (Gate.shuffle A B C D).trans (.assoc ..)
  have H : m.second (push f (x ⊗ₑ y)) = push f (x ⊗ₑ m.left y) := by
    rw [second, ← Gate.swap12_symm A C]
    apply Eq.symm
    rw [eq_push_iff, Gate.symm_symm, ← push_trans, ← push_trans]
    let g := (Gate.swap ..).trans (f.trans (.swap12 ..))
    let e := (Gate.swap12 D A B).trans ((Gate.refl A).prod (.swap ..))
    have := hm.pass e g (fun _ => rfl) y x
    dsimp only [g] at this
    rw [push_trans, push_swap, push_trans (.swap ..), push_swap] at this
    exact this.symm
  rw [H, hm.pass (.swap12 ..) f (fun _ => rfl)]


lemma dist_by_swap (hm : m.Lawful) (x : State G (A.prod B))
    (e : Gate ((A.prod B).prod (A.prod B)) ((A.prod B).prod (A.prod B)))
    (he : ∀ z, e z = ((z.2.1, z.1.2), z.1.1, z.2.2)) :
    dist (m.left x) x ≤
      2 * dist (push e (x ⊗ₑ x)) (x ⊗ₑ x) +
      dist (m.whole (push (.swap ..) x)) (push (.swap ..) x) := by
  let y := push (.swap ..) x
  let a := y ⊗ₑ x
  let b := push (.shuffle ..) a
  have hd : dist b a = dist (push e (x ⊗ₑ x)) (x ⊗ₑ x) := by
    let f := (Gate.swap A B).prod (.refl (A.prod B))
    rw [← dist_push f (push _ (x ⊗ₑ x)) _, ← push_trans,
      show e.trans f = f.trans (.shuffle ..) from
        Gate.ext fun z => by rw [Gate.trans_apply, he]; rfl, push_trans, push_prod, push_refl]
  calc
    dist (m.left x) x
      ≤ dist (m.left y ⊗ₑ m.left x) a := dist_right_le_dist_tens ..
    _ = dist (m.left b) b := by rw [hm.left_shuffle, dist_push]
    _ ≤ dist (m.left b) (m.left a) + dist (m.left a) a + dist a b :=
      dist_triangle4 ..

    _ = _ := by
      rw [hm.dist_left, dist_comm a b, hd]
      dsimp only [a]
      rw [hm.left_tens, dist_tens_tens_right, add_right_comm, two_mul]

end Lawful
end OAI.NumberTheory.Langlands.EN.Motion
