module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Basic
import Mathlib.Algebra.Group.Prod

/-!
# Product of quivers along a categorical action

This is for taking the pure wall quiver represented in the restriction
category R and combining it with coefficients in the neutral category N.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet PP

abbrev prodQ (Q S : Shape) : Shape where
  Lane := Q.Lane × S.Lane
  Edge x y := Q.Edge x.1 y.1 × S.Edge x.2 y.2

variable {Q S : Shape}

section Rep

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor] (a : R.Action N)

def both (u : Rep Q R) (v : Rep S N) : Rep (prodQ Q S) R where
  ob x := u.ob x.1 ⋆[a] v.ob x.2
  arr e := u.arr e.1 ⋆[a] v.arr e.2

@[simp] theorem both_ob (u : Rep Q R) (v : Rep S N) (x) :
    (both a u v).ob x = u.ob x.1 ⋆[a] v.ob x.2 := rfl

@[simp] theorem both_arr (u : Rep Q R) (v : Rep S N) {x y}
    (e : (prodQ Q S).Edge x y) :
    (both a u v).arr e = u.arr e.1 ⋆[a] v.arr e.2 := rfl

theorem valid_both {u : Rep Q R} {v : Rep S N} (hu : u.Valid) (hv : v.Valid) :
    (both a u v).Valid := fun _ _ e => a.on_star (hu e.1) (hv e.2)

theorem hom_both {u u' : Rep Q R} {v v' : Rep S N} {f g}
    (hu : u.Valid) (hu' : u'.Valid) (hv : v.Valid) (hv' : v'.Valid)
    (hf : u.Hom u' f) (hg : v.Hom v' g) :
    (both a u v).Hom (both a u' v') (fun x => f x.1 ⋆[a] g x.2) where
  on x := a.on_star (hf.on _) (hg.on _)
  nat {x y} e := by
    simp only [both_arr]
    rw [← a.comp_star_comp ((hf.on _).2.trans (hu' e.1).1.symm)
          ((hg.on _).2.trans (hv' e.2).1.symm),
        ← a.comp_star_comp ((hu e.1).2.trans (hf.on _).1.symm)
          ((hv e.2).2.trans (hg.on _).1.symm),
        hf.nat, hg.nat]

private theorem comp {u : Rep Q R} {v : Rep S N} (hu : u.Valid) (hv : v.Valid)
    {x y z w} (p : (prodQ Q S).Edge x y) (q : (prodQ Q S).Edge z w) (mid : y = z) :
    (both a u v).arr q ⊚ (both a u v).arr p =
      (u.arr q.1 ⊚ u.arr p.1) ⋆[a] (v.arr q.2 ⊚ v.arr p.2) := by
  subst z
  exact (a.comp_star_comp ((hu p.1).2.trans (hu q.1).1.symm)
    ((hv p.2).2.trans (hv q.2).1.symm)).symm

private theorem star_congr {f f' : R.Arr} {g g' : N.Arr} (h : f = f') (k : g = g') :
    f ⋆[a] g = f' ⋆[a] g' := by rw [h,k]

variable [Monoid Q.Lane] [Monoid S.Lane]

def prodBraid (b : Braid Q) (c : Braid S) : Braid (prodQ Q S) where
  left x {_ _} e := ⟨b.left x.1 e.1, c.left x.2 e.2⟩
  right e y := ⟨b.right e.1 y.1, c.right e.2 y.2⟩
  swap x y := ⟨b.swap x.1 y.1, c.swap x.2 y.2⟩

theorem coherent_both {u : Rep Q R} {v : Rep S N} (hu : u.Valid) (hv : v.Valid)
    {b : Braid Q} {c : Braid S} (hb : b.Coherent u) (hc : c.Coherent v) :
    (prodBraid b c).Coherent (both a u v) where
  left_one e := star_congr a (hb.left_one e.1) (hc.left_one e.2)
  right_one e := star_congr a (hb.right_one e.1) (hc.right_one e.2)
  left_left x y {_ _} e := star_congr a (hb.left_left x.1 y.1 e.1) (hc.left_left x.2 y.2 e.2)
  left_right x {_ _} e y := star_congr a (hb.left_right x.1 e.1 y.1) (hc.left_right x.2 e.2 y.2)
  right_right e x y := star_congr a (hb.right_right e.1 x.1 y.1) (hc.right_right e.2 x.2 y.2)
  interchange e f := by
    rw [comp a hu hv _ _ rfl, comp a hu hv _ _ rfl]
    exact star_congr a (hb.interchange e.1 f.1) (hc.interchange e.2 f.2)
  swap_swap x y := by
    rw [comp a hu hv _ _ rfl, both_ob, a.id_star]
    exact star_congr a (hb.swap_swap x.1 y.1) (hc.swap_swap x.2 y.2)
  swap_nat e y := by
    rw [comp a hu hv _ _ rfl, comp a hu hv _ _ rfl]
    exact star_congr a (hb.swap_nat e.1 y.1) (hc.swap_nat e.2 y.2)
  swap_mul x y z := by
    rw [comp a hu hv _ _ (mul_assoc x z y).symm]
    exact star_congr a (hb.swap_mul x.1 y.1 z.1) (hc.swap_mul x.2 y.2 z.2)

end Rep

theorem coherent_of_strict {N : Sheet} [N.Tensor] [Monoid S.Lane]
    {v : Rep S N} (hv : v.Valid) {c : Braid S}
    (h : c.Strict v) : c.Coherent v where
  left_one e := by rw [h.left, h.one, Ob.id_one, one_mul]
  right_one e := by rw [h.right, h.one, Ob.id_one, mul_one]
  left_left x y {_ _} e := by rw [h.left, h.mul, Ob.id_mul, h.left, h.left, mul_assoc]
  left_right x {_ _} e y := by rw [h.right, h.left, h.left, h.right, mul_assoc]
  right_right e x y := by rw [h.right, h.right, h.right, h.mul, Ob.id_mul, mul_assoc]
  interchange e f := by
    rw [h.left, h.right, h.right, h.left,
      ← (hv e).1, ← (hv e).2, ← (hv f).1, ← (hv f).2,
      ← Arr.mul_eq_comp', ← Arr.mul_eq_comp]
  swap_swap x y := by rw [h.swap, h.swap, Ob.swap_swap, h.mul]
  swap_nat e y := by
    rw [h.right, h.left, h.swap, h.swap]
    exact Ob.swap_nat_on (hv e) ⟨rfl,rfl⟩
  swap_mul x y z := by
    rw [h.swap, h.mul, h.right, h.left, h.swap, h.swap, Ob.swap_mul_left]

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
