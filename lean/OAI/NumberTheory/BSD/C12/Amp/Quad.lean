module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Quadratic functions on additive groups

Unbundled API to match curve pullbacks and scores.
No restriction on 2-torsion, so use the full cube axiom.
`cross` agrees with `QuadraticMap.polar` (no 1/2).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

variable {G A H : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup H]

structure IsQuad (q : G → A) : Prop where
  neg (x : G) : q (-x) = q x
  cube (x y z : G) : q (x+y+z) + q x + q y + q z =
    q (x+y) + q (x+z) + q (y+z)

namespace IsQuad

def cross (q : G → A) (x y : G) : A := q (x+y) - q x - q y

theorem cross_comm (q : G → A) (x y : G) : cross q x y = cross q y x := by
  unfold cross
  rw [add_comm x]
  abel

theorem apply_add (q : G → A) (x y : G) :
    q (x+y) = q x + q y + cross q x y := by
  unfold cross
  abel

variable {q : G → A} (h : IsQuad q)
include h

theorem zero : q 0 = 0 := by
  simpa using h.cube 0 0 0

theorem precomp {F : Type*} [FunLike F H G] [AddMonoidHomClass F H G]
    (f : F) : IsQuad (fun x => q (f x)) where
  neg x := by rw [map_neg, h.neg]
  cube x y z := by simp only [map_add]; exact h.cube ..

theorem postcomp {F : Type*} [FunLike F A H] [AddMonoidHomClass F A H]
    (f : F) : IsQuad (fun x => f (q x)) where
  neg x := by rw [h.neg]
  cube x y z := by simp only [← map_add]; rw [h.cube]

theorem cross_zero_left (y : G) : cross q 0 y = 0 := by
  simp [cross, h.zero]
theorem cross_zero_right (x : G) : cross q x 0 = 0 := by
  simp [cross, h.zero]

theorem cross_add_left (x y z : G) :
    cross q (x+y) z = cross q x z + cross q y z := by
  unfold cross
  rw [← add_sub_cancel_right (q (x+y+z)) (q x + q y + q z),
    ← add_assoc, ← add_assoc, h.cube]
  abel

theorem cross_add_right (x y z : G) :
    cross q x (y+z) = cross q x y + cross q x z := by
  rw [cross_comm, h.cross_add_left, cross_comm _ y, cross_comm _ z]

def crossHom (h' : IsQuad q) : G →+ G →+ A where
  toFun x :=
    { toFun := cross q x
      map_zero' := h'.cross_zero_right _
      map_add' := h'.cross_add_right x }
  map_zero' := AddMonoidHom.ext h'.cross_zero_left
  map_add' x y := AddMonoidHom.ext (h'.cross_add_left x y)

@[simp] theorem crossHom_apply (x y : G) : h.crossHom x y = cross q x y := rfl

theorem cross_neg_left (x y : G) :
    cross q (-x) y = -cross q x y := by
  rw [cross_comm, cross_comm q x]
  exact map_neg (h.crossHom y) x
theorem cross_neg_right (x y : G) : cross q x (-y) = -cross q x y :=
  map_neg (h.crossHom x) y

theorem cross_sub_left (x y z : G) : cross q (x-y) z = cross q x z - cross q y z := by
  rw [sub_eq_add_neg, h.cross_add_left, h.cross_neg_left, sub_eq_add_neg]
theorem cross_sub_right (x y z : G) : cross q x (y-z) = cross q x y - cross q x z :=
  map_sub (h.crossHom x) y z

theorem cross_nsmul_left (n : ℕ) (x y : G) :
    cross q (n • x) y = n • cross q x y := by
  rw [cross_comm, cross_comm q x]
  exact map_nsmul (h.crossHom y) _ _
theorem cross_nsmul_right (n : ℕ) (x y : G) :
    cross q x (n • y) = n • cross q x y :=
  map_nsmul (h.crossHom x) _ _

theorem cross_zsmul_left (n : ℤ) (x y : G) :
    cross q (n • x) y = n • cross q x y := by
  rw [cross_comm, cross_comm q x]
  exact map_zsmul (h.crossHom y) _ _
theorem cross_zsmul_right (n : ℤ) (x y : G) :
    cross q x (n • y) = n • cross q x y :=
  map_zsmul (h.crossHom x) _ _

theorem sub (x y : G) : q (x-y) = q x + q y - cross q x y := by
  rw [sub_eq_add_neg, apply_add q, h.neg, h.cross_neg_right, sub_eq_add_neg]

theorem cross_self (x : G) : cross q x x = 2 • q x := by
  have := (h.sub x x).symm
  rw [sub_self, h.zero, sub_eq_zero] at this
  rw [two_smul, this]

theorem parallelogram (x y : G) :
    q (x+y) + q (x-y) = 2 • q x + 2 • q y := by
  rw [apply_add q x y, h.sub]
  abel

theorem nsmul (n : ℕ) (x : G) : q (n • x) = (n^2) • q x := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [succ_nsmul, apply_add q, ih, h.cross_nsmul_left, h.cross_self]
    module

theorem zsmul (n : ℤ) (x : G) : q (n • x) = (n^2) • q x := by
  cases n with
  | ofNat n =>
    change q ((n : ℤ) • x) = (n : ℤ)^2 • q x
    rw [← Int.natCast_pow, natCast_zsmul, natCast_zsmul]
    exact h.nsmul _ _
  | negSucc n =>
    change q ((-((n+1:ℕ):ℤ)) • x) = ((-((n+1:ℕ):ℤ))^2) • q x
    rw [neg_smul, h.neg, neg_sq, ← Int.natCast_pow, natCast_zsmul, natCast_zsmul]
    exact h.nsmul _ _

variable {ι : Type*}

theorem cross_sum_left (s : Finset ι) (x : ι → G) (y : G) :
    cross q (∑ i ∈ s, x i) y = ∑ i ∈ s, cross q (x i) y := by
  simp_rw [cross_comm q _ y]
  exact map_sum (h.crossHom y) x s

theorem cross_sum_right (x : G) (s : Finset ι) (y : ι → G) :
    cross q x (∑ i ∈ s, y i) = ∑ i ∈ s, cross q x (y i) :=
  map_sum (h.crossHom x) y s

theorem sum [LinearOrder ι] (s : Finset ι) (x : ι → G) :
    q (∑ i ∈ s, x i) = (∑ i ∈ s, q (x i)) +
      ∑ i ∈ s, ∑ j ∈ s with i < j, cross q (x i) (x j) := by
  induction s using Finset.induction_on_min with
  | empty => simp [h.zero]
  | insert i s hlt ih =>
    have hni : i ∉ s := fun hi => lt_irrefl _ (hlt i hi)
    have ee : {j ∈ insert i s | i < j} = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_true_of_mem hlt]
    have es :
        (∑ k ∈ s, ∑ j ∈ insert i s with k < j, cross q (x k) (x j)) =
        ∑ k ∈ s, ∑ j ∈ s with k < j, cross q (x k) (x j) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.filter_insert, ite_eq_right (hlt k hk).not_gt]
    rw [Finset.sum_insert hni, Finset.sum_insert hni, Finset.sum_insert hni,
      apply_add q, ih, h.cross_sum_right, ee, es]
    abel

theorem double_sum (s : Finset ι) (x : ι → G) :
    2 • q (∑ i ∈ s, x i) = ∑ i ∈ s, ∑ j ∈ s, cross q (x i) (x j) := by
  simp_rw [← h.cross_self, h.cross_sum_left, h.cross_sum_right]

/-- Secant expansion used to compare against a scaled witness. -/
theorem secant (x y : G) (m : ℤ) :
    q x - m^2 • q y = (1-m) • q (x - m • y) +
      m • q ((x - m • y) + y) - m • q y := by
  rw [apply_add q (x - m • y), h.cross_sub_left, h.cross_zsmul_left,
    h.cross_self, h.sub, h.zsmul, h.cross_zsmul_right]
  module

end BSD.IsQuad
