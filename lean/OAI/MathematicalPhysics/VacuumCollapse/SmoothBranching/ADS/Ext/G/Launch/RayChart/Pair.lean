module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Comparing cheap quantities in the pencil
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix FastAdd

variable {A : Type} [Prices A] {p q : ℝ}

/-- Compare at price `p`, within the valuation ring. -/
structure Pair [Sub A] (p : ℝ) (x y : A) : Prop where
  left : Price 0 x
  right : Price 0 y
  diff : Price p (x-y)

namespace Pair

section
variable [AddCommGroup A] [PriceGroup A] {x y z : A}

lemma same (hx : Price 0 x) : Pair p x x :=
  ⟨hx,hx,by rw [sub_self]; exact .zero⟩

lemma symm (h : Pair p x y) : Pair p y x :=
  ⟨h.right,h.left,h.diff.sub_symm⟩

lemma trans (h : Pair p x y) (k : Pair p y z) : Pair p x z :=
  ⟨h.left,k.right,h.diff.sub_trans k.diff⟩

lemma of_right (hp : 0 ≤ p) (h : Price p (x-y)) (hy : Price 0 y) : Pair p x y :=
  ⟨sub_add_cancel x y ▸ (h.mono hp).add hy,hy,h⟩

omit [PriceGroup A] in
lemma mono (h : Pair p x y) (e : q ≤ p) : Pair q x y :=
  ⟨h.left,h.right,h.diff.mono e⟩

lemma value (h : Pair p x y) (hy : Price p y) : Price p x := by
  simpa only [sub_add_cancel] using h.diff.add hy

lemma zero : Pair p (0:A) 0 := .same .zero

lemma one [One A] [PriceOne A] : Pair p (1:A) 1 := .same .one

lemma unit (h : Pair p x y) (hp : 0 < p) (hy : ExactPrice 0 y) : ExactPrice 0 x := by
  simpa only [add_sub_cancel] using hy.add (h.diff.high hp)

lemma neg (h : Pair p x y) : Pair p (-x) (-y) :=
  ⟨h.left.neg,h.right.neg,by rw [neg_sub_neg]; exact h.diff.sub_symm⟩

lemma add {a b : A} (h : Pair p x y) (k : Pair p a b) : Pair p (x+a) (y+b) :=
  ⟨h.left.add k.left,h.right.add k.right,add_sub_add_comm x a y b ▸ h.diff.add k.diff⟩

lemma sub {a b : A} (h : Pair p x y) (k : Pair p a b) : Pair p (x-a) (y-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

lemma sum {ι : Type} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, Pair p (f i) (g i)) :
    Pair p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  refine ⟨.sum fun i hi => (h i hi).left,.sum fun i hi => (h i hi).right,?_⟩
  rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).diff
end

lemma smul [Ring A] {B : Type} [Prices B] [AddCommGroup B] [PriceGroup B]
    [Module A B] [PriceSMul A B] {x y : A} {a b : B} (h : Pair p x y) (k : Pair p a b) :
    Pair p (x • a) (y • b) := by
  refine ⟨zero_add (0:ℝ) ▸ h.left.smul k.left,zero_add (0:ℝ) ▸ h.right.smul k.right,?_⟩
  refine Price.sub_trans (b := y • a) ?_ ?_
  · rw [← sub_smul]; simpa only [add_zero] using h.diff.smul k.left
  · rw [← smul_sub]; simpa only [zero_add] using h.right.smul k.diff

lemma mul [Ring A] [PriceGroup A] [PriceMul A] {x y a b : A} (h : Pair p x y) (k : Pair p a b) :
    Pair p (x*a) (y*b) := h.smul k

lemma prod [CommRing A] [PriceGroup A] [PriceMul A] [PriceOne A]
    {ι : Type} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, Pair p (f i) (g i)) :
    Pair p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact .one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

section
variable [Zoom] {x y : K}

lemma inv (h : Pair p x y) (hp : 0 < p) (hy : ExactPrice 0 y) :
    Pair p x⁻¹ y⁻¹ := by
  have hx := h.unit hp hy
  refine ⟨by zprice [hx],by zprice [hy],?_⟩
  rw [inv_sub_inv hx.ne_zero hy.ne_zero]; zprice [h.symm.diff,hx,hy]

lemma div {a b : K} (h : Pair p a b) (k : Pair p x y) (hp : 0 < p)
    (hy : ExactPrice 0 y) : Pair p (a/x) (b/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul (k.inv hp hy)

lemma pos (h : Pair p x y) (hp : 0 < p) (hy : ExactPrice 0 y) (hy' : 0 < y) :
    0 < x := by zprice +sign [hp,h.diff,hy,hy']

lemma sqrt (h : Pair p x y) (hp : 0 < p) (hy : ExactPrice 0 y) (hy' : 0 < y) :
    Pair p x.sqrt y.sqrt := by
  refine ⟨by zprice [h.left], by zprice [h.right], ?_⟩
  have k : Low 0 (x.sqrt + y.sqrt) := by zprice +sign [hy,hy']
  have e := sq_sub_sq x.sqrt y.sqrt
  rw [K.sq_sqrt (h.pos hp hy hy').le,K.sq_sqrt hy'.le] at e
  zprice [k,e,h.diff]
end

variable {m n : Type}

lemma arr [Sub A] {x y : n → A} (k : ∀ i, Pair p (x i) (y i)) : Pair p x y :=
  ⟨fun i => (k i).left, fun i => (k i).right, fun i => (k i).diff⟩

lemma atIdx [Sub A] {x y : n → A} (k : Pair p x y) (i : n) : Pair p (x i) (y i) :=
  ⟨k.left i,k.right i,k.diff i⟩

lemma mat [Sub A] {x y : Matrix m n A} (k : ∀ i j, Pair p (x i j) (y i j)) :
    Pair p x y :=
  ⟨fun i j => (k i j).left, fun i j => (k i j).right, fun i j => (k i j).diff⟩

lemma entry [Sub A] {x y : Matrix m n A} (k : Pair p x y) (i : m) (j : n) :
    Pair p (x i j) (y i j) := ⟨k.left i j,k.right i j,k.diff i j⟩

lemma transpose [Sub A] {x y : Matrix m n A} (k : Pair p x y) :
    Pair p xᵀ yᵀ := mat fun i j => k.entry j i

variable [Fintype n] [Zoom]

lemma dot {x y v w : n → K} (h : Pair p x y) (k : Pair p v w) :
    Pair p (x ⬝ᵥ v) (y ⬝ᵥ w) := sum fun i _ => (h.atIdx i).mul (k.atIdx i)

lemma mulVec {x y : Matrix m n K} {v w} (h : Pair p x y) (k : Pair p v w) :
    Pair p (x *ᵥ v) (y *ᵥ w) := arr fun i => (arr (h.entry i)).dot k

variable [DecidableEq n] {x y : Matrix n n K}

lemma det (h : Pair p x y) : Pair p x.det y.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact sum fun _ _ => (same (.intCast _)).mul (prod fun _ _ => h.entry _ _)

lemma adjugate (h : Pair p x y) : Pair p x.adjugate y.adjugate := by
  refine mat fun i j => ?_
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine det (mat fun i' j' => ?_)
  rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]; split
    · exact .one
    · exact .zero
  · exact h.entry i' j'

lemma matInv (h : Pair p x y) (hp : 0 < p) (hy : ExactPrice 0 y.det) :
    Pair p x⁻¹ y⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact (h.det.inv hp hy).smul h.adjugate

end Pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
