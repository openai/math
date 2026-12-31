module

public import OAI.NumberTheory.Langlands.Bose.Test

/-! # More lemmas comparing probes -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
variable {E K A ι : Type} [Field K] [CommRing A] [Algebra K A]
  {p : Price E K} {s : Back E K A} {x y z : Sheet E A} {a c : ℝ}
  {t : Finset ι} {f g : ι → Sheet E A}

theorem Back.adjoin_applyTo (s : Back E K A) (x y : Sheet E A) :
    (s.adjoin x).applyTo y = s.applyTo (x*y) :=
  Sheet.zipWith_assoc_of s x y (fun _ _ _ => rfl)

theorem bill_adjoin (p : Price E K) (s : Back E K A) (x y : Sheet E A) :
    bill p (s.adjoin x) y = bill p s (x*y) := by
  simp only [bill, Back.adjoin_applyTo]

theorem Under.finset_prod (h : ∀ i ∈ t, Under p s (f i) (g i)) :
    Under p s (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .refl 1
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Under.del_mul (h : Under p s 1 x) (g : Under p s 1 y) : Under p s 1 (x*y) := by
  simpa only [one_mul] using h.mul g

theorem Under.del_left (h : Under p s 1 x) (y : Sheet E A) : Under p s y (x*y) := by
  simpa only [one_mul] using h.mul_right y

theorem Under.del_right (h : Under p s 1 x) (y : Sheet E A) : Under p s y (y*x) := by
  simpa only [mul_one] using h.mul_left y

theorem Under.del_finset_prod (h : ∀ i ∈ t, Under p s 1 (f i)) :
    Under p s 1 (∏ i ∈ t, f i) := by
  simpa only [Finset.prod_const_one] using Under.finset_prod (f := fun _ => 1) h

theorem Free.finset_prod (h : ∀ i ∈ t, Free p s x (f i)) :
    Free p s x (∏ i ∈ t, f i) :=
  Finset.prod_induction f _ (fun _ _ => Free.mul) .one h

theorem Free.of_mem {i} (hi : i ∈ t) (h : Free p s (f i) y) :
    Free p s (∏ j ∈ t, f j) y := by
  classical
  rw [← Finset.mul_prod_erase t f hi]
  exact h.right _

theorem Free.trans_del (h : Free p s x y) (hy : Under p s 1 y)
    (g : Free p s y z) : Free p s x z :=
  h.of_append (g.left x) hy

theorem Free.of_under (h : Free p s x y) (hz : Under p s z y) : Free p s x z :=
  (hz.mul_left x).trans h

theorem Pays.right (h : Pays p s x y c) (z : Sheet E A) : Pays p s (x*z) y c := by
  intro w
  rw [mul_right_comm x z, mul_assoc, mul_assoc x z]
  exact h _


theorem Pays.left (h : Pays p s x y c) (z : Sheet E A) : Pays p s (z*x) y c := by
  rw [mul_comm]
  exact h.right _

theorem Pays.of_under (h : Pays p s x y c) (hz : Under p s z y) : Pays p s x z c :=
  fun _ => (hz.mul_left x _).trans (h _)

theorem Pays.mul (h : Pays p s x y a) (g : Pays p s x z c) :
    Pays p s x (y*z) (a+c) :=
  h.append (g.right y)

theorem Pays.of_append (h : Pays p s x y a) (g : Pays p s (x*y) z c)
    (hy : Under p s 1 y) : Pays p s x z (a+c) :=
  (h.append g).of_under (hy.del_left z)

theorem Pays.finset_prod {d : ι → ℝ} (h : ∀ i ∈ t, Pays p s x (f i) (d i)) :
    Pays p s x (∏ i ∈ t, f i) (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, pays_zero]; exact .one
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end OAI.NumberTheory.Langlands.Bose
