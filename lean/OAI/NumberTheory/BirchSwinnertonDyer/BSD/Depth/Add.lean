module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs

/-!
# Rank additivity and cubical rank calculation

A further axiom on map ranks: additivity on orthogonal idempotents.
Included is the `Ballast` lemma package for calculating the ranks of
products of complementary idempotents. It allows one to argue inductively
by "dropping a leaf" without describing an entire cube of objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth
open RankCat

class RankAdd (C : Type*) [Category* C] [Preadditive C] [RankCat C] : Prop where
  orthogonal {X : C} (p q : X ⟶ X) (hp : p ≫ p = p) (hq : q ≫ q = q)
    (hpq : p ≫ q = 0) (hqp : q ≫ p = 0) :
    rk (p + q) = rk p + rk q

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C} {ι : Type*}

namespace RankAdd

variable [RankCat C] [RankAdd C]

lemma diff {p q : X ⟶ X} (hp : p ≫ p = p) (hq : q ≫ q = q)
    (hpq : p ≫ q = q) (hqp : q ≫ p = q) :
    rk (p - q) = rk p - rk q := by
  rw [eq_sub_iff_add_eq, ← orthogonal _ _ _ hq, sub_add_cancel]
  all_goals simp [hp,hq,hpq,hqp]

lemma split {p q : X ⟶ X} (hp : p ≫ p = p) (hq : q ≫ q = q) (hc : p ≫ q = q ≫ p) :
    rk (p ≫ (𝟙 X - q)) = rk p - rk (p ≫ q) := by
  rw [Preadditive.comp_sub, Category.comp_id]
  have h : p ≫ p ≫ q = p ≫ q := by rw [← Category.assoc, hp]
  have h' : (p ≫ q) ≫ p = p ≫ q := by rw [Category.assoc, ← hc, h]
  exact diff hp (by rw [← Category.assoc, h', Category.assoc, hq]) h h'

lemma sum {s : Finset ι} (p : ι → (X ⟶ X)) (h : ∀ i ∈ s, p i ≫ p i = p i)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i ≫ p j = 0) :
    rk (∑ i ∈ s, p i) = ∑ i ∈ s, rk (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi' := Finset.mem_insert_self i s
    have hs := Finset.subset_insert i s
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih (fun _ hj => h _ (hs hj))
      (fun _ hj _ hk => orth _ (hs hj) _ (hs hk))]
    refine orthogonal _ _ (h i hi') ?_ ?_ ?_

    · rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj, h j (hs hj)]
      exact fun _ hk ne => orth _ (hs hj) _ (hs hk) ne.symm
    · rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun _ hj => orth _ hi' _ (hs hj) (by rintro rfl; contradiction)
    · rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun _ hj => orth _ (hs hj) _ hi' (by rintro rfl; contradiction)

end RankAdd

namespace Ballast
/-- The projectors in a configuration: base `u` (often a sector)
and leaf projectors `p i`. -/
structure Diagonal (u : X ⟶ X) (p : ι → (X ⟶ X)) (s : Finset ι) : Prop where
  idem : u ≫ u = u
  square : ∀ ⦃i⦄, i ∈ s → p i ≫ p i = p i
  fix : ∀ ⦃i⦄, i ∈ s → u ≫ p i = p i ≫ u
  comm : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → p i ≫ p j = p j ≫ p i

/-- Comparison with a smaller configuration in which leaf `i` is dropped.
On base projectors this exhibits `p i` as projecting onto a copy of
the smaller configuration. -/
def Triangle (u : X ⟶ X) (p : ι → (X ⟶ X)) (v : Y ⟶ Y) (q : ι → (Y ⟶ Y))
    (s : Finset ι) (i : ι) : Prop :=
  ∃ (a : Y ⟶ X) (b : X ⟶ Y),
    v ≫ a = a ≫ u ∧
    v ≫ a ≫ b = v ∧
    u ≫ p i = u ≫ b ≫ a ∧
    ∀ j ∈ s, j ≠ i → q j ≫ a = a ≫ p j

/-- Product of complements on the base projector. -/
def take (u : X ⟶ X) (p : ι → (X ⟶ X)) (l : List ι) : X ⟶ X :=
  u ≫ @List.prod (End X) _ _ (l.map (fun i => 𝟙 X - p i))

variable {u : X ⟶ X} {p : ι → (X ⟶ X)} {v : Y ⟶ Y} {q : ι → (Y ⟶ Y)}
  {s : Finset ι} {l : List ι} {i : ι}

@[simp] lemma take_nil : take u p [] = u := Category.comp_id u
lemma take_cons : take u p (i :: l) = take u p l ≫ (𝟙 X - p i) :=
  (Category.assoc ..).symm

@[reassoc]
lemma take_natural (a : X ⟶ Y) (hu : u ≫ a = a ≫ v)
    (hp : ∀ i ∈ l, p i ≫ a = a ≫ q i) :
    take u p l ≫ a = a ≫ take v q l := by
  induction l with
  | nil => rw [take_nil,take_nil,hu]
  | cons j l ih =>
    have h : (𝟙 _ - p j) ≫ a = a ≫ (𝟙 _ - q j) := by simp [hp]
    rw [take_cons,take_cons,Category.assoc,h,← Category.assoc,
      ih (fun _ hk => hp _ (List.mem_cons_of_mem _ hk)), Category.assoc]

namespace Diagonal

variable (d : Diagonal u p s)
include d

@[reassoc] lemma take_p (hi : i ∈ s) (hl : ∀ j ∈ l, j ∈ s) :
    take u p l ≫ p i = p i ≫ take u p l :=
  take_natural _ (d.fix hi) (fun _ hj => d.comm (hl _ hj) hi)

@[reassoc] lemma u_take : u ≫ take u p l = take u p l := by
  rw [take, ← Category.assoc, d.idem]

@[reassoc] lemma take_u (hl : ∀ j ∈ l, j ∈ s) :
    take u p l ≫ u = take u p l :=
  (take_natural u rfl (fun _ hj => (d.fix (hl _ hj)).symm)).trans d.u_take

@[reassoc] lemma p_take_zero (hl : ∀ j ∈ l, j ∈ s) (hi : i ∈ l) :
    p i ≫ take u p l = 0 := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    have hl' : ∀ j ∈ l, j ∈ s := fun _ hj => hl _ (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [← d.take_p (hl _ hi) hl, take_cons, Category.assoc, Preadditive.sub_comp,
        Category.id_comp, d.square (hl _ hi), sub_self, Limits.comp_zero]
    · rw [take_cons, ← Category.assoc, ih hl' hi, Limits.zero_comp]

@[reassoc] lemma take_p_zero (hl : ∀ j ∈ l, j ∈ s) (hi : i ∈ l) :
    take u p l ≫ p i = 0 := by
  rw [d.take_p (hl _ hi) hl, d.p_take_zero hl hi]

omit d in
@[reassoc] lemma comp_take (f : Y ⟶ X) (hu : f ≫ u = f) (hp : ∀ i ∈ l, f ≫ p i = 0) :
    f ≫ take u p l = f := by
  induction l with
  | nil => rw [take_nil,hu]
  | cons i l ih =>
    rw [take_cons, ← Category.assoc, ih (fun _ hj => hp _ (List.mem_cons_of_mem _ hj)),
      Preadditive.comp_sub, hp i List.mem_cons_self, sub_zero, Category.comp_id]

omit d in
@[reassoc] lemma take_comp (f : X ⟶ Y) (hu : u ≫ f = f) (hp : ∀ i ∈ l, p i ≫ f = 0) :
    take u p l ≫ f = f := by
  induction l with
  | nil => rw [take_nil,hu]
  | cons i l ih =>
    rw [take_cons, Category.assoc, Preadditive.sub_comp, hp i List.mem_cons_self, sub_zero,
      Category.id_comp, ih (fun _ hj => hp _ (List.mem_cons_of_mem _ hj))]

@[reassoc] lemma take_idem (hl : ∀ j ∈ l, j ∈ s) :
    take u p l ≫ take u p l = take u p l :=
  comp_take _ (d.take_u hl) (fun _ => d.take_p_zero hl)

end Diagonal

variable [RankCat C] [RankAdd C]

lemma Triangle.rk_cons [DecidableEq ι] (t : Triangle u p v q s i)
    (d : Diagonal u p s) (d' : Diagonal v q (s.erase i)) (hi : i ∈ s)
    (hl : ∀ j ∈ l, j ∈ s.erase i) :
    rk (take u p (i :: l)) = rk (take u p l) - rk (take v q l) := by
  have hl' : ∀ j ∈ l, j ∈ s := fun _ hj => (Finset.mem_erase.mp (hl _ hj)).2
  rw [take_cons, RankAdd.split (d.take_idem hl') (d.square hi) (d.take_p hi hl'),
    d.take_p hi hl']
  obtain ⟨a,b,hu,hv,he,hp⟩ := t
  have ha : take v q l ≫ a = a ≫ take u p l :=
    take_natural _ hu (fun j hj => hp j (hl' _ hj) (Finset.mem_erase.mp (hl _ hj)).1)

  have eq : p i ≫ take u p l = u ≫ b ≫ take v q l ≫ a := by
    rw [ha, ← Category.assoc b, ← Category.assoc u, ← he, d.fix hi, Category.assoc,
      d.u_take]
  have eq' : a ≫ (p i ≫ take u p l) ≫ b = take v q l := by
    rw [eq, Category.assoc u, ← Category.assoc, ← hu, Category.assoc b,
      ← Category.assoc, Category.assoc v, hv, Category.assoc, d'.u_take_assoc]
    conv => lhs; rw [← d'.take_u hl, Category.assoc, hv, d'.take_u hl]
  congr 1
  apply le_antisymm
  · rw [eq]
    exact (rk_comp_le_right ..).trans ((rk_comp_le_right ..).trans (rk_comp_le_left ..))
  · rw [← eq']
    exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

variable [DecidableEq ι] {α : Type*}

/-- Recursive rules computing ranks on configurations `R x s` with
available leaf labels `s`. Dropping leaf `i` gives a smaller configuration;
the total rank scales by factor `m i`. -/
structure Scheme (X : α → C) (u : ∀ x, X x ⟶ X x) (p : ∀ x, ι → (X x ⟶ X x))
    (base : ℝ) (m : ι → ℝ) (R : α → Finset ι → Prop) : Prop where
  bottom {x} : R x ∅ → rk (u x) = base
  diag {x s} : R x s → Diagonal (u x) (p x) s
  step {x s i} : R x s → i ∈ s → ∃ y,
    R y (s.erase i) ∧ rk (u x) = rk (u y) * m i ∧ Triangle (u x) (p x) (u y) (p y) s i

namespace Scheme

variable {X : α → C} {u : ∀ x, X x ⟶ X x} {p : ∀ x, ι → (X x ⟶ X x)}
    {base : ℝ} {m : ι → ℝ} {R : α → Finset ι → Prop} {x : α}

variable (S : Scheme X u p base m R)
include S

omit [RankAdd C] in
lemma rk_total (h : R x s) : rk (u x) = base * ∏ i ∈ s, m i := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using S.bottom h
  | insert i s hi ih =>
    obtain ⟨y, hy, eq, _⟩ := S.step h (Finset.mem_insert_self i s)
    rw [Finset.erase_insert hi] at hy
    rw [eq, ih hy, Finset.prod_insert hi, mul_assoc, mul_comm (m i)]

lemma rk_take (h : R x s) (hl : ∀ i ∈ l, i ∈ s) (hnd : l.Nodup) :
    rk (take (u x) (p x) l) = base * ∏ i ∈ s, (if i ∈ l then m i - 1 else m i) := by
  induction l generalizing x s with
  | nil => simpa using S.rk_total h
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨y, hy, _, t⟩ := S.step h hi
    have hl' : ∀ j ∈ l, j ∈ s := fun _ hj => hl _ (List.mem_cons_of_mem _ hj)
    have hl'' : ∀ j ∈ l, j ∈ s.erase i :=
      fun _ hj => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, hl' _ hj⟩
    rw [t.rk_cons (S.diag h) (S.diag hy) hi hl'', ih h hl' hnd, ih hy hl'' hnd,
      ← mul_sub]
    congr 1
    conv =>
      lhs; lhs
      rw [← Finset.mul_prod_erase _ _ hi, _root_.ite_eq_right hn]
    conv =>
      rhs
      rw [← Finset.mul_prod_erase _ _ hi, _root_.ite_eq_left List.mem_cons_self]
    rw [← sub_one_mul]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

lemma rk_product (h : R x s) (hl : l.toFinset = s) (hnd : l.Nodup) :
    rk (take (u x) (p x) l) = base * ∏ i ∈ s, (m i - 1) := by
  subst s
  rw [S.rk_take h (by simp) hnd]
  congr 1
  exact Finset.prod_congr rfl fun _ hi => _root_.ite_eq_left (List.mem_toFinset.mp hi)

end Scheme
end Ballast
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
