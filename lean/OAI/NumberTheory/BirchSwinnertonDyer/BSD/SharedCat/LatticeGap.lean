module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice

/-!
# Additional directed-gap and finite-operation lemmas for length lattices
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

theorem size_sup_le (x y : X) : size (x ⊔ y) ≤ size x + size y := by
  rw [← size_inf_add_size_sup]
  exact le_add_of_nonneg_left (size_nonneg _)

theorem dirDist_of_le {x y : X} (h : x ≤ y) : dirDist x y = 0 := dirDist_eq_zero.mpr h

@[simp] theorem dirDist_self (x : X) : dirDist x x = 0 := dirDist_of_le le_rfl

@[simp] theorem dirDist_bot (x : X) : dirDist x ⊥ = size x := by simp [dirDist]

@[simp] theorem dirDist_bot_left (x : X) : dirDist ⊥ x = 0 := dirDist_of_le bot_le

@[simp] theorem dirDist_top (x : X) : dirDist x ⊤ = 0 := dirDist_of_le le_top

theorem dirDist_top_left (x : X) :
    dirDist ⊤ x = size (⊤ : X) - size x := by simp [dirDist]

theorem size_inf_add_dirDist (x y : X) : size (x ⊓ y) + dirDist x y = size x := by
  rw [dirDist, add_sub_cancel]

theorem size_add_dirDist (x y : X) : size y + dirDist x y = size (x ⊔ y) := by
  rw [dirDist_eq_size_sup_sub, add_sub_cancel]

theorem size_le_dirDist_add_size (x y : X) : size x ≤ dirDist x y + size y := by
  rw [add_comm, size_add_dirDist]
  exact size_mono le_sup_left

theorem dirDist_eq_dist {x y : X} (h : y ≤ x) : dirDist x y = dist x y := by
  rw [dist_eq_dirDist_add, dirDist_of_le h, add_zero]

theorem dirDist_inf_of_le (y : X) {x z : X} (h : x ≤ z) :
    dirDist x (z ⊓ y) = dirDist x y := by
  rw [dirDist, dirDist, ← inf_assoc, inf_eq_left.mpr h]

theorem dirDist_sup_of_le (x : X) {y z : X} (h : y ≤ z) :
    dirDist (x ⊔ y) z = dirDist x z := by
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, sup_assoc, sup_eq_right.mpr h]

theorem dirDist_add_dirDist {x y z : X} (h : y ≤ x) (k : z ≤ y) :
    dirDist x y + dirDist y z = dirDist x z := by
  rw [dirDist, dirDist, dirDist, inf_eq_right.mpr h, inf_eq_right.mpr k,
      inf_eq_right.mpr (k.trans h), sub_add_sub_cancel]

theorem dirDist_inf (x y z : X) :
    dirDist x (y ⊓ z) = dirDist x y + dirDist (x ⊓ y) z := by
  rw [dirDist, dirDist, dirDist, sub_add_sub_cancel, inf_assoc]

theorem dirDist_sup (x y z : X) :
    dirDist (x ⊔ y) z = dirDist y z + dirDist x (z ⊔ y) := by
  rw [dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub,
      sup_assoc, sup_comm y z, add_comm, sub_add_sub_cancel]

theorem dirDist_inf_le (x y z t : X) :
    dirDist (x ⊓ y) (z ⊓ t) ≤ dirDist x z + dirDist y t :=
  (dirDist_triangle _ (z ⊓ y) _).trans
    (add_le_add (dirDist_inf_right_le ..) (dirDist_inf_left_le ..))

theorem dirDist_sup_le (x y z t : X) :
    dirDist (x ⊔ y) (z ⊔ t) ≤ dirDist x z + dirDist y t :=
  (dirDist_triangle _ (z ⊔ y) _).trans
    (add_le_add (dirDist_sup_right_le ..) (dirDist_sup_left_le ..))

variable {ι : Type*}

theorem size_finset_sup_le (s : Finset ι) (f : ι → X) :
    size (s.sup f) ≤ ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sup_insert, Finset.sum_insert h]
      exact (size_sup_le ..).trans (add_le_add le_rfl ih)

theorem dirDist_finset_sup_le (s : Finset ι) (f g : ι → X) :
    dirDist (s.sup f) (s.sup g) ≤ ∑ i ∈ s, dirDist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert h]
      exact (dirDist_sup_le ..).trans (add_le_add le_rfl ih)

theorem dist_finset_sup_le (s : Finset ι) (f g : ι → X) :
    dist (s.sup f) (s.sup g) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert h]
      exact (dist_sup_le_add ..).trans (add_le_add le_rfl ih)

theorem dirDist_finset_inf_le (s : Finset ι) (f g : ι → X) :
    dirDist (s.inf f) (s.inf g) ≤ ∑ i ∈ s, dirDist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert h]
      exact (dirDist_inf_le ..).trans (add_le_add le_rfl ih)

theorem dist_finset_inf_le (s : Finset ι) (f g : ι → X) :
    dist (s.inf f) (s.inf g) ≤ ∑ i ∈ s, dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
      rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert h]
      exact (dist_inf_le_add ..).trans (add_le_add le_rfl ih)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
