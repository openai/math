module

public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

namespace Val

variable {L : Type*} [Lattice L] (v : Val L)

def d1 (x y : L) : ℝ := v.gap x y + v.gap y x

lemma gap_eq (x y : L) : v.gap x y = v x - v (x ⊓ y) := rfl

lemma gap_eq_sup (x y : L) : v.gap x y = v (x ⊔ y) - v y := by
  linarith [v.gap_eq x y, v.add x y]

lemma gap_nonneg (x y : L) : 0 ≤ v.gap x y :=
  sub_nonneg.mpr (v.mono inf_le_left)

lemma gap_of_le {x y : L} (h : x ≤ y) : v.gap x y = 0 := by
  rw [gap_eq, inf_eq_left.mpr h, sub_self]

lemma gap_of_ge {x y : L} (h : y ≤ x) : v.gap x y = v x - v y := by
  rw [gap_eq, inf_eq_right.mpr h]

@[simp] lemma gap_self (x : L) : v.gap x x = 0 := v.gap_of_le le_rfl

lemma gap_sub_rev (x y : L) : v.gap x y - v.gap y x = v x - v y := by
  rw [gap_eq, gap_eq, inf_comm]
  ring

lemma sub_le_gap (x y : L) : v x - v y ≤ v.gap x y := by
  rw [← v.gap_sub_rev]
  exact sub_le_self _ (v.gap_nonneg ..)

@[simp] lemma gap_inf (x y : L) : v.gap x (x ⊓ y) = v.gap x y :=
  v.gap_of_ge inf_le_left

@[simp] lemma gap_inf' (x y : L) : v.gap x (y ⊓ x) = v.gap x y := by
  rw [inf_comm, gap_inf]

@[simp] lemma gap_sup (x y : L) : v.gap (x ⊔ y) y = v.gap x y := by
  rw [gap_of_ge _ le_sup_right, gap_eq_sup]

@[simp] lemma gap_sup' (x y : L) : v.gap (y ⊔ x) y = v.gap x y := by
  rw [sup_comm, gap_sup]

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : v.gap x z ≤ v.gap y z := by
  rw [gap_eq_sup, gap_eq_sup]
  exact sub_le_sub (v.mono (sup_le_sup h le_rfl)) le_rfl

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : v.gap x z ≤ v.gap x y :=
  sub_le_sub le_rfl (v.mono (inf_le_inf_left x h))

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : v.gap x z ≤ v.gap y w :=
  (v.gap_mono_left hx z).trans (v.gap_anti_right y hz)

lemma gap_triangle (x y z : L) : v.gap x z ≤ v.gap x y + v.gap y z := by
  calc
    _ ≤ v.gap x (x ⊓ y ⊓ z) := v.gap_anti_right _ inf_le_right
    _ = v.gap x y + v.gap (x ⊓ y) z := by
      rw [gap_of_ge _ (inf_le_left.trans inf_le_left), gap_eq, gap_eq]
      ring
    _ ≤ _ := add_le_add le_rfl (v.gap_mono_left inf_le_right _)

lemma gap_sort (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) + v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w := by
  calc
    _ ≤ v.gap (x ⊓ y) ((x ⊓ z) ⊓ (y ⊓ w)) + v.gap (x ⊔ y) ((x ⊓ z) ⊔ (y ⊓ w)) :=
      add_le_add (v.gap_anti_right _ (inf_le_inf inf_le_right inf_le_right))
        (v.gap_anti_right _ (sup_le_sup inf_le_right inf_le_right))
    _ = _ := by
      rw [gap_of_ge _ (inf_le_inf inf_le_left inf_le_left),
        gap_of_ge _ (sup_le_sup inf_le_left inf_le_left), gap_eq, gap_eq]
      linarith [v.add x y, v.add (x ⊓ z) (y ⊓ w)]

lemma gap_inf_le (x y z w : L) :
    v.gap (x ⊓ y) (z ⊓ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_right (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma gap_sup_le (x y z w : L) :
    v.gap (x ⊔ y) (z ⊔ w) ≤ v.gap x z + v.gap y w :=
  (le_add_of_nonneg_left (v.gap_nonneg ..)).trans (v.gap_sort ..)

lemma d1_eq (x y : L) : v.d1 x y = v.gap x y + v.gap y x := rfl

lemma d1_eq_sub (x y : L) : v.d1 x y = v (x ⊔ y) - v (x ⊓ y) := by
  rw [d1_eq, gap_eq_sup, gap_eq, inf_comm]
  ring

lemma d1_nonneg (x y : L) : 0 ≤ v.d1 x y :=
  add_nonneg (v.gap_nonneg ..) (v.gap_nonneg ..)

lemma d1_comm (x y : L) : v.d1 x y = v.d1 y x := add_comm ..

@[simp] lemma d1_self (x : L) : v.d1 x x = 0 := by simp [d1]

lemma d1_of_le {x y : L} (h : x ≤ y) : v.d1 x y = v y - v x := by
  rw [d1_eq, v.gap_of_le h, zero_add, v.gap_of_ge h]

lemma d1_of_ge {x y : L} (h : y ≤ x) : v.d1 x y = v x - v y :=
  (v.d1_comm ..).trans (v.d1_of_le h)

lemma gap_le_d1 (x y : L) : v.gap x y ≤ v.d1 x y :=
  le_add_of_nonneg_right (v.gap_nonneg ..)

lemma abs_sub_le_d1 (x y : L) : |v x - v y| ≤ v.d1 x y :=
  abs_sub_le_iff.mpr ⟨(v.sub_le_gap ..).trans (v.gap_le_d1 ..), by
    rw [d1_comm]
    exact (v.sub_le_gap ..).trans (v.gap_le_d1 ..)⟩

lemma d1_triangle (x y z : L) : v.d1 x z ≤ v.d1 x y + v.d1 y z := by
  unfold d1
  linarith [v.gap_triangle x y z, v.gap_triangle z y x]

lemma d1_sort (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) + v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w := by
  unfold d1
  linarith [v.gap_sort x y z w, v.gap_sort z w x y]

lemma d1_inf_le (x y z w : L) :
    v.d1 (x ⊓ y) (z ⊓ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_right (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma d1_sup_le (x y z w : L) :
    v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w :=
  (le_add_of_nonneg_left (v.d1_nonneg ..)).trans (v.d1_sort ..)

lemma gap_inf_right_le (x y z : L) :
    v.gap (x ⊓ z) (y ⊓ z) ≤ v.gap x y := by
  simpa using v.gap_inf_le x z y z

lemma gap_inf_left_le (x y z : L) :
    v.gap (x ⊓ y) (x ⊓ z) ≤ v.gap y z := by
  simpa using v.gap_inf_le x y x z

lemma gap_sup_right_le (x y z : L) :
    v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  simpa using v.gap_sup_le x z y z

lemma gap_sup_left_le (x y z : L) :
    v.gap (x ⊔ y) (x ⊔ z) ≤ v.gap y z := by
  simpa using v.gap_sup_le x y x z

lemma d1_inf_right_le (x y z : L) :
    v.d1 (x ⊓ z) (y ⊓ z) ≤ v.d1 x y := by
  simpa using v.d1_inf_le x z y z

lemma d1_inf_left_le (x y z : L) :
    v.d1 (x ⊓ y) (x ⊓ z) ≤ v.d1 y z := by
  simpa using v.d1_inf_le x y x z

lemma d1_sup_right_le (x y z : L) :
    v.d1 (x ⊔ z) (y ⊔ z) ≤ v.d1 x y := by
  simpa using v.d1_sup_le x z y z

lemma d1_sup_left_le (x y z : L) :
    v.d1 (x ⊔ y) (x ⊔ z) ≤ v.d1 y z := by
  simpa using v.d1_sup_le x y x z

end Val

variable {L : Type*} [ValLat L]

lemma gap_eq (x y : L) : gap x y = len x - len (x ⊓ y) :=
  (lenVal L).gap_eq x y

lemma gap_eq_sup (x y : L) : gap x y = len (x ⊔ y) - len y :=
  (lenVal L).gap_eq_sup x y

lemma gap_nonneg (x y : L) : 0 ≤ gap x y :=
  (lenVal L).gap_nonneg x y

lemma gap_of_le {x y : L} (h : x ≤ y) : gap x y = 0 :=
  (lenVal L).gap_of_le h

lemma gap_of_ge {x y : L} (h : y ≤ x) : gap x y = len x - len y :=
  (lenVal L).gap_of_ge h

@[simp] lemma gap_self (x : L) : gap x x = 0 :=
  (lenVal L).gap_self x

lemma gap_sub_rev (x y : L) : gap x y - gap y x = len x - len y :=
  (lenVal L).gap_sub_rev x y

lemma sub_le_gap (x y : L) : len x - len y ≤ gap x y :=
  (lenVal L).sub_le_gap x y

@[simp] lemma gap_inf (x y : L) : gap x (x ⊓ y) = gap x y :=
  (lenVal L).gap_inf x y

@[simp] lemma gap_inf' (x y : L) : gap x (y ⊓ x) = gap x y :=
  (lenVal L).gap_inf' x y

@[simp] lemma gap_sup (x y : L) : gap (x ⊔ y) y = gap x y :=
  (lenVal L).gap_sup x y

@[simp] lemma gap_sup' (x y : L) : gap (y ⊔ x) y = gap x y :=
  (lenVal L).gap_sup' x y

lemma gap_mono_left {x y : L} (h : x ≤ y) (z : L) : gap x z ≤ gap y z :=
  (lenVal L).gap_mono_left h z

lemma gap_anti_right (x : L) {y z : L} (h : y ≤ z) : gap x z ≤ gap x y :=
  (lenVal L).gap_anti_right x h

lemma gap_mono {x y z w : L} (hx : x ≤ y) (hz : w ≤ z) : gap x z ≤ gap y w :=
  (lenVal L).gap_mono hx hz

lemma gap_triangle (x y z : L) : gap x z ≤ gap x y + gap y z :=
  (lenVal L).gap_triangle x y z

lemma gap_sort (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) + gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sort x y z w

lemma gap_inf_le (x y z w : L) :
    gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_inf_le x y z w

lemma gap_sup_le (x y z w : L) :
    gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w :=
  (lenVal L).gap_sup_le x y z w

lemma d1_eq (x y : L) : d1 x y = gap x y + gap y x :=
  (lenVal L).d1_eq x y

lemma d1_eq_sub (x y : L) : d1 x y = len (x ⊔ y) - len (x ⊓ y) :=
  (lenVal L).d1_eq_sub x y

lemma d1_nonneg (x y : L) : 0 ≤ d1 x y :=
  (lenVal L).d1_nonneg x y

lemma d1_comm (x y : L) : d1 x y = d1 y x :=
  (lenVal L).d1_comm x y

@[simp] lemma d1_self (x : L) : d1 x x = 0 :=
  (lenVal L).d1_self x

lemma d1_of_le {x y : L} (h : x ≤ y) : d1 x y = len y - len x :=
  (lenVal L).d1_of_le h

lemma d1_of_ge {x y : L} (h : y ≤ x) : d1 x y = len x - len y :=
  (lenVal L).d1_of_ge h

lemma gap_le_d1 (x y : L) : gap x y ≤ d1 x y :=
  (lenVal L).gap_le_d1 x y

lemma abs_sub_le_d1 (x y : L) : |len x - len y| ≤ d1 x y :=
  (lenVal L).abs_sub_le_d1 x y

lemma d1_triangle (x y z : L) : d1 x z ≤ d1 x y + d1 y z :=
  (lenVal L).d1_triangle x y z

lemma d1_sort (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) + d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sort x y z w

lemma d1_inf_le (x y z w : L) :
    d1 (x ⊓ y) (z ⊓ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_inf_le x y z w

lemma d1_sup_le (x y z w : L) :
    d1 (x ⊔ y) (z ⊔ w) ≤ d1 x z + d1 y w :=
  (lenVal L).d1_sup_le x y z w

lemma gap_inf_right_le (x y z : L) :
    gap (x ⊓ z) (y ⊓ z) ≤ gap x y :=
  (lenVal L).gap_inf_right_le x y z

lemma gap_inf_left_le (x y z : L) :
    gap (x ⊓ y) (x ⊓ z) ≤ gap y z :=
  (lenVal L).gap_inf_left_le x y z

lemma gap_sup_right_le (x y z : L) :
    gap (x ⊔ z) (y ⊔ z) ≤ gap x y :=
  (lenVal L).gap_sup_right_le x y z

lemma gap_sup_left_le (x y z : L) :
    gap (x ⊔ y) (x ⊔ z) ≤ gap y z :=
  (lenVal L).gap_sup_left_le x y z

lemma d1_inf_right_le (x y z : L) :
    d1 (x ⊓ z) (y ⊓ z) ≤ d1 x y :=
  (lenVal L).d1_inf_right_le x y z

lemma d1_inf_left_le (x y z : L) :
    d1 (x ⊓ y) (x ⊓ z) ≤ d1 y z :=
  (lenVal L).d1_inf_left_le x y z

lemma d1_sup_right_le (x y z : L) :
    d1 (x ⊔ z) (y ⊔ z) ≤ d1 x y :=
  (lenVal L).d1_sup_right_le x y z

lemma d1_sup_left_le (x y z : L) :
    d1 (x ⊔ y) (x ⊔ z) ≤ d1 y z :=
  (lenVal L).d1_sup_left_le x y z

@[simp] lemma eval_lenVal (x : L) : lenVal L x = len x := rfl
@[simp] lemma gap_lenVal (x y : L) : (lenVal L).gap x y = gap x y := rfl
@[simp] lemma d1_lenVal (x y : L) : (lenVal L).d1 x y = d1 x y := rfl

variable [Strict L] {x y : L}

lemma eq_of_len {x y : L} (h : x ≤ y) (h' : len y ≤ len x) : x = y := by
  by_contra ne
  exact (strictMono_len (lt_of_le_of_ne h ne)).not_ge h'

lemma eq_of_len_eq (h : x ≤ y) (h' : len x = len y) : x = y :=
  eq_of_len h h'.ge

@[simp] lemma gap_eq_zero : gap x y = 0 ↔ x ≤ y :=
  ⟨fun h => inf_eq_left.mp (eq_of_len_eq inf_le_left (sub_eq_zero.mp h).symm), gap_of_le⟩

lemma le_of_gap (h : gap x y ≤ 0) : x ≤ y :=
  gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

@[simp] lemma d1_eq_zero : d1 x y = 0 ↔ x = y := by
  rw [d1_eq, add_eq_zero_iff_of_nonneg (gap_nonneg ..) (gap_nonneg ..),
    gap_eq_zero, gap_eq_zero]
  exact le_antisymm_iff.symm

instance (priority := low) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    refine (eq_of_len (sup_le (le_inf le_sup_left h)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
    have : gap (x ⊓ z) (y ⊓ z) = gap x y := by
      rw [inf_eq_left.mpr h, gap_eq, gap_eq,
        ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)]
    have hgap : gap ((x ⊔ y) ⊓ z) (y ⊓ z) ≤ gap x (y ⊓ z) := calc
      _ ≤ gap (x ⊔ y) y := gap_inf_right_le ..
      _ = _ := by rw [gap_sup, ← this, inf_eq_left.mpr h]
    rw [gap_of_ge (inf_le_inf_right _ le_sup_right), gap_eq_sup] at hgap
    exact sub_le_sub_iff_right _ |>.mp hgap

end OAI.NumberTheory.HeckeWeil.AR
