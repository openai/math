module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftBasic
import Mathlib.Tactic.Linarith

/-!
# Shift and gap order calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set Filter Topology

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X} {r s t : ℝ}


lemma monotone_shift (t : ℝ) : Monotone (shift t : X → X) := fun _ _ => shift_mono le_rfl

lemma monotone_shift_left (x : X) : Monotone fun t => shift t x :=
  fun _ _ h => shift_mono h le_rfl

lemma le_shift_self (ht : 0 ≤ t) (x : X) : x ≤ shift t x := by
  simpa using monotone_shift_left x ht

lemma shift_le_self (ht : t ≤ 0) (x : X) : shift t x ≤ x := by
  simpa using monotone_shift_left x ht

@[simp] lemma shift_le_shift_iff : shift t x ≤ shift t y ↔ x ≤ y :=
  ⟨fun h => by simpa using monotone_shift (-t) h, fun h => monotone_shift _ h⟩

lemma shift_le_iff : shift t x ≤ y ↔ x ≤ shift (-t) y := by
  rw [← shift_le_shift_iff (t := -t)]
  simp

lemma le_shift_iff : x ≤ shift t y ↔ shift (-t) x ≤ y := by rw [shift_le_iff, neg_neg]

def shiftIso (t : ℝ) : X ≃o X where
  toFun := shift t
  invFun := shift (-t)
  left_inv _ := by simp
  right_inv _ := by simp
  map_rel_iff' := shift_le_shift_iff

@[simp] lemma shift_sup (t : ℝ) (x y : X) : shift t (x ⊔ y) = shift t x ⊔ shift t y :=
  (shiftIso t).map_sup ..

@[simp] lemma shift_inf (t : ℝ) (x y : X) : shift t (x ⊓ y) = shift t x ⊓ shift t y :=
  (shiftIso t).map_inf ..

@[simp] lemma shift_eq_shift_iff : shift t x = shift t y ↔ x = y :=
  (shiftIso t).injective.eq_iff

lemma gap_inf (x y : X) : gap x y = vol x - vol (x ⊓ y) := by
  unfold gap; linarith only [vol_modular x y]

lemma gap_nonneg (x y : X) : 0 ≤ gap x y :=
  sub_nonneg.mpr (vol_mono le_sup_right)

lemma gap_of_le (h : x ≤ y) : gap x y = 0 := by simp [gap, h]
lemma gap_of_ge (h : y ≤ x) : gap x y = vol x - vol y := by simp [gap, h]

@[simp] lemma gap_self (x : X) : gap x x = 0 := gap_of_le le_rfl

@[simp] lemma gap_sup_left (x y : X) : gap (x ⊔ y) y = gap x y := by
  simp [gap]

@[simp] lemma gap_inf_right (x y : X) : gap x (x ⊓ y) = gap x y := by
  simp [gap_inf]

lemma gap_sub_gap (x y : X) : gap x y - gap y x = vol x - vol y := by
  rw [gap, gap, sup_comm y]; ring

lemma gap_mono (hx : x ≤ z) (hy : w ≤ y) : gap x y ≤ gap z w := calc
  _ ≤ gap z y := sub_le_sub_right (vol_mono (sup_le_sup_right hx y)) _
  _ ≤ _ := by rw [gap_inf, gap_inf]; exact sub_le_sub_left (vol_mono (inf_le_inf_left z hy)) _

lemma gap_triangle (x y z : X) : gap x z ≤ gap x y + gap y z := by
  calc
    _ ≤ gap (x ⊔ y) z := gap_mono le_sup_left le_rfl
    _ ≤ _ := by
      rw [gap_inf, gap, gap_inf]
      linarith only [vol_mono (inf_le_inf_right z (le_sup_right (a := x) (b := y)))]

lemma gap_sort (x y z w : X) :
    gap (x ⊓ y) (z ⊓ w) + gap (x ⊔ y) (z ⊔ w) ≤ gap x z + gap y w := by
  have h : (x ⊓ y) ⊔ (z ⊓ w) ≤ (x ⊔ z) ⊓ (y ⊔ w) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  have e : (x ⊔ y) ⊔ (z ⊔ w) = (x ⊔ z) ⊔ (y ⊔ w) := by ac_rfl
  unfold gap; rw [e]
  linarith only [vol_modular z w, vol_modular (x ⊔ z) (y ⊔ w), vol_mono h]

lemma gap_rect (hx : x ≤ z) (hy : y ≤ w) :
    gap x y + gap z w ≤ gap x w + gap z y := by
  simpa [hx, hy] using gap_sort x z w y

lemma gap_sup_le (x y z : X) : gap (x ⊔ z) (y ⊔ z) ≤ gap x y := by
  simpa using (le_add_of_nonneg_left (gap_nonneg _ _)).trans (gap_sort x z y z)

lemma gap_inf_le (x y z : X) : gap (x ⊓ z) (y ⊓ z) ≤ gap x y := by
  simpa using (le_add_of_nonneg_right (gap_nonneg _ _)).trans (gap_sort x z y z)

lemma gap_sort_corner (hx : x ≤ z) (hy : y ≤ w) :
    gap (x ⊔ y) (z ⊓ w) = gap x w + gap y z := by
  have h : x ⊔ (z ⊓ w) ≤ z := sup_le hx inf_le_left
  calc
    _ = gap x (z ⊓ w) + gap y (x ⊔ (z ⊓ w)) := by
      unfold gap; rw [sup_comm x y, sup_assoc]; ring
    _ = _ := by
      simp only [gap_inf, ← inf_assoc, inf_eq_left.mpr hx]
      rw [show y ⊓ (x ⊔ (z ⊓ w)) = y ⊓ z from le_antisymm
        (inf_le_inf le_rfl h)
        (le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans hy)).trans le_sup_right))]

@[simp] lemma gap_shift_shift (t : ℝ) (x y : X) :
    gap (shift t x) (shift t y) = gap x y := by
  simp only [gap, ← shift_sup, vol_shift, add_sub_add_right_eq_sub]

lemma gap_shift_left (t : ℝ) (x y : X) : gap (shift t x) y = gap x (shift (-t) y) := by
  rw [← gap_shift_shift (-t)]
  simp

lemma gap_shift_right_aux (x y : X) (hst : s ≤ t) :
    0 ≤ gap y (shift s x) - gap y (shift t x) ∧
      gap y (shift s x) - gap y (shift t x) ≤ (t-s)*mass X := by
  have h := monotone_shift_left x hst
  refine ⟨sub_nonneg.mpr (gap_mono le_rfl h), ?_⟩
  have hz := gap_triangle y (shift t x) (shift s x)
  rw [gap_of_ge h, vol_shift, vol_shift] at hz
  linarith only [hz]

lemma gap_shift_decr (x y : X) {s t d : ℝ} (hst : s ≤ t) (hd : 0 ≤ d) :
    gap y (shift t x) - gap y (shift (t+d) x) ≤
      gap y (shift s x) - gap y (shift (s+d) x) := by
  have h := gap_rect (shift_le_self (neg_nonpos.mpr hd) y) (monotone_shift_left x hst)
  rw [gap_shift_left, gap_shift_left] at h
  simp only [neg_neg, shift_shift, add_comm d] at h
  linarith only [h]

open OrderDual

instance : Shifted Xᵒᵈ where
  mass := mass X
  mass_nonneg := mass_nonneg
  vol x := -vol (ofDual x)
  shift t x := toDual (shift (-t) (ofDual x))
  vol_mono _ _ h := neg_le_neg (vol_mono h)
  vol_modular x y := by simp; linarith only [vol_modular (ofDual x) (ofDual y)]
  shift_zero x := by simp
  shift_shift s t x := by simp [add_comm]
  vol_shift t x := by simp; ring
  shift_mono h k := shift_mono (neg_le_neg h) k

@[simp] lemma mass_dual : mass Xᵒᵈ = mass X := rfl

@[simp] lemma vol_toDual (x : X) : vol (toDual x) = -vol x := rfl

@[simp] lemma shift_toDual (t : ℝ) (x : X) : shift t (toDual x) = toDual (shift (-t) x) := rfl

@[simp] lemma gap_toDual (x y : X) : gap (toDual x) (toDual y) = gap y x := by
  rw [gap_inf y, inf_comm, gap]
  change -vol (x ⊓ y) - -vol y = _
  ring

instance [Zero X] [Based X] : Based Xᵒᵈ where
  vol_zero := by change -vol (0 : X) = 0; simp


lemma crop_bounds (x y : X) (ht : 0 ≤ t) :
    shift (-t) x ≤ crop x t y ∧ crop x t y ≤ shift t x :=
  ⟨le_inf le_sup_right (shift_mono (neg_le_self ht) le_rfl), inf_le_right⟩

lemma crop_self (x : X) (ht : 0 ≤ t) : crop x t x = x := by
  simp [crop, le_shift_self ht, shift_le_self (neg_nonpos.mpr ht)]

namespace Bound

@[refl] lemma refl (x : X) : Bound x x := ⟨0, le_rfl, by simp⟩

@[symm] lemma symm (h : Bound x y) : Bound y x := by
  obtain ⟨r,r0,h,k⟩ := h
  exact ⟨r,r0,le_shift_iff.mp k, le_shift_iff.mpr h⟩

@[trans] lemma trans (h : Bound x y) (k : Bound y z) : Bound x z := by
  obtain ⟨r,r0,h,h'⟩ := h
  obtain ⟨s,s0,k,k'⟩ := k
  refine ⟨s+r, add_nonneg s0 r0, ?_, ?_⟩
  · simpa [add_comm] using (monotone_shift (-s) h).trans k
  · simpa using k'.trans (monotone_shift s h')

lemma eventually (h : Bound x y) :
    ∀ᶠ t : ℝ in atTop, shift (-t) x ≤ y ∧ y ≤ shift t x := by
  obtain ⟨r,-,l,u⟩ := h
  filter_upwards [eventually_ge_atTop r] with t ht
  exact ⟨(monotone_shift_left x (neg_le_neg ht)).trans l,
    u.trans (monotone_shift_left x ht)⟩


lemma crop_eventually (h : Bound x y) : ∀ᶠ t : ℝ in atTop, crop x t y = y := by
  filter_upwards [h.eventually] with t ht
  simp [crop, ht]

lemma of_window {a b : ℝ} (ha : shift a x ≤ y) (hb : y ≤ shift b x) : Bound x y := by
  obtain ⟨r,hr,ra,rb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (-a)).and (eventually_ge_atTop b))).exists
  exact ⟨r,hr,(monotone_shift_left x (neg_le.mp ra)).trans ha,
    hb.trans (monotone_shift_left x rb)⟩

lemma of_between (h : Bound w x) (k : Bound w z) (l : x ≤ y) (u : y ≤ z) : Bound w y := by
  obtain ⟨r,-,h,-⟩ := h
  obtain ⟨s,-,-,k⟩ := k
  exact of_window (h.trans l) (u.trans k)

lemma sup_pair (h : Bound x y) (k : Bound z w) : Bound (x ⊔ z) (y ⊔ w) := by
  obtain ⟨r,r0,⟨hl,hu⟩,⟨kl,ku⟩⟩ :=
    ((eventually_ge_atTop 0).and (h.eventually.and k.eventually)).exists
  refine ⟨r,r0,?_,?_⟩ <;> rw [shift_sup]
  · exact sup_le_sup hl kl
  · exact sup_le_sup hu ku

lemma inf_pair (h : Bound x y) (k : Bound z w) : Bound (x ⊓ z) (y ⊓ w) := by
  obtain ⟨r,r0,⟨hl,hu⟩,⟨kl,ku⟩⟩ :=
    ((eventually_ge_atTop 0).and (h.eventually.and k.eventually)).exists
  refine ⟨r,r0,?_,?_⟩ <;> rw [shift_inf]
  · exact inf_le_inf hl kl
  · exact inf_le_inf hu ku

lemma sup (h : Bound x y) (k : Bound x z) : Bound x (y ⊔ z) := by
  simpa using h.sup_pair k

lemma inf (h : Bound x y) (k : Bound x z) : Bound x (y ⊓ z) := by
  simpa using h.inf_pair k

lemma map {Y : Type*} [Lattice Y] [Shifted Y] (f : X → Y) (mf : Monotone f)
    (sf : ∀ t x, f (shift t x) = shift t (f x)) (h : Bound x y) : Bound (f x) (f y) := by
  obtain ⟨r,hr,l,u⟩ := h
  refine ⟨r,hr,?_,?_⟩ <;> rw [← sf]
  · exact mf l
  · exact mf u

end Bound

lemma bound_shift (x : X) (t : ℝ) : Bound x (shift t x) :=
  Bound.of_window le_rfl le_rfl

lemma Bound.shift (h : Bound x y) (t : ℝ) : Bound x (shift t y) :=
  h.trans (bound_shift y t)

lemma bound_crop (x y : X) (t : ℝ) : Bound x (crop x t y) := by
  refine Bound.of_window (a := min t (-t)) ?_ inf_le_right
  exact le_inf ((monotone_shift_left x (min_le_right ..)).trans le_sup_right)
    (monotone_shift_left x (min_le_left ..))

@[simp] lemma bound_toDual_iff : Bound (toDual x) (toDual y) ↔ Bound x y := by
  simp [Bound, and_comm]


lemma bound_ind [MetricSpace X] [Zero X] (hx : IsInd x) : Bound (0 : X) x :=
  Bound.of_window (a := 0) (by simpa using hx.nonneg) hx.le

lemma crop_of_bounds (l : shift (-t) x ≤ y) (u : y ≤ shift t x) : crop x t y = y := by
  simp [crop,l,u]

lemma crop_mono (t : ℝ) (h : x ≤ z) (k : y ≤ w) : crop x t y ≤ crop z t w :=
  inf_le_inf (sup_le_sup k (monotone_shift _ h)) (monotone_shift _ h)

lemma crop_shift (s t : ℝ) (x y : X) :
    crop (shift s x) t (shift s y) = shift s (crop x t y) := by
  simp [crop, add_comm]

lemma crop_map {Y : Type*} [Lattice Y] [Shifted Y] (f : X → Y)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (sh : ∀ t x, f (shift t x) = shift t (f x)) (x : X) (t : ℝ) (y : X) :
    f (crop x t y) = crop (f x) t (f y) := by
  simp only [crop, sup, inf, sh]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
