module

public import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Scalar translations, bounds and clipping

Basic API for `Axis`, `ShiftLat`, `Capped`, `clip`. No metric or strictness
required. The last few lemmas use modularity of the lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section
variable {X : Type*} [Axis X]

@[simp] lemma shift_zero_eq (x : X) : shift x 0 = x := shift_zero x
@[simp] lemma len_zero_eq : len (0 : X) = 0 := len_zero
@[simp] lemma anchor_zero : anchor 0 = (0 : X) := shift_zero _

lemma shift_origin (t : ℝ) : shift (0 : X) t = anchor t := rfl

lemma shift_add (x : X) (s t : ℝ) : shift x (s + t) = shift (shift x s) t :=
  (shift_shift ..).symm

lemma shift_anchor (s t : ℝ) : shift (anchor s : X) t = anchor (s + t) := shift_shift ..

@[simp] lemma len_anchor (t : ℝ) : len (anchor t : X) = rate X * t := by
  rw [anchor, len_shift, len_zero, zero_add]

@[simp] lemma shift_neg_shift (x : X) (s : ℝ) : shift (shift x (-s)) s = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] lemma shift_shift_neg (x : X) (s : ℝ) : shift (shift x s) (-s) = x := by
  rw [shift_shift, add_neg_cancel, shift_zero]

lemma shift_right_comm (x : X) (s t : ℝ) : shift (shift x s) t = shift (shift x t) s := by
  rw [shift_shift, shift_shift, add_comm]

end

variable {X : Type*} [ShiftLat X] {x y : X} {s t a b : ℝ}

@[simp] lemma shift_le_shift_iff : shift x s ≤ shift y s ↔ x ≤ y :=
  ⟨fun h => by simpa using shift_mono (-s) h, fun h => shift_mono s h⟩

lemma shift_le_shift (h : x ≤ y) (hs : s ≤ t) : shift x s ≤ shift y t :=
  (shift_mono s h).trans (monotone_shift _ hs)

lemma shift_le_iff : shift x s ≤ y ↔ x ≤ shift y (-s) := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

lemma le_shift_iff : x ≤ shift y s ↔ shift x (-s) ≤ y := by
  rw [← shift_le_shift_iff (s := -s), shift_shift_neg]

def shiftIso (s : ℝ) : X ≃o X where
  toFun x := shift x s
  invFun x := shift x (-s)
  left_inv _ := shift_shift_neg ..
  right_inv _ := shift_neg_shift ..
  map_rel_iff' := shift_le_shift_iff

@[simp] lemma shiftIso_apply (s : ℝ) (x : X) : shiftIso s x = shift x s := rfl
@[simp] lemma shiftIso_symm_apply (s : ℝ) (x : X) :
    (shiftIso s).symm x = shift x (-s) := rfl

lemma shift_inf (x y : X) (s : ℝ) : shift (x ⊓ y) s = shift x s ⊓ shift y s :=
  (shiftIso s).map_inf x y

lemma shift_sup (x y : X) (s : ℝ) : shift (x ⊔ y) s = shift x s ⊔ shift y s :=
  (shiftIso s).map_sup x y

lemma anchor_mono : Monotone (anchor : ℝ → X) := monotone_shift _

lemma le_shift (x : X) (hs : 0 ≤ s) : x ≤ shift x s := by
  simpa using monotone_shift x hs

lemma shift_le (x : X) (hs : s ≤ 0) : shift x s ≤ x := by
  simpa using monotone_shift x hs

lemma anchor_nonneg (hs : 0 ≤ s) : (0 : X) ≤ anchor s := le_shift _ hs
lemma anchor_nonpos (hs : s ≤ 0) : (anchor s : X) ≤ 0 := shift_le _ hs

@[simp] lemma gap_shift (x y : X) (s : ℝ) :
    gap (shift x s) (shift y s) = gap x y := by
  rw [gap_eq, ← shift_inf, len_shift, len_shift, add_sub_add_right_eq_sub, gap_eq]

@[simp] lemma d1_shift (x y : X) (s : ℝ) :
    d1 (shift x s) (shift y s) = d1 x y := by simp [d1]

lemma gap_shift_left (x y : X) (s : ℝ) :
    gap (shift x s) y = gap x (shift y (-s)) := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma gap_shift_right (x y : X) (s : ℝ) :
    gap x (shift y s) = gap (shift x (-s)) y := by
  rw [← gap_shift _ _ (-s), shift_shift_neg]

lemma d1_shift_self (x : X) (s t : ℝ) :
    d1 (shift x s) (shift x t) = rate X * |s - t| := by
  rcases le_total s t with h | h
  · rw [d1_of_le (monotone_shift x h), len_shift, len_shift,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [d1_of_ge (monotone_shift x h), len_shift, len_shift,
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma InCap.capped (h : InCap a b x) : Capped x := ⟨a, b, h⟩

lemma InCap.mono (h : InCap a b x) (hs : s ≤ a) (ht : b ≤ t) : InCap s t x :=
  ⟨(anchor_mono hs).trans h.1, h.2.trans (anchor_mono ht)⟩

lemma InCap.inf (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

lemma InCap.sup (hx : InCap a b x) (hy : InCap a b y) : InCap a b (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

lemma InCap.shift (hx : InCap a b x) (s : ℝ) : InCap (a + s) (b + s) (shift x s) := by
  unfold InCap
  rw [← shift_anchor, ← shift_anchor, shift_le_shift_iff, shift_le_shift_iff]
  exact hx

@[simp] lemma capped_anchor (s : ℝ) : Capped (anchor s : X) := ⟨_, _, le_rfl, le_rfl⟩

@[simp] lemma capped_zero : Capped (0 : X) := by simpa using capped_anchor (X := X) 0

lemma Capped.cap (hx : Capped x) : ∃ a b, InCap a b x := hx

lemma Capped.of_between {z : X} (hx : Capped x) (hz : Capped z) (h : x ≤ y) (h' : y ≤ z) :
    Capped y := by
  obtain ⟨a, _, h₁, _⟩ := hx
  obtain ⟨_, b, _, h₂⟩ := hz
  exact ⟨a, b, h₁.trans h, h'.trans h₂⟩

open Filter in
lemma Capped.eventually (hx : Capped x) : ∀ᶠ t in atTop, InCap (-t) t x := by
  obtain ⟨a, b, h⟩ := hx.cap
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with t ht ht'
  exact h.mono (neg_le.mp ht) ht'

open Filter in
lemma Capped.common (hx : Capped x) (hy : Capped y) :
    ∃ t : ℝ, 0 < t ∧ InCap (-t) t x ∧ InCap (-t) t y :=
  ((eventually_gt_atTop (0 : ℝ)).and (hx.eventually.and hy.eventually)).exists

lemma Capped.inf (hx : Capped x) (hy : Capped y) : Capped (x ⊓ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.inf h').capped

lemma Capped.sup (hx : Capped x) (hy : Capped y) : Capped (x ⊔ y) := by
  obtain ⟨_, _, h, h'⟩ := hx.common hy
  exact (h.sup h').capped

lemma Capped.shift (hx : Capped x) (s : ℝ) : Capped (shift x s) := by
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.shift s).capped

lemma InCap.le_shift (hx : InCap a b x) (hy : InCap a b y) :
    x ≤ AR.shift y (b - a) := by
  refine hx.2.trans ?_
  simpa [shift_anchor] using shift_mono (b - a) hy.1

lemma clip_mono (a b : ℝ) : Monotone (fun x : X => clip x a b) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

lemma anchor_le_clip (x : X) (a b : ℝ) : anchor a ≤ clip x a b := le_sup_right

lemma clip_le_anchor (x : X) (h : a ≤ b) : clip x a b ≤ anchor b :=
  sup_le inf_le_right (anchor_mono h)

lemma inCap_clip (x : X) (h : a ≤ b) : InCap a b (clip x a b) :=
  ⟨anchor_le_clip .., clip_le_anchor _ h⟩

lemma clip_of_le (x : X) (h : b ≤ a) : clip x a b = anchor a :=
  sup_eq_right.mpr (inf_le_right.trans (anchor_mono h))

@[simp] lemma capped_clip (x : X) (a b : ℝ) : Capped (clip x a b) := by
  rcases le_total a b with h | h
  · exact (inCap_clip _ h).capped
  · rw [clip_of_le _ h]; exact capped_anchor _

lemma InCap.clip_eq (h : InCap a b x) : clip x a b = x := by
  rw [clip, inf_eq_left.mpr h.2, sup_eq_left.mpr h.1]

lemma shift_clip (x : X) (a b s : ℝ) :
    shift (clip x a b) s = clip (shift x s) (a + s) (b + s) := by
  rw [clip, shift_sup, shift_inf, shift_anchor, shift_anchor, clip]

lemma gap_clip_le (x y : X) (a b : ℝ) : gap (clip x a b) (clip y a b) ≤ gap x y :=
  (gap_sup_right_le ..).trans (gap_inf_right_le ..)

lemma d1_clip_le (x y : X) (a b : ℝ) : d1 (clip x a b) (clip y a b) ≤ d1 x y :=
  (d1_sup_right_le ..).trans (d1_inf_right_le ..)

lemma len_clip (x : X) (h : a ≤ b) :
    len (clip x a b) = len (anchor a : X) + len (x ⊓ anchor b) - len (x ⊓ anchor a) := by
  have H := len_val (x ⊓ anchor b) (anchor a)
  rw [inf_assoc, inf_eq_right.mpr (anchor_mono h)] at H
  unfold clip
  linarith

variable [IsModularLattice X]

lemma clip_eq_inf (x : X) (h : a ≤ b) :
    clip x a b = (x ⊔ anchor a) ⊓ anchor b := by
  rw [sup_comm x, sup_inf_assoc_of_le _ (anchor_mono h), sup_comm, clip]

lemma clip_inf_anchor (x : X) (ha : a ≤ s) (hb : s ≤ b) :
    clip x a b ⊓ anchor s = clip x a s := by
  rw [clip_eq_inf _ (ha.trans hb), inf_assoc, inf_eq_right.mpr (anchor_mono hb), clip_eq_inf _ ha]

omit [IsModularLattice X] in
lemma clip_sup_anchor (x : X) (ha : a ≤ s) :
    clip x a b ⊔ anchor s = clip x s b := by
  rw [clip, sup_assoc, sup_eq_right.mpr (anchor_mono ha), clip]

lemma clip_clip (x : X) (ha : a ≤ s) (hb : t ≤ b) :
    clip (clip x a b) s t = clip x s t := by
  rcases le_total t s with h | h
  · rw [clip_of_le _ h, clip_of_le _ h]
  · rw [clip, clip_inf_anchor _ (ha.trans h) hb, clip_sup_anchor _ ha]

end OAI.NumberTheory.HeckeWeil.AR
