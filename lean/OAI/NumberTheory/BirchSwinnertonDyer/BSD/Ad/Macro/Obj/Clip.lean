module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Saturation

/-! Temperature windows. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

@[expose] def clip (x : e.Obj X) (a b : ℝ) : e.Obj X :=
  (x ⊔ e.anchor X a) ⊓ e.anchor X b

/-- Normalized length for caps [a,b]. -/
@[expose] def size (x : e.Obj X) (a b : ℝ) :=
  (b-a)⁻¹ • (x.len - a • e.span X)

variable {x y : e.Obj X} {a b s t : ℝ}

lemma clip_eq (x : e.Obj X) (hab : a ≤ b) :
    x.clip a b = (x ⊓ e.anchor X b) ⊔ e.anchor X a := by
  rw [clip, sup_comm, sup_inf_assoc_of_le _ (anchor_mono hab), sup_comm]

lemma caps_clip (x : e.Obj X) (hab : a ≤ b) : (x.clip a b).Caps a b :=
  ⟨hab, le_inf le_sup_right (anchor_mono hab), inf_le_right⟩

lemma Caps.clip_eq (hx : x.Caps a b) : x.clip a b = x := by
  rw [clip, sup_eq_left.mpr hx.lo, inf_eq_left.mpr hx.hi]

lemma clip_mono (h : x ≤ y) (a b : ℝ) : x.clip a b ≤ y.clip a b :=
  inf_le_inf (sup_le_sup h le_rfl) le_rfl

lemma D_clip_le (x y : e.Obj X) (a b : ℝ) : (x.clip a b).D (y.clip a b) ≤ x.D y :=
  (D_inf_le ..).trans (D_sup_le ..)

lemma d2_clip_le (x y : e.Obj X) (a b : ℝ) : (x.clip a b).d2 (y.clip a b) ≤ x.d2 y :=
  (d2_inf_le ..).trans (d2_sup_le ..)

lemma clip_lo (h : e.anchor X a ≤ x) (b : ℝ) : x.clip a b = x ⊓ e.anchor X b := by
  rw [clip, sup_eq_left.mpr h]

lemma clip_hi (h : x ≤ e.anchor X b) (hab : a ≤ b) :
    x.clip a b = x ⊔ e.anchor X a := by
  rw [clip_eq _ hab, inf_eq_left.mpr h]

lemma clip_clip (x : e.Obj X) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (x.clip a b).clip s t = x.clip s t := by
  rw [clip_eq x ((hs.trans hst).trans ht), clip, sup_assoc, sup_eq_right.mpr (anchor_mono hs),
      ← clip, clip_eq _ hst, inf_assoc, inf_eq_right.mpr (anchor_mono ht), ← clip_eq _ hst]

lemma clip_shift (x : e.Obj X) (a b t : ℝ) :
    (x.clip a b).shift t = (x.shift t).clip (a+t) (b+t) := by
  rw [clip, inf_shift, sup_shift, anchor_shift, anchor_shift, clip]

lemma clip_tensor (x : e.Obj X) (y : e.Obj Y) (a b : ℝ) :
    (x.tensor y).clip a b = (x.clip a b).tensor (y.clip a b) := by
  simp only [clip, anchor_pair, tensor_inf, tensor_sup]

lemma Arrow.inf {f : Wire X Y} {u v : e.Obj Y}
    (h : x.Arrow f u) (k : y.Arrow f v) :
    (x ⊓ y).Arrow f (u ⊓ v) :=
  from_inf.mpr ⟨h.mono le_rfl inf_le_left, k.mono le_rfl inf_le_right⟩

lemma Arrow.sup {f : Wire X Y} {u v : e.Obj Y}
    (h : x.Arrow f u) (k : y.Arrow f v) :
    (x ⊔ y).Arrow f (u ⊔ v) :=
  to_sup.mpr ⟨h.mono le_sup_left le_rfl, k.mono le_sup_right le_rfl⟩

lemma Arrow.clip {f : Wire X Y} {u : e.Obj Y} (h : x.Arrow f u) (a b : ℝ) :
    (x.clip a b).Arrow f (u.clip a b) :=
  (h.sup (anchor_arrow _ _ le_rfl)).inf (anchor_arrow _ _ le_rfl)

lemma len_clip (x : e.Obj X) (hab : a ≤ b) :
    (x.clip a b).len - a • e.span X = (x ⊓ e.anchor X b).len - (x ⊓ e.anchor X a).len := by
  rw [clip_eq x hab]
  have h := valuation (x ⊓ e.anchor X b) (e.anchor X a)
  rw [inf_assoc, inf_eq_right.mpr (anchor_mono hab), len_anchor] at h
  dlinarith [h]

lemma len_clip_D (x : e.Obj X) (hab : a ≤ b) :
    (x.clip a b).len - a • e.span X = x.D (e.anchor X a) - x.D (e.anchor X b) := by
  rw [len_clip _ hab, D_len_inf, D_len_inf]; abel

/-! ## Normalized lengths -/

lemma Caps.smul_size (hx : x.Caps a b) :
    (b-a) • x.size a b = x.len - a • e.span X := by
  rcases hx.le.eq_or_lt with rfl | hab
  · rw [hx.lo.antisymm' hx.hi, len_anchor]
    simp
  · exact smul_inv_smul₀ (sub_pos.mpr hab).ne' _

lemma Caps.size_nonneg (hx : x.Caps a b) : 0 ≤ x.size a b :=
  smul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hx.len_lower)

lemma Caps.size_le (hx : x.Caps a b) : x.size a b ≤ e.span X := by
  rcases hx.le.eq_or_lt with rfl | hab
  · simpa [size] using e.span_nonneg X
  apply (smul_le_smul_iff_of_pos_left (sub_pos.mpr hab)).mp
  dlinarith [hx.smul_size, hx.len_upper]

lemma size_small (x : e.Obj X) (a b : ℝ) (h : (e.span X).Small) :
    (x.size a b).Small := ((x.len_small h).sub (h.smul _)).smul _

lemma size_mono (hab : a ≤ b) (h : x ≤ y) : x.size a b ≤ y.size a b :=
  smul_le_smul_of_nonneg_left (sub_le_sub_right (len_mono h) _)
    (inv_nonneg.mpr (sub_nonneg.mpr hab))

lemma size_sub (x y : e.Obj X) (a b : ℝ) :
    x.size a b - y.size a b = (b-a)⁻¹ • (x.len - y.len) := by
  rw [size, size, ← smul_sub]; congr 1; abel

lemma Caps.eq_of_size (hx : x.Caps a b) (hy : y.Caps a b)
    (h : x ≤ y) (k : y.size a b ≤ x.size a b) : x = y := by
  apply eq_of_len h
  dlinarith [smul_le_smul_of_nonneg_left k (sub_nonneg.mpr hx.le), hx.smul_size,hy.smul_size]

lemma size_ses (x : e.Obj X) {j : Wire Y X} {q : Wire X Z}
    (h : e.SES j q) (a b : ℝ) :
    (x.ins j).size a b + (x.out q).size a b = x.size a b := by
  rw [size, size, size, ← len_ses _ h, ← span_ses h]
  dlinarith

lemma span_pair : e.span (Pair X Y) = e.span X + e.span Y := by
  simpa [len_tensor,len_anchor] using congrArg len (anchor_pair (e:=e) (X:=X) (Y:=Y) 1)

lemma size_tensor (x : e.Obj X) (y : e.Obj Y) (a b : ℝ) :
    (x.tensor y).size a b = x.size a b + y.size a b := by
  simp only [size,len_tensor,span_pair]
  dlinarith

lemma size_valuation (x y : e.Obj X) (a b : ℝ) :
    (x ⊔ y).size a b + (x ⊓ y).size a b = x.size a b + y.size a b := by
  simp only [size,← smul_add]
  congr 1
  dlinarith [valuation x y]

lemma size_anchor_lo (a b : ℝ) : (e.anchor X a).size a b = 0 := by
  simp [size, len_anchor]

lemma size_anchor_hi (hab : a < b) : (e.anchor X b).size a b = e.span X := by
  rw [size, len_anchor, ← sub_smul, inv_smul_smul₀ (sub_pos.mpr hab).ne']

lemma size_shift (x : e.Obj X) (a b t : ℝ) :
    (x.shift t).size (a+t) (b+t) = x.size a b := by
  rw [size, size, len_shift, show b+t-(a+t) = b-a by ring]
  dlinarith

/-! ## Shifted clips -/

/-- First argument projects up, second projects down, preserving D.
Abstract form of Ad (D9). -/
lemma D_tighten {l r : e.Obj X} (lr : l ≤ r) (hx : x ≤ r) (hy : l ≤ y) :
    x.D y = (x ⊔ l).D (y ⊓ r) := by
  calc
    _ = (x ⊔ l).D y := by rw [D_len_sup, D_len_sup, sup_assoc, sup_eq_right.mpr hy]
    _ = _ := by
      rw [D_len_inf, D_len_inf, inf_comm y, ← inf_assoc,
        inf_eq_left.mpr (sup_le hx lr)]

lemma Caps.D_shift_clip (hx : x.Caps a b) (hy : y.Caps a b) (ht : t ∈ Set.Icc 0 (b-a)) :
    x.D (y.shift t) = (x.clip (a+t) b).D ((y.clip a (b-t)).shift t) := by
  have hab : a+t ≤ b := by linarith [ht.2]
  rw [clip_hi hx.hi hab, clip_lo hy.lo, inf_shift, anchor_shift, sub_add_cancel]
  exact D_tighten (anchor_mono hab) hx.hi (hy.shift t).lo

/-- Moving a clip downstairs then shifting back. -/
lemma clip_offset (x : e.Obj X) (s t u : ℝ) :
    (x.shift u).clip s t = (x.clip (s-u) (t-u)).shift u := by
  rw [clip_shift, sub_add_cancel, sub_add_cancel]

/-- Sandwiches giving commutation rules for pure clips. -/
lemma Caps.clip_lower (hx : x.Caps a b) (hst : s ≤ t) (ht : t ≤ b) :
    x.shift (t-b) ⊔ e.anchor X s ≤ x.clip s t := by
  have h := (hx.shift (t-b)).hi
  rw [add_sub_cancel] at h
  have k : x.shift (t-b) ≤ x := by
    simpa using shift_mono (le_refl x) (sub_nonpos.mpr ht)
  exact le_inf (sup_le_sup k le_rfl) (sup_le h (anchor_mono hst))

lemma Caps.clip_upper (hx : x.Caps a b) (hs : a ≤ s) (t : ℝ) :
    x.clip s t ≤ x.shift (s-a) ⊓ e.anchor X t := by
  have h := (hx.shift (s-a)).lo
  rw [add_sub_cancel] at h
  exact inf_le_inf (sup_le (x.le_shift (sub_nonneg.mpr hs)) h) le_rfl

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
