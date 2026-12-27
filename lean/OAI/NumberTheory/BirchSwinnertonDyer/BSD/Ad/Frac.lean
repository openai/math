module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band
import Mathlib.Tactic.Linarith

/-!
# Fractional parts of wire labels

Across any band split the fractional labels simply add. For adding labels
on a band with nonnegative high endpoint, fractional parts add mod 1.

`Band.bottom` and `Band.top` for splitting at zero,
`Band.frac` and `Labels.frac` for fractional parts of values
(apply per wire).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

lemma dyGrid_zero_eq : dyGrid 0 = AddSubgroup.zmultiples (1 : ℝ) := by
  simp [dyGrid]

lemma dyFloor_zero (x : ℝ) : dyFloor 0 x = (⌊x⌋ : ℝ) := by
  simp [dyFloor]

lemma mem_dyGrid_zero {x : ℝ} : x ∈ dyGrid 0 ↔ ∃ z : ℤ, x = z := by simp [mem_dyGrid]

lemma fract_eq {x y : ℝ} : Int.fract x = Int.fract y ↔ x - y ∈ dyGrid 0 :=
  Int.fract_eq_fract.trans mem_dyGrid_zero.symm

lemma fract_eq_zero {x : ℝ} : Int.fract x = 0 ↔ x ∈ dyGrid 0 := by
  simpa using (fract_eq (x := x) (y := 0))

lemma sub_fract_mem (x : ℝ) : x - Int.fract x ∈ dyGrid 0 :=
  fract_eq.mp (Int.fract_fract x).symm

namespace Band

/-- Fractional part of value. -/
def frac (b : Band) (x : b.Label) : ℝ := Int.fract (b.decode x)

lemma frac_nonneg (b : Band) (x : b.Label) : 0 ≤ b.frac x :=
  Int.fract_nonneg _

lemma frac_lt_one (b : Band) (x : b.Label) : b.frac x < 1 :=
  Int.fract_lt_one _

lemma frac_mem (b : Band) (x : b.Label) : b.frac x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨b.frac_nonneg x, b.frac_lt_one x⟩

@[simp] lemma frac_zero (b : Band) : b.frac 0 = 0 := by simp [frac]
@[simp] lemma fract_frac (b : Band) (x : b.Label) : Int.fract (b.frac x) = b.frac x :=
  Int.fract_fract _

variable {b : Band}

lemma frac_neg (h : 0 ≤ b.hi) (x : b.Label) :
    b.frac (-x) = Int.fract (-b.frac x) := by
  unfold frac
  rw [fract_eq]
  have h' := dyGrid_anti h (b.decode_add_grid (-x) x)
  simp only [neg_add_cancel, decode_zero, sub_zero] at h'
  have H := (dyGrid 0).sub_mem h' (sub_fract_mem (b.decode x))
  simpa [add_sub_assoc] using H

lemma frac_add (h : 0 ≤ b.hi) (x y : b.Label) :
    b.frac (x+y) = Int.fract (b.frac x + b.frac y) := by
  symm
  unfold frac
  rw [fract_eq]
  have H := (dyGrid 0).sub_mem (dyGrid_anti h (b.decode_add_grid x y))
    ((dyGrid 0).add_mem (sub_fract_mem (b.decode x)) (sub_fract_mem (b.decode y)))
  rwa [sub_add_sub_comm, sub_sub_sub_cancel_left] at H

lemma frac_add_cases (h : 0 ≤ b.hi) (x y : b.Label) :
    b.frac (x+y) = b.frac x + b.frac y ∨ b.frac (x+y) = b.frac x + b.frac y - 1 := by
  rw [frac_add h]
  by_cases h : b.frac x + b.frac y < 1
  · exact Or.inl (Int.fract_eq_self.mpr ⟨add_nonneg (b.frac_nonneg x) (b.frac_nonneg y), h⟩)
  · right
    have h' : Int.fract (b.frac x + b.frac y - 1) = b.frac x + b.frac y - 1 :=
      Int.fract_eq_self.mpr ⟨sub_nonneg.mpr (le_of_not_gt h),
        by linarith only [b.frac_lt_one x, b.frac_lt_one y]⟩
    simpa using h'

lemma frac_nonpos_band (h : b.hi ≤ 0) (x : b.Label) : b.frac x = b.decode x :=
  Int.fract_eq_self.mpr ⟨(b.decode_box x).1,
    (b.decode_box x).2.trans_le (by simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)⟩

lemma frac_nonneg_band (h : 0 ≤ b.lo) (x : b.Label) : b.frac x = 0 :=
  fract_eq_zero.mpr (dyGrid_anti h (b.decode_grid x))

lemma frac_encode (h : 0 ≤ b.hi) (x : ℝ) :
    b.frac (b.encode x) = Int.fract (dyFloor b.lo x) := by
  rw [← b.encode_floor x]
  exact (fract_eq.mpr (dyGrid_anti h (b.decode_encode_grid (dyFloor_mem ..)))).symm

lemma frac_extract {c : Band} (h : 0 ≤ b.hi) (h' : b.lo ≤ 0) (x : c.Label) :
    c.frac x - b.frac (b.extract c x) = c.decode x - dyFloor b.lo (c.decode x) := by
  rw [extract, frac_encode h, frac]
  have H := dyFloor_dyFloor h' (c.decode x)
  rw [dyFloor_zero, dyFloor_zero] at H
  unfold Int.fract
  rw [H, sub_sub_sub_cancel_right]

/-- Precision of fractional labels after extraction of a band spanning the binary point. -/
lemma frac_error {c : Band} (h : 0 ≤ b.hi) (h' : b.lo ≤ 0) (x : c.Label) :
    c.frac x - b.frac (b.extract c x) ∈ Set.Ico 0 (2 ^ b.lo) := by
  rw [frac_extract h h']
  exact sub_dyFloor ..

namespace Split

variable {c d : Band}

lemma frac_eq (s : Split b c d) (x : b.Label) :
    b.frac x = c.frac (c.extract b x) + d.frac (d.extract b x) := by
  rcases le_total 0 c.hi with t|t
  · rw [frac_nonneg_band (t.trans s.seam.le), add_zero]
    rw [extract, frac_encode t, ← s.lo, dyFloor_same (b.decode_grid x)]
    rfl
  rw [frac_nonpos_band t]
  by_cases t' : 0 ≤ d.hi
  · rw [← sub_eq_iff_eq_add, frac_extract t' (s.seam.ge.trans t)]
    rw [extract, c.decode_encode, ← s.lo, s.seam, dyFloor_same (b.decode_grid x)]
  · have u := (le_of_not_ge t')
    rw [frac_nonpos_band (s.hi.le.trans u), frac_nonpos_band u]
    exact (s.decode _).symm

lemma frac_symm (s : Split b c d) (p : c.Label × d.Label) :
    b.frac (s.equiv.symm p) = c.frac p.1 + d.frac p.2 := by
  rw [s.frac_eq, s.equiv_symm_apply, s.low_glue, s.high_glue]

end Split

/-- The fractional positions of `symm n`. -/
def bottom (n : ℕ) : Band := ⟨-n, 0, by omega⟩
/-- The nonnegative positions of `symm n`. -/
def top (n : ℕ) : Band := ⟨0, n, by omega⟩

@[simp] lemma bottom_lo (n : ℕ) : (bottom n).lo = -n := rfl
@[simp] lemma bottom_hi (n : ℕ) : (bottom n).hi = 0 := rfl
@[simp] lemma top_lo (n : ℕ) : (top n).lo = 0 := rfl
@[simp] lemma top_hi (n : ℕ) : (top n).hi = n := rfl
@[simp] lemma bottom_width (n : ℕ) : (bottom n).width = n := by simp [width]
@[simp] lemma top_width (n : ℕ) : (top n).width = n := by simp [width]

lemma split_zero (n : ℕ) : (symm n).Split (bottom n) (top n) := ⟨rfl,rfl,rfl⟩

variable {n : ℕ}

lemma bottom_frac (x : (bottom n).Label) :
    (bottom n).frac x = (bottom n).decode x := frac_nonpos_band le_rfl x
lemma top_frac (x : (top n).Label) : (top n).frac x = 0 := frac_nonneg_band le_rfl x

lemma bottom_frac_val (x : (bottom n).Label) :
    (bottom n).frac x = x.val / (2 ^ n : ℝ) := by
  simp [bottom_frac, decode, div_eq_mul_inv]

lemma top_decode (x : (top n).Label) : (top n).decode x = x.val := by simp [decode]

lemma symm_frac (x : (symm n).Label) :
    (symm n).frac x = (bottom n).decode ((bottom n).extract (symm n) x) := by
  rw [(split_zero n).frac_eq, top_frac, add_zero, bottom_frac]

lemma symm_decode (x : (symm n).Label) :
    (symm n).decode x = (symm n).frac x + (top n).decode ((top n).extract (symm n) x) := by
  rw [symm_frac, (split_zero n).decode]

lemma symm_frac_precision (x : (symm n).Label) (r : ℕ) :
    (symm n).frac x - (bottom r).frac ((bottom r).extract (symm n) x) ∈
      Set.Ico 0 ((2 ^ r : ℝ)⁻¹) := by
  simpa using frac_error (b := bottom r) le_rfl (by simp) x

lemma symm_frac_floor (x : (symm n).Label) (r : ℕ) :
    dyFloor (-r) ((symm n).frac x) = (bottom r).frac ((bottom r).extract (symm n) x) :=
  dyFloor_eq (by rw [bottom_frac]; exact (bottom r).decode_grid _)
    (by simpa using symm_frac_precision x r)

end Band

namespace Labels

variable {α : Type*}

def frac (b : α → Band) (x : Labels b) : α → ℝ := fun i ↦ (b i).frac (x i)

lemma frac_apply (b : α → Band) (x : Labels b) (i : α) :
    frac b x i = (b i).frac (x i) := rfl
lemma frac_nonneg (b : α → Band) (x : Labels b) (i : α) :
    0 ≤ frac b x i := (b i).frac_nonneg (x i)
lemma frac_lt_one (b : α → Band) (x : Labels b) (i : α) :
    frac b x i < 1 := (b i).frac_lt_one (x i)

@[simp] lemma frac_zero (b : α → Band) : frac b 0 = 0 :=
  funext fun i ↦ (b i).frac_zero

variable {b c d : α → Band}

lemma Split.frac_eq (s : Split b c d) (x : Labels b) :
    frac b x = frac c (extract c b x) + frac d (extract d b x) :=
  funext fun i ↦ (s i).frac_eq (x i)

lemma Split.frac_symm (s : Split b c d) (p : Labels c × Labels d) :
    frac b (s.equiv.symm p) = frac c p.1 + frac d p.2 := by
  rw [s.frac_eq, s.equiv_symm_apply, s.low_glue, s.high_glue]

lemma carry (hi : ∀ i, 0 ≤ (b i).hi) :
    ∃ h : Labels b → Labels b → α → ℝ,
      (∀ x y, frac b (x + y) = frac b x + frac b y - h x y) ∧
      ∀ x y i, h x y i = 0 ∨ h x y i = 1 := by
  refine ⟨fun x y ↦ frac b x + frac b y - frac b (x+y), fun x y ↦ ?_, ?_⟩
  · simp
  · intro x y i
    simp only [Pi.sub_apply, Pi.add_apply, frac_apply]
    rcases Band.frac_add_cases (hi i) (x i) (y i) with h|h
    · left; simp only [h, sub_self]
    · right; simp only [h, sub_sub_cancel]

end Labels
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
