module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Band
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

@[ext]
structure Contact where
  mult : Arc
  input : Arc
  output : Arc
  input_lt : input.r < mult.l
  output_lt : output.r < mult.l

namespace Contact

variable (c : Contact)

def gap : ℝ := c.mult.l - c.output.r
theorem gap_pos : 0 < c.gap := sub_pos.mpr c.output_lt
theorem gap_le_one : c.gap ≤ 1 :=
  (sub_le_self _ c.output.r_nonneg).trans c.mult.l_le_one

/-! Clipped contact ratio -/

/-- `clip i k n` is the slope at which one endpoint crosses `n`.
Clipped at 1 if the crossing is beyond the family. -/
def clip (i k n : ℝ) : ℝ := min ((i-n)/(i-k)) 1

theorem clip_le_one (i k n) : clip i k n ≤ 1 := min_le_right ..

section
variable {i k n a : ℝ}

theorem clip_pos (hk : k < i) (hn : n < i) :
    0 < clip i k n :=
  lt_min (div_pos (sub_pos.mpr hn) (sub_pos.mpr hk)) zero_lt_one

theorem le_clip (hk : k < i) (ha : a ≤ 1) :
    a ≤ clip i k n ↔ n ≤ (1-a) * i + a * k := by
  rw [clip, le_min_iff, and_iff_left ha, le_div_iff₀ (sub_pos.mpr hk)]
  constructor <;> intro <;> linarith

theorem clip_le_interp (hk : k < i) (n) :
    n ≤ (1 - clip i k n) * i + clip i k n * k :=
  (le_clip hk (clip_le_one ..)).mp le_rfl

theorem clip_lt_one (hk : k < i) :
    clip i k n < 1 ↔ k < n := by
  rw [← not_le, le_clip hk le_rfl, sub_self, zero_mul, one_mul, zero_add, not_le]

theorem clip_eq (hk : k < i) (h : clip i k n < 1) :
    (1 - clip i k n) * i + clip i k n * k = n := by
  have hd : (i - n)/(i - k) < 1 :=
    (min_lt_iff.mp h).resolve_right (lt_irrefl _)
  rw [clip,min_eq_left hd.le]
  linarith only [div_mul_cancel₀ (i - n) (sub_pos.mpr hk).ne']

theorem clip_mono {i' k' n'}
    (hk : k < i) (hn : n < i) (hk' : k' < i')
    (hi : i ≤ i') (hk1 : k ≤ k') (hn1 : n' ≤ n) :
    clip i k n ≤ clip i' k' n' := by
  rw [le_clip hk' (clip_le_one ..)]
  exact hn1.trans ((clip_le_interp hk n).trans (add_le_add
    (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (clip_le_one ..)))
    (mul_le_mul_of_nonneg_left hk1 (clip_pos hk hn).le)))
end

theorem left_lt : c.input.l < c.mult.l := c.input.lt.trans c.input_lt
theorem right_lt : c.input.r < c.mult.r := c.input_lt.trans c.mult.lt
theorem right_sep : c.output.l < c.mult.r := c.output.lt.trans (c.output_lt.trans c.mult.lt)

/-- The range of slopes. -/
def slope : Slope where
  lo := clip c.mult.l c.input.l c.output.r
  hi := clip c.mult.r c.input.r c.output.l
  pos := clip_pos c.left_lt c.output_lt
  le := clip_mono c.left_lt c.output_lt c.right_lt
    c.mult.le c.input.le c.output.le

theorem hi_le : c.slope.hi ≤ 1 := clip_le_one ..

theorem lo_le : c.slope.lo ≤ 1 := clip_le_one ..

theorem gap_le : c.gap ≤ c.slope.lo := by
  refine le_min ?_ c.gap_le_one
  rw [le_div_iff₀ (sub_pos.mpr c.left_lt)]
  exact mul_le_of_le_one_right c.gap_pos.le
    ((sub_le_self _ c.input.nonneg).trans c.mult.l_le_one)

theorem active : c.slope.lo < 1 ↔ c.input.l < c.output.r :=
  clip_lt_one c.left_lt

theorem left_eq (h : c.slope.lo < 1) :
    (1 - c.slope.lo) * c.mult.l + c.slope.lo * c.input.l = c.output.r :=
  clip_eq c.left_lt h

theorem right_eq (h : c.slope.hi < 1) :
    (1 - c.slope.hi) * c.mult.r + c.slope.hi * c.input.r = c.output.l :=
  clip_eq c.right_lt h

theorem length_bound {h : ℝ} (hm : c.mult.length ≤ h)
    (hi : c.input.length ≤ h) (ho : c.output.length ≤ h) :
    c.slope.length * c.gap ≤ 2 * h := by
  by_cases H : c.slope.lo < 1
  · have g : c.gap ≤ c.mult.l - c.input.l := sub_le_sub_left (c.active.mp H).le _
    refine (mul_le_mul_of_nonneg_left g c.slope.length_nonneg).trans ?_
    have a := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr c.hi_le)
    have b := mul_le_mul_of_nonneg_left hi c.slope.hi_pos.le
    have d : c.output.l ≤ (1 - c.slope.hi) * c.mult.r + c.slope.hi * c.input.r :=
      clip_le_interp c.right_lt _
    unfold Arc.length at a b ho
    unfold Slope.length
    linarith only [c.left_eq H,a,b,d,ho]
  · have e : c.slope.hi = c.slope.lo :=
      le_antisymm (c.hi_le.trans (not_lt.mp H)) c.slope.le
    rw [Slope.length,e,sub_self,zero_mul]
    exact mul_nonneg (by norm_num) (c.mult.length_pos.le.trans hm)

/-- Refine all three arcs. -/
def narrow {I K N : Arc} (hI : I ≤ c.mult) (hK : K ≤ c.input) (hN : N ≤ c.output) :
    Contact :=
  ⟨I, K, N, hK.2.trans_lt (c.input_lt.trans_le hI.1),
    hN.2.trans_lt (c.output_lt.trans_le hI.1)⟩

instance : PartialOrder Contact where
  le c d := c.mult ≤ d.mult ∧ c.input ≤ d.input ∧ c.output ≤ d.output
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
  le_antisymm _ _ h k := Contact.ext
    (le_antisymm h.1 k.1) (le_antisymm h.2.1 k.2.1) (le_antisymm h.2.2 k.2.2)

theorem slope_mono : Monotone slope := fun c d h =>
  ⟨clip_mono d.left_lt d.output_lt c.left_lt h.1.1 h.2.1.1 h.2.2.2,
   clip_mono c.right_lt c.right_sep d.right_lt h.1.2 h.2.1.2 h.2.2.1⟩

theorem gap_anti : Antitone gap := fun _ _ h => sub_le_sub h.1.1 h.2.2.2

/-! Mesh refinement -/
variable {n : ℕ}

def mesh (i j k : Fin n) : Contact :=
  c.narrow (Arc.mesh_le _ i) (Arc.mesh_le _ j) (Arc.mesh_le _ k)

theorem mesh_le (i j k : Fin n) : c.mesh i j k ≤ c :=
  ⟨Arc.mesh_le _ _, Arc.mesh_le _ _, Arc.mesh_le _ _⟩

/-- Concrete quota for refinement. -/
def Quota (n : ℕ) (δ : ℝ) : Prop :=
  0 < n ∧ 2 / n ≤ δ * c.gap

variable {δ : ℝ}

theorem Quota.pos' (h : c.Quota n δ) : 0 < δ :=
  pos_of_mul_pos_left
    ((div_pos zero_lt_two (Nat.cast_pos.mpr h.1)).trans_le h.2)
    c.gap_pos.le

theorem quota_one_div (h : c.Quota n δ) : 1 / (n : ℝ) ≤ δ :=
  le_trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (h.2.trans (mul_le_of_le_one_right (h.pos' c).le c.gap_le_one))

theorem mesh_length (i j k : Fin n) (h : c.Quota n δ) :
    (c.mesh i j k).slope.length ≤ δ := by
  rw [← mul_le_mul_iff_left₀ c.gap_pos]
  refine (mul_le_mul_of_nonneg_left (gap_anti (c.mesh_le i j k))
    (Slope.length_nonneg _)).trans ?_
  refine (length_bound _ (c.mult.mesh_length_le i) (c.input.mesh_length_le j)
    (c.output.mesh_length_le k)).trans ?_
  simpa only [mul_one_div] using h.2

theorem quota_exists_bound (h : 0 < δ) :
    ∃ n, c.Quota n δ ∧ (n : ℝ) < 2 / (δ * c.gap) + 1 := by
  let t := 2 / (δ * c.gap)
  have ht : 0 < t := div_pos zero_lt_two (mul_pos h c.gap_pos)
  have hn : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  refine ⟨⌈t⌉₊, ⟨hn, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_⟩,
    Nat.ceil_lt_add_one ht.le⟩
  rw [mul_comm]
  exact (div_le_iff₀ (mul_pos h c.gap_pos)).mp (Nat.le_ceil t)

theorem quota_exists (h : 0 < δ) : ∃ n, c.Quota n δ :=
  (c.quota_exists_bound h).imp fun _ h => h.1

/-! Band conversion -/

def band (g : ℝ → Arc) : Band := ⟨c.slope, c.hi_le, g⟩

theorem mesh_thin (i j k : Fin n) (h : c.Quota n δ)
    {g : ℝ → Arc} (hg : ∀ x, (g x).length ≤ 1 / n) :
    ((c.mesh i j k).band g).Thin δ :=
  ⟨c.mesh_length i j k h, fun x =>
    le_trans (mul_le_of_le_one_left (g x).length_pos.le
      (sub_le_self _ (Slope.pos _).le)) ((hg x).trans (c.quota_one_div h))⟩

def strictPair {v u : ℝ} (hp : 0 < v) (hs : v < u) (hq : u < 1) :
    Contact :=
  ⟨Arc.high (hp.trans hs).le hq,
   Arc.low hp (hs.trans hq).le, Arc.low hp (hs.trans hq).le, hs, hs⟩

end Contact
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
