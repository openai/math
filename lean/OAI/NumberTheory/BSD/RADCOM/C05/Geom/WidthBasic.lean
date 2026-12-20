module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Width
import OAI.NumberTheory.ShaFiniteness.Direct.Metric

/-!
# Basic sector score and width geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

variable {κ : Type*} [Fintype κ]

theorem flag_coarsen (p : ι → κ) (s : κ → ℝ) :
    (b.coarsen p).flag s = b.flag (s ∘ p) :=
  cut_ext fun _ => by rw [cut_flag, cut_flag, mask_coarsen]; rfl

theorem flag_reindex (e : ι ≃ κ) (s : ι → ℝ) :
    (b.coarsen e).flag (s ∘ e.symm) = b.flag s := by
  rw [flag_coarsen]
  exact congrArg _ (by ext; simp)

theorem block_reindex (e : ι ≃ κ) (i : ι) :
    (b.coarsen e).block (e i) = b.block i := by
  change b.mask {j | e j = e i} = _
  simp

theorem flag_const (a : ℝ) : b.flag (fun _ => a) = anchor a :=
  (b.fits_anchor _).mix_const

@[simp] theorem flag_zero : b.flag 0 = 0 :=
  (b.flag_const 0).trans (by simp)

theorem flag_add (s r : ι → ℝ) :
    b.flag (s + r) = cadd (b.flag s) (b.flag r) := by
  let e := Fintype.equivFin ι
  rw [← b.flag_reindex e, ← b.flag_reindex e s, ← b.flag_reindex e r, flag, flag, flag,
    ← mix_cadd]
  · simp only [cadd_anchor, shift_anchor, Function.comp_apply, Pi.add_apply]
  · exact fun _ => fits_anchor _ _
  · exact fun _ => fits_anchor _ _

theorem flag_smul {a : ℝ} (ha : 0 ≤ a) (s : ι → ℝ) :
    b.flag (a • s) = dil a (b.flag s) := by
  obtain rfl | ha := ha.eq_or_lt
  · simp
  · exact cut_ext fun t => by
      rw [cut_dil ha, cut_flag, cut_flag]
      simp [div_le_iff₀ ha, mul_comm a]

theorem size_sq_flag (s : ι → ℝ) :
    size (b.flag s) ^ 2 = ∑ i, len (b.block i) * s i ^ 2 := by
  let e := Fintype.equivFin ι
  rw [← b.flag_reindex e, size_flag_sq, ← e.sum_comp]
  simp

theorem size_flag (s : ι → ℝ) :
    size (b.flag s) = Real.sqrt (∑ i, len (b.block i) * s i ^ 2) := by
  rw [← size_sq_flag, Real.sqrt_sq (size_nonneg _)]

@[simp] theorem size_flag_neg (s : ι → ℝ) : size (b.flag (-s)) = size (b.flag s) := by
  simp [size_flag]

theorem dist_flag (s r : ι → ℝ) : dist (b.flag s) (b.flag r) = size (b.flag (s - r)) := by
  simpa only [← flag_add, sub_add_cancel] using dist_cadd_right (b.flag (s - r)) (b.flag r)

/-! ## Width -/

theorem width_coarsen (p : ι → κ) (x : F L) (s : κ → ℝ) :
    (b.coarsen p).width x s = b.width x (s ∘ p) := by
  rw [width, flag_coarsen, flag_coarsen]; rfl

@[simp] theorem width_zero (x : F L) : b.width x 0 = 0 := by simp [width]

@[simp] theorem width_neg (x : F L) (s : ι → ℝ) : b.width x (-s) = b.width x s := by
  rw [width, width, neg_neg]; ring

theorem width_add_le (x : F L) (s r : ι → ℝ) :
    b.width x (s + r) ≤ b.width x s + b.width x r := by
  unfold width
  rw [flag_add, neg_add, flag_add]
  simp_rw [pair_comm x]
  linarith [pair_cadd (b.flag s) (b.flag r) x, pair_cadd (b.flag (-s)) (b.flag (-r)) x]

theorem width_nonneg (x : F L) (s : ι → ℝ) : 0 ≤ b.width x s := by
  have h := b.width_add_le x s (-s)
  rw [add_neg_cancel, width_zero, width_neg] at h
  linarith

theorem width_smul (x : F L) (a : ℝ) (s : ι → ℝ) :
    b.width x (a • s) = |a| * b.width x s := by
  rw [show b.width x (a • s) = b.width x (|a| • s) by
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h, neg_smul, width_neg]]
  rw [width, width, ← smul_neg, flag_smul _ (abs_nonneg a), flag_smul _ (abs_nonneg a),
    pair_dil_right (abs_nonneg a), pair_dil_right (abs_nonneg a)]
  ring

theorem width_sub (x : F L) (s r : ι → ℝ) :
    |b.width x s - b.width x r| ≤ b.width x (s - r) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    simpa only [sub_add_cancel] using b.width_add_le x (s - r) r
  · rw [sub_le_iff_le_add, ← b.width_neg x (s - r), neg_sub]
    simpa only [sub_add_cancel] using b.width_add_le x (r - s) s

theorem width_dist (x y : F L) (s : ι → ℝ) :
    |b.width x s - b.width y s| ≤ 2 * dist x y * size (b.flag s) := by
  have h := abs_le.mp (abs_pair_sub_left x y (b.flag (-s)))
  rw [size_flag_neg] at h
  unfold width
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (abs_pair_sub_left x y (b.flag s))]

theorem width_le (x : F L) (s : ι → ℝ) :
    b.width x s ≤ 2 * size x * size (b.flag s) := by
  have h := (abs_le.mp (abs_pair_le x (b.flag (-s)))).1
  rw [size_flag_neg] at h
  unfold width
  linarith [(abs_le.mp (abs_pair_le x (b.flag s))).1]

theorem _root_.OAI.NumberTheory.HeckeWeil.AR.InCap.size_le_sqrt {X : Type*} [WBT X] {x : X} {a : ℝ}
    (h : InCap (-a) a x) : size x ≤ a * Real.sqrt (rate X) := by
  have H := pair_mono_diff h.1 h.2
  rw [pair_self, pair_comm (anchor _) x, pair_anchor, pair_anchor, pair_anchor,
    len_anchor] at H
  apply le_of_sq_le_sq
  · rw [mul_pow, Real.sq_sqrt rate_nonneg]
    linarith
  · rcases (rate_nonneg (X := X)).eq_or_lt with h' | h'
    · simp [← h']
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    have ha := len_mono (h.1.trans h.2)
    rw [len_anchor, len_anchor] at ha
    linarith [le_of_mul_le_mul_left ha h']

end OAI.NumberTheory.ShaFiniteness.Blocks
