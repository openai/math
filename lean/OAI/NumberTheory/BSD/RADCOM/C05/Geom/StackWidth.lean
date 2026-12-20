module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackBox
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthBasic

/-!
# Charge flags and widths for stacks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*}
variable [C.Length] [C.Complete]

theorem atCut_chargeFlag [Finite ι] (s : C.Stack ι) (a : ι → ℝ) (t : ℝ) :
    (s.chargeFlag a).atCut t = s.mask {i | t ≤ a i} := by
  rw [chargeFlag, atCut_boxFlag, mask]
  apply congrArg; funext i
  by_cases t ≤ a i <;> simp [atCut_anchor, *]

section
variable [Fintype ι] (s : C.Stack ι)

/-- Block decomposition of the total cut lattice. -/
def blocks : Blocks (Set.Iic s.total.full) ι where
  block i := ⟨s.mask {i}, s.mask_le_full _⟩
  cover := by
    apply eq_of_forall_ge_iff
    intro U
    rw [iSup_le_iff]
    change (∀ i, s.mask {i} ≤ U) ↔ s.total.full ≤ (U : C.Cut)
    simp only [mask_singleton]
    simpa using (s.mask_le_iff (A := Set.univ) (U := U)).symm
  mass := by
    change ∑ i, len (s.mask {i}) = s.total.rk
    simp [len_mask, rk_total]

theorem coe_block (i : ι) :
    (s.blocks.block i : C.Cut) = s.mask {i} := rfl

theorem coe_mask (A : Set ι) :
    (s.blocks.mask A : C.Cut) = s.mask A := by
  suffices s.blocks.mask A = ⟨s.mask A, s.mask_le_full _⟩ from congrArg Subtype.val this
  apply eq_of_forall_ge_iff
  intro U
  simp only [Blocks.mask, iSup_le_iff]
  change (∀ i ∈ A, s.mask {i} ≤ U) ↔ s.mask A ≤ U
  simp only [mask_singleton]
  exact s.mask_le_iff.symm

@[simp] theorem len_block (i : ι) : len (s.blocks.block i) = (s.part i).rk := by
  change len (s.mask {i}) = _
  simp [len_mask]

theorem chargeFlag_eq (a : ι → ℝ) : s.chargeFlag a = s.blocks.flag a :=
  atCut_ext fun t => by rw [atCut_chargeFlag, F.atCut, Blocks.cut_flag, coe_mask]

theorem width_eq (x : s.total.Flag) (a : ι → ℝ) :
    s.width x a = s.blocks.width x a := by
  simp only [width, Blocks.width, chargeFlag_eq]

theorem pair_chargeFlag (x : ∀ i, (s.part i).Flag) (a : ι → ℝ) :
    pair (s.boxFlag x) (s.chargeFlag a) = ∑ i, a i * len (x i) := by
  simp only [chargeFlag, pair_boxFlag, pair_anchor]

theorem size_chargeFlag_sq (a : ι → ℝ) :
    size (s.chargeFlag a) ^ 2 = ∑ i, (s.part i).rk * a i ^ 2 := by
  simp only [chargeFlag_eq, Blocks.size_sq_flag, len_block]

theorem size_chargeFlag (a : ι → ℝ) :
    size (s.chargeFlag a) = Real.sqrt (∑ i, (s.part i).rk * a i ^ 2) := by
  simp only [chargeFlag_eq, Blocks.size_flag, len_block]

end

variable [Finite ι] (s : C.Stack ι)

theorem width_boxFlag (x : ∀ i, (s.part i).Flag) (a : ι → ℝ) :
    s.width (s.boxFlag x) a = 0 := by
  let := Fintype.ofFinite ι
  simp [width, pair_chargeFlag]

theorem chargeFlag_const (a : ℝ) :
    s.chargeFlag (fun _ => a) = anchor a := s.boxFlag_anchor a

@[simp] theorem chargeFlag_zero : s.chargeFlag 0 = 0 :=
  (s.chargeFlag_const 0).trans (by simp)

theorem simple_chargeFlag (a : ι → ℝ) : Simple (s.chargeFlag a) := by
  rw [chargeFlag, simple_boxFlag]; exact fun _ => simple_anchor _

theorem continuous_chargeFlag : Continuous s.chargeFlag :=
  s.continuous_boxFlag.comp (continuous_pi fun i => continuous_anchor.comp (continuous_apply i))

theorem chargeFlag_add (c r : ι → ℝ) :
    s.chargeFlag (c + r) = cadd (s.chargeFlag c) (s.chargeFlag r) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.flag_add c r

theorem chargeFlag_smul {a : ℝ} (ha : 0 ≤ a) (c : ι → ℝ) :
    s.chargeFlag (a • c) = dil a (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.flag_smul ha c

@[simp] theorem size_chargeFlag_neg (c : ι → ℝ) :
    size (s.chargeFlag (-c)) = size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.size_flag_neg c

theorem dist_chargeFlag (c r : ι → ℝ) :
    dist (s.chargeFlag c) (s.chargeFlag r) = size (s.chargeFlag (c - r)) := by
  let := Fintype.ofFinite ι
  simp only [chargeFlag_eq]
  exact s.blocks.dist_flag c r

@[simp] theorem width_zero (x : s.total.Flag) : s.width x 0 = 0 := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_zero x

@[simp] theorem width_neg (x : s.total.Flag) (c : ι → ℝ) : s.width x (-c) = s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_neg x c

theorem width_add_le (x : s.total.Flag) (c r : ι → ℝ) :
    s.width x (c + r) ≤ s.width x c + s.width x r := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_add_le x c r

theorem width_nonneg (x : s.total.Flag) (c : ι → ℝ) : 0 ≤ s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_nonneg x c

theorem width_smul (x : s.total.Flag) (a : ℝ) (c : ι → ℝ) :
    s.width x (a • c) = |a| * s.width x c := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_smul x a c

theorem width_sub (x : s.total.Flag) (c r : ι → ℝ) :
    |s.width x c - s.width x r| ≤ s.width x (c - r) := by
  let := Fintype.ofFinite ι
  simp only [width_eq]
  exact s.blocks.width_sub x c r

theorem width_dist (x y : s.total.Flag) (c : ι → ℝ) :
    |s.width x c - s.width y c| ≤ 2 * dist x y * size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [width_eq, chargeFlag_eq]
  exact s.blocks.width_dist x y c

theorem width_le (x : s.total.Flag) (c : ι → ℝ) :
    s.width x c ≤ 2 * size x * size (s.chargeFlag c) := by
  let := Fintype.ofFinite ι
  simp only [width_eq, chargeFlag_eq]
  exact s.blocks.width_le x c

theorem width_cap {x : s.total.Flag} {L : ℝ} (h : InCap (-L) L x) (c : ι → ℝ) :
    |s.width x c| ≤ 2 * L * Real.sqrt s.total.rk * size (s.chargeFlag c) := by
  rw [abs_of_nonneg (s.width_nonneg x c), mul_assoc 2 L, ← Ob.rate_flag]
  exact (s.width_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.size_le_sqrt (by norm_num)) (size_nonneg _))

theorem chargeFlag_congr {c d : ι → ℝ} (h : ∀ i, 0 < (s.part i).rk → c i = d i) :
    s.chargeFlag c = s.chargeFlag d := by
  let := Fintype.ofFinite ι
  rw [← dist_eq_zero, dist_chargeFlag, size_chargeFlag]
  have : ∑ i, (s.part i).rk * (c - d) i ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (s.part i).rk_nonneg.eq_or_lt with hr | hr
    · rw [← hr, zero_mul]
    · simp [h i hr]
  rw [this, Real.sqrt_zero]

theorem width_congr (x : s.total.Flag) {c d : ι → ℝ}
    (h : ∀ i, 0 < (s.part i).rk → c i = d i) :
    s.width x c = s.width x d := by
  have h' : s.chargeFlag (-c) = s.chargeFlag (-d) :=
    s.chargeFlag_congr fun i hi => congrArg Neg.neg (h i hi)
  rw [width, width, s.chargeFlag_congr h, h']

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
