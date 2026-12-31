module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Shifted Euler characteristic

Basic properties of `R.chi w`, including formulas for subobjects,
tensor products and neutrals.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {X Y Z : R.C} (w : ℝ)

theorem chi_exact {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    R.chi w Y = R.chi w X + R.chi w Z := by
  unfold chi
  rw [R.deg_exact h, R.rk_exact h, mul_add, add_add_add_comm]

theorem chi_iso (e : IsoA X Y) : R.chi w X = R.chi w Y := by
  rw [chi, chi, R.deg_iso e, R.rk_iso e]

@[simp] theorem chi_zero : R.chi w 0 = 0 := by simp [chi]

@[simp] theorem chi_bip (X Y : R.C) : R.chi w (bip X Y) = R.chi w X + R.chi w Y :=
  R.chi_exact w (bip.short_inl ..)

@[simp] theorem chi_unit : R.chi w (tUnit R.C) = w := by simp [chi]

theorem chi_of_torsion (X : R.C) [IsTorsion X] : R.chi w X = R.deg X := by simp [chi]

theorem chi_add (v : ℝ) (X : R.C) :
    R.chi (w + v) X = R.chi w X + v * R.rk X := by
  rw [chi, chi, add_mul, add_assoc]

theorem chi_sub_chi (v : ℝ) (X : R.C) :
    R.chi w X - R.chi v X = (w - v) * R.rk X := by
  rw [chi, chi, add_sub_add_left_eq_sub, sub_mul]

theorem chi_mono {v w : ℝ} (h : v ≤ w) (X : R.C) : R.chi v X ≤ R.chi w X :=
  add_le_add_right (mul_le_mul_of_nonneg_right h (R.rk_nonneg X)) _

@[simp] theorem chi_bot (X : R.C) : R.chi w (⊥ : Sb X).obj = 0 := by simp [chi]

@[simp] theorem chi_top (X : R.C) : R.chi w (⊤ : Sb X).obj = R.chi w X := by simp [chi]

theorem chi_quot (U : Sb X) : R.chi w U.quot = R.chi w X - R.chi w U.obj :=
  eq_sub_of_add_eq' (R.chi_exact w U.short).symm

theorem chi_range_of_monic {f : Mor X Y} (hf : f.Monic) :
    R.chi w f.range.obj = R.chi w X := by
  rw [chi, chi, R.deg_range_of_monic hf, R.rk_range_of_monic hf]

theorem chi_push_of_monic {f : Mor X Y} (hf : f.Monic) (U : Sb X) :
    R.chi w (f.push U).obj = R.chi w U.obj := by
  rw [chi, chi, R.deg_push_of_monic hf, R.rk_push_of_monic hf]

theorem chi_push (f : Mor X Y) (U : Sb X) :
    R.chi w (f.push U).obj = R.chi w U.obj - R.chi w (U ⊓ f.ker).obj := by
  unfold chi
  rw [R.deg_push, R.rk_push, mul_sub, sub_add_sub_comm]

theorem chi_proj_push (U V : Sb X) :
    R.chi w (V.proj.push U).obj = R.chi w U.obj - R.chi w (U ⊓ V).obj := by
  rw [R.chi_push, Sb.ker_proj]

theorem chi_pull (f : Mor X Y) (V : Sb Y) :
    R.chi w (f.pull V).obj = R.chi w f.ker.obj + R.chi w (V ⊓ f.range).obj := by
  unfold chi
  rw [R.deg_pull, R.rk_pull, mul_add, add_add_add_comm]

theorem chi_pull_of_epic {f : Mor X Y} (hf : f.Epic) (V : Sb Y) :
    R.chi w (f.pull V).obj = R.chi w f.ker.obj + R.chi w V.obj := by
  rw [R.chi_pull, hf.range, inf_top_eq]

theorem chi_sup_add_chi_inf (U V : Sb X) :
    R.chi w (U ⊔ V).obj + R.chi w (U ⊓ V).obj = R.chi w U.obj + R.chi w V.obj := by
  unfold chi
  rw [add_add_add_comm, R.deg_sup_add_deg_inf, ← mul_add,
    R.rk_sup_add_rk_inf, mul_add, add_add_add_comm]

theorem chi_tensor (v : ℝ) (X Y : R.C) [IsBundle X] :
    R.chi (w + v) (X ⊗ₒ Y) = R.chi w X * R.rk Y + R.rk X * R.chi v Y := by
  unfold chi
  rw [R.deg_tensor, R.rk_tensor, add_comm (R.rk X * _), add_mul, mul_left_comm v,
    add_add_add_comm, ← mul_assoc w, add_mul, mul_add]

theorem chi_tensor_right (v : ℝ) (X Y : R.C) [IsBundle Y] :
    R.chi (w + v) (X ⊗ₒ Y) = R.chi w X * R.rk Y + R.rk X * R.chi v Y := by
  rw [R.chi_iso _ (tBraid ..), add_comm w, R.chi_tensor, add_comm, mul_comm, mul_comm (R.chi v _)]

namespace NeutralObj

variable {R}

theorem chi (h : NeutralObj X) : R.chi w X = w * R.rk X := by rw [Arith.chi, h.deg, zero_add]

theorem chi_tensor (h : NeutralObj X) (Y : R.C) :
    R.chi w (X ⊗ₒ Y) = R.rk X * R.chi w Y := by
  have := h.isBundle
  simpa only [h.chi, zero_mul, zero_add] using R.chi_tensor 0 w X Y

theorem chi_tensor_left (h : NeutralObj Y) (X : R.C) :
    R.chi w (X ⊗ₒ Y) = R.chi w X * R.rk Y := by
  rw [R.chi_iso _ (tBraid ..), h.chi_tensor, mul_comm]

variable {w}

theorem chi_sb_le (h : NeutralObj X) (hw : 0 ≤ w) (U : Sb X) :
    R.chi w U.obj ≤ R.chi w X :=
  add_le_add ((h.nonpos U).trans_eq h.deg.symm) (mul_le_mul_of_nonneg_left (R.rk_le U) hw)

theorem chi_le {U V : Sb X} (h : NeutralObj V.obj) (hw : 0 ≤ w) (hu : U ≤ V) :
    R.chi w U.obj ≤ R.chi w V.obj := by
  have ht := h.chi_sb_le hw (V.incl.pull U)
  rwa [← R.chi_push_of_monic w V.incl_monic, Mor.push_pull, Sb.range_incl,
    inf_eq_left.mpr hu] at ht

end NeutralObj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
