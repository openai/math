module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Ready
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations

/-!
# Evaluations of J used in linearization

In particular we compute J on the diagonal lamp and establish a Lipschitz
bound with respect to rank distance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands

open LMS
variable {C : Ac.{0}} [Tensor C] [Rows C] {G L : LMS C} {A : Row C}

def JLamp (R : G.Solar L) : Prop :=
  ∀ {A} (a : Lamp (G A)) (z : L A) {w : ℝ}, 0 < w → 0 ≤ z → z ≤ shift 0 w →
    R.J a.val z = rk (R (dilate w a.val) ⊓ z)

abbrev sh (A : Row C) : (Row.Same.refl A).sum.Iso (Row.Same.refl A).sum :=
  .shear .rfl (aid _)

def diagonal (G : LMS C) (A : Row C) : Lamp (G (Row.Same.refl A).sum) :=
  G.lampAct (sh A) (G.lampSum .rfl ⊤ ⊥)

theorem twice_rk_axis (x : L A) : 2 * rk (L.sum (.refl A) x 0) = rk x := by
  have h := L.rk_sum (.refl A) x 0
  simp only [Row.dim_sum, L.rk_zero] at h
  apply mul_left_cancel₀ A.dim_ne_zero
  linarith only [h]

theorem twice_rk_diagonal : 2 * rk (diagonal G A).val = 1 := by
  rw [diagonal, val_lampAct, val_lampSum, Lamp.val_top, Lamp.val_bot,
    rk_act, twice_rk_axis]
  simp [rk_shift]

theorem diagonal_inf {x y z : L A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ z) (hy' : y ≤ z) :
    2 * rk (L.act (sh A) (L.sum .rfl z 0) ⊓ L.sum .rfl x y) = rk (x ⊓ y) := by
  let d (t : L A) := L.act (sh A) (L.sum .rfl t 0)
  change 2 * rk (d z ⊓ L.sum .rfl x y) = _
  have h₀ : d z ⊓ L.sum .rfl x z = d x := by
    unfold d
    rw [← (L.shear_sum_eq_iff x z).mpr hx', ← act_inf, ← sum_inf,
      inf_eq_right.mpr hx', inf_eq_left.mpr (hx.trans hx')]
  have h₁ : d x ⊔ L.sum .rfl 0 y = L.act (sh A) (L.sum .rfl x y) := by
    unfold d
    rw [← (L.shear_sum_eq_iff 0 y).mpr hy, ← act_sup, ← sum_sup,
      sup_eq_left.mpr hx, sup_eq_right.mpr hy]
  have h₂ : 2 * gap (d x) (L.sum .rfl x y) = gap x y := by
    have e : L.sum .rfl 0 y ≤ L.sum .rfl x y := L.sum_mono _ hx le_rfl
    rw [← L.gap_shear x y, ← h₁, gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr e]
  rw [gap, gap] at h₂
  have e : L.sum .rfl x y ≤ L.sum .rfl x z := L.sum_mono _ le_rfl hy'
  rw [← inf_eq_right.mpr e, ← inf_assoc, h₀]
  have : 2 * rk (d x) = rk x := by unfold d; rw [rk_act, twice_rk_axis]
  linarith only [this, h₂]

theorem common_shift {x y : L A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    ∃ t w : ℝ, 0 < w ∧ 0 ≤ shift x t ∧ 0 ≤ shift y t ∧
      shift x t ≤ shift 0 w ∧ shift y t ≤ shift 0 w := by
  obtain ⟨l, hl⟩ := (hx.inf hy).lower
  obtain ⟨u, hu⟩ := (hx.sup hy).upper
  rw [shift_le_iff, shift_inf, le_inf_iff] at hl
  have h : shift (x ⊔ y) (-l) ≤ shift 0 (max 1 (u + -l)) :=
    (shift_mono_left _ hu).trans (by
      simpa using shift_mono_right (0 : L A) (le_max_right 1 (u + -l)))
  rw [shift_sup, sup_le_iff] at h
  exact ⟨_, _, zero_lt_one.trans_le (le_max_left ..), hl.1, hl.2, h⟩

variable [G.Cone]

theorem recv_diagonal (R : G.Solar L) {t : ℝ} (ht : 0 ≤ t) :
    R (dilate t (diagonal G A).val) = L.act (sh A) (L.sum .rfl (shift 0 t) 0) := by
  rw [diagonal, val_lampAct, val_lampSum, Lamp.val_top, Lamp.val_bot,
    ← act_dilate, ← sum_dilate, dilate_shift _ ht, dilate_zero,
    mul_one, R.map_act, R.map_sum, R.map_shift, R.map_zero]

theorem recv_rank (R : G.Solar L) {t : ℝ} (ht : 0 ≤ t) (x : G A) :
    rk (R (dilate t x)) = t * rk x := by
  rw [R.rk_map]
  simpa using rk_dilate x ht

theorem recv_bounds (R : G.Solar L) {t : ℝ} (ht : 0 ≤ t) (a : Lamp (G A)) :
    0 ≤ R (dilate t a.val) ∧ R (dilate t a.val) ≤ shift 0 t := by
  constructor
  · simpa using R.monotone _ (BTCone.dilate_mono t a.nonneg)
  · simpa [dilate_shift _ ht, R.map_shift] using R.monotone _ (BTCone.dilate_mono t a.le_one)

namespace JLamp

variable [JTheory.{0}] {R : G.Solar L} (j : JLamp R)

include j

theorem J_diagonal {x y : L A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    2 * R.J (diagonal G A).val (L.sum .rfl x y) = rk (x ⊓ y) := by
  obtain ⟨t, w, hw, hx₀, hy₀, hx₁, hy₁⟩ := common_shift hx hy
  have h := diagonal_inf hx₀ hy₀ hx₁ hy₁
  rw [← recv_diagonal R hw.le, ← j _ _ hw, sum_shift, R.laws.J_shift_right,
    ← shift_inf, rk_shift, L.mass] at h
  · linear_combination h - t * twice_rk_diagonal (G := G) (A := A)
  · simpa using L.sum_mono .rfl hx₀ hy₀
  · simpa [L.sum_shift] using L.sum_mono .rfl hx₁ hy₁

theorem cross {x y : L A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) (hxy : x ≤ y)
    {a b : Lamp (G A)} (hab : a ≤ b) :
    R.J a.val y - R.J a.val x ≤ R.J b.val y - R.J b.val x := by
  obtain ⟨t, w, hw, hx₀, hy₀, hx₁, hy₁⟩ := common_shift hx hy
  let u := R (dilate w a.val)
  let v := R (dilate w b.val)
  have huv : u ≤ v := R.monotone _ (BTCone.dilate_mono w hab)
  have g := rk_sup_add_rk_inf (u ⊓ shift y t) (v ⊓ shift x t)
  have e : (u ⊓ shift y t) ⊔ (v ⊓ shift x t) ≤ v ⊓ shift y t :=
    sup_le (inf_le_inf_right _ huv) (inf_le_inf_left _ (shift_mono_left _ hxy))
  rw [inf_inf_inf_comm, inf_eq_left.mpr huv,
    inf_eq_right.mpr (shift_mono_left t hxy)] at g
  have h : R.J a.val (shift y t) - R.J a.val (shift x t) ≤
      R.J b.val (shift y t) - R.J b.val (shift x t) := by
    rw [j _ _ hw hy₀ hy₁, j _ _ hw hx₀ hx₁, j _ _ hw hy₀ hy₁, j _ _ hw hx₀ hx₁]
    linarith only [g, rk_mono e]
  simpa [R.laws.J_shift_right] using h

variable [∀ A, LampOK (G A)]

theorem variation : Variation R where
  zero := R.laws.J_zero_right
  lip hx hy _ bounds a b := by
    have h₀ := j.cross hy (hx.shift _) bounds.2 (inf_le_left (a := a) (b := b))
    have h₁ := j.cross (hx.shift _) hy bounds.1 (inf_le_right (a := a) (b := b))
    simp only [R.laws.J_shift_right, rk_lamp_val] at h₀ h₁
    rw [rdist, gap, gap, inf_comm b a]
    linarith only [h₀, h₁]

end JLamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
