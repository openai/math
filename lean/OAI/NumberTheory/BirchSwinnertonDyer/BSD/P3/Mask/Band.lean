module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
import Mathlib.Tactic.Linarith

/-!
# Affine contraction parameters of a mask
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

/-- Range of affine contractions about centers on distinguished axes.

Unused entries outside the active axes are harmless; having total functions
simplifies applicability to arbitrary lists of blocks.
-/
@[ext]
structure Band where
  slope : Slope
  hi_le : slope.hi ≤ 1
  center : ℝ → Arc

namespace Band

variable (B : Band) {δ : ℝ}

theorem lo_le : B.slope.lo ≤ 1 := B.slope.le.trans B.hi_le

def Thin (δ : ℝ) : Prop :=
  B.slope.length ≤ δ ∧ ∀ i, (1 - B.slope.lo) * (B.center i).length ≤ δ

/-- All the final masks supplied for motion have this narrow slope range. -/
def Narrow : Prop := B.slope.hi < 1.01 * B.slope.lo

instance : One Band := ⟨⟨1, le_rfl, fun _ => ⊤⟩⟩
@[simp] theorem one_slope : (1 : Band).slope = 1 := rfl
@[simp] theorem one_center (i) : (1 : Band).center i = ⊤ := rfl
theorem thin_one (h : 0 ≤ δ) : (1 : Band).Thin δ := by simp [Thin,h]
theorem narrow_one : (1 : Band).Narrow := by norm_num [Narrow]

theorem narrow_of_short (h : B.slope.length < B.slope.lo / 100) : B.Narrow := by
  unfold Narrow
  unfold Slope.length at h
  linarith

/-- Chosen affine contraction (we use the left endpoint). -/
def contract (i x : ℝ) : ℝ :=
  B.slope.lo * x + (1 - B.slope.lo) * (B.center i).l

@[simp] theorem contract_one (i x) : (1 : Band).contract i x = x := by simp [contract]

theorem le_contract (i x) : B.slope.lo * x ≤ B.contract i x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr B.lo_le) (B.center i).nonneg)

theorem le_one_sub_contract (i x) :
    B.slope.lo * (1 - x) ≤ 1 - B.contract i x := by
  unfold contract
  linarith only [mul_nonneg (sub_nonneg.mpr B.lo_le)
    (sub_nonneg.mpr (B.center i).l_le_one)]

theorem contract_nonneg (i) {x} (h : 0 ≤ x) : 0 ≤ B.contract i x :=
  (mul_nonneg B.slope.pos.le h).trans (B.le_contract ..)

theorem contract_le (i) {x} (h : x ≤ 1) : B.contract i x ≤ 1 :=
  sub_nonneg.mp ((mul_nonneg B.slope.pos.le (sub_nonneg.mpr h)).trans
    (B.le_one_sub_contract ..))

theorem contract_sub (i x y) :
    B.contract i x - B.contract i y = B.slope.lo * (x-y) := by
  simp [contract,mul_sub]

variable {B}

theorem Narrow.ratio {a b : ℝ} (h : B.Narrow) (ha : a ∈ B.slope) (hb : b ∈ B.slope) :
    b < 1.01 * a :=
  lt_of_lt_of_le (hb.2.trans_lt h)
    (mul_le_mul_of_nonneg_left ha.1 (by norm_num))

namespace Thin

theorem mono {δ'} (h : B.Thin δ) (he : δ ≤ δ') : B.Thin δ' :=
  ⟨h.1.trans he, fun i => (h.2 i).trans he⟩

theorem nonneg (h : B.Thin δ) : 0 ≤ δ := B.slope.length_nonneg.trans h.1

theorem slope_error (h : B.Thin δ) {θ} (hθ : θ ∈ B.slope) :
    θ - B.slope.lo ≤ δ :=
  (sub_le_sub_right hθ.2 _).trans h.1

theorem center_error (h : B.Thin δ) (i) {θ} (hθ : θ ∈ B.slope) :
    (1-θ) * (B.center i).length ≤ δ :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left hθ.1 _) (B.center i).length_pos.le).trans
    (h.2 i)

/-- A true endpoint differs from its nominal move by at most 2δ. -/
theorem contract_error (h : B.Thin δ) {i} {θ} (hθ : θ ∈ B.slope)
    {c} (cl : (B.center i).l ≤ c) (cr : c ≤ (B.center i).r)
    {x} (xl : 0 ≤ x) (xr : x ≤ 1) :
    |B.contract i x - (θ * x + (1 - θ) * c)| ≤ 2 * δ := by
  have hθ' := sub_nonneg.mpr hθ.1
  have ha := mul_le_mul_of_nonneg_left (show x - c ≤ 1 from
    sub_le_self _ ((B.center i).nonneg.trans cl) |>.trans xr) hθ'
  have hb := mul_le_mul_of_nonneg_left (show c - x ≤ 1 from
    (sub_le_self _ xl).trans (cr.trans (B.center i).le_one)) hθ'
  have hc : 0 ≤ (1 - B.slope.lo) * (c - (B.center i).l) :=
    mul_nonneg (sub_nonneg.mpr B.lo_le) (sub_nonneg.mpr cl)
  have hd : (1 - B.slope.lo) * (c - (B.center i).l) ≤ δ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right cr _) (sub_nonneg.mpr B.lo_le)).trans
      (h.2 i)
  unfold contract
  exact abs_le.mpr ⟨by linarith only [ha, hd, h.slope_error hθ],
    by linarith only [hb, hc, h.nonneg, h.slope_error hθ]⟩

end Thin
end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
