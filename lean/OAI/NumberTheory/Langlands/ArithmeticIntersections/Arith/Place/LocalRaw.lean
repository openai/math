module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.Weight.BTWeight
import Mathlib.Tactic.Ring

/-!
# The uncompleted local metric system

The lattice space, measured in probability units (divide rank by row dimension).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : Row R.B}

abbrev Raw (v : R.Place) (A : Row R.B) := Weight A.dimPos⁻¹ (v.Lat A.bdl)

namespace Raw

def act (e : A.Iso B) (x : v.Raw A) : v.Raw B := ⟨Lat.act e.toIsoA x.val⟩
def sum (h : A.Same B) (x : v.Raw A) (y : v.Raw B) : v.Raw h.sum := ⟨x.val.bip y.val⟩
def mul (x : v.Raw A) (y : v.Raw B) : v.Raw (A * B) := ⟨x.val.tensor y.val⟩

theorem rank_total (x : v.Raw A) : A.dim * Ranked.rk x = Ranked.rk x.val :=
  mul_inv_cancel_left₀ A.dim_ne_zero _

theorem rank_act (e : A.Iso B) (x : v.Raw A) : Ranked.rk (act e x) = Ranked.rk x := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [rank_total, e.dim_eq, rank_total]
  exact Lat.rank_act x.val e.toIsoA

theorem rank_mul (x : v.Raw A) (y : v.Raw B) : Ranked.rk (mul x y) = Ranked.rk x + Ranked.rk y := by
  apply mul_left_cancel₀ (A * B).dim_ne_zero
  rw [rank_total]
  refine (x.val.rank_tensor y.val).trans ?_
  rw [← rank_total, ← rank_total, Row.rank_bdl, Row.rank_bdl, Row.dim_mul]
  ring

theorem gap_total (x y : v.Raw A) : A.dim * gap x y = gap x.val y.val := by
  rw [Weight.gap_eq_mul]
  exact mul_inv_cancel_left₀ A.dim_ne_zero _

theorem gap_shear (x y : v.Raw A) :
    2 * gap (act (.shear (.refl A) (aid _)) (sum .rfl x y)) (sum .rfl x y) = gap x y := by
  apply mul_left_cancel₀ A.dim_ne_zero
  rw [gap_total, ← mul_assoc, mul_two, ← Row.dim_sum (.refl A), gap_total]
  let z := Lat.act (bip.shear (aid A.obj)) (x.val.bip y.val)
  apply x.val.gap_shear y.val z
  rw [show z.form = _ from Lat.form_act .., gen_iso_shear, AF.map_aid]
  rfl

end Raw

/-- Lattices as an LMS (before completion). -/
def raw (v : R.Place) : LMS R.B false where
  Pt := v.Raw
  complete := by simp
  cat := by simp
  mass A := inv_mul_cancel₀ A.dim_ne_zero
  rk_zero A := by rw [Weight.rk_def, Weight.val_zero, Lat.rank_zero, mul_zero]
  act := Raw.act
  sum := Raw.sum
  mul := Raw.mul
  act_refl x := Weight.ext (Lat.act_refl x.val)
  act_trans e f x := Weight.ext (Lat.act_trans x.val e.toIsoA f.toIsoA)
  act_zero e := Weight.ext (Lat.act_zero e.toIsoA)
  act_sum e f _ x y := Weight.ext (Lat.act_bip x.val y.val e.toIsoA f.toIsoA)
  act_sumAssoc _ _ x y z := Weight.ext (Lat.act_assoc x.val y.val z.val)
  act_sumComm _ x y := Weight.ext (Lat.act_swap x.val y.val)
  sum_zero_zero _ := Weight.ext Lat.zero_bip_zero
  act_mul e f x y := Weight.ext (Lat.act_tensor x.val y.val e.toIsoA f.toIsoA)
  act_mulAssoc x y z := Weight.ext (Lat.act_tAssoc x.val y.val z.val)
  act_mulComm x y := Weight.ext (Lat.act_tBraid x.val y.val)
  act_oneMul x := Weight.ext (Lat.act_tLUnit x.val)
  act_mulOne x := Weight.ext (Lat.act_tRUnit x.val)
  act_sumMul _ x y z := Weight.ext (Lat.act_bipTensor x.val y.val z.val)
  act_mulSum _ x y z := Weight.ext (Lat.act_tensorBip x.val y.val z.val)
  mul_zero_zero _ _ := Weight.ext Lat.zero_tensor_zero
  rk_act := Raw.rank_act
  act_shift e x t := Weight.ext (Lat.act_shift x.val e.toIsoA t)
  act_mono e x y h := Lat.act_mono e.toIsoA (Weight.val_le.mpr h)
  rk_sum _ x y := by
    rw [Raw.rank_total, Raw.rank_total, Raw.rank_total]
    exact Lat.rank_bip x.val y.val
  sum_shift _ x y t := Weight.ext (Lat.bip_shift x.val y.val t)
  sum_sup _ x x' y y' := Weight.ext (Lat.sup_bip x.val x'.val y.val y'.val)
  rk_mul := Raw.rank_mul
  shift_mul x y t := Weight.ext (Lat.shift_tensor x.val y.val t)
  mul_sup_left x x' y := Weight.ext (Lat.sup_tensor x.val x'.val y.val)
  sum_interval {_ _} _ {x x' y z} h k :=
    let ⟨t, ht⟩ := Lat.bip_interval (x := x.val) (x' := x'.val) (y := y.val) (z := z.val) h k
    ⟨⟨t⟩, Weight.ext ht⟩
  gap_shear := Raw.gap_shear

namespace Lat

/-- Reinterpret a lattice in probability units. -/
def inRaw (x : v.Lat A.bdl) : v.raw A := Weight.mk x

def rawEquiv : v.Lat A.bdl ≃ᵤ v.raw A :=
  Weight.valUniformEquiv.symm

theorem bijective_inRaw : Function.Bijective (inRaw (v := v) (A := A)) :=
  rawEquiv.bijective

variable (x x' : v.Lat A.bdl) (y : v.Lat B.bdl)

theorem rank_inRaw : Ranked.rk x.inRaw = Ranked.rk x / A.dim := by rw [div_eq_inv_mul]; rfl

theorem gap_inRaw : gap x.inRaw x'.inRaw = gap x x' / A.dim := by
  rw [div_eq_inv_mul]
  exact Weight.gap_eq_mul (c := A.dimPos⁻¹) ⟨x⟩ ⟨x'⟩

theorem dist_inRaw : dist x.inRaw x'.inRaw = dist x x' / √A.dim := by
  rw [div_eq_inv_mul, ← Real.sqrt_inv]
  exact Weight.dist_eq (c := A.dimPos⁻¹) ⟨x⟩ ⟨x'⟩

theorem inRaw_le : x.inRaw ≤ x'.inRaw ↔ x ≤ x' := Iff.rfl

theorem inRaw_zero : (0 : v.Lat A.bdl).inRaw = 0 := rfl
theorem inRaw_shift (t : ℝ) : (BT.shift x t).inRaw = BT.shift x.inRaw t := rfl
theorem inRaw_sup : (x ⊔ x').inRaw = x.inRaw ⊔ x'.inRaw := rfl
theorem inRaw_inf : (x ⊓ x').inRaw = x.inRaw ⊓ x'.inRaw := rfl

theorem act_inRaw (e : A.Iso B) :
    v.raw.act e x.inRaw = inRaw (act (B := B.obj) e.toIsoA x) := rfl

theorem sum_inRaw (h : A.Same B) :
    v.raw.sum h x.inRaw y.inRaw = inRaw (x.bip y) := rfl

theorem mul_inRaw : v.raw.mul x.inRaw y.inRaw = inRaw (x.tensor y) := rfl

end Lat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
