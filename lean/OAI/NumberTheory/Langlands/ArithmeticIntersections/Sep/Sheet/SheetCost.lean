module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Witness
import Mathlib.RingTheory.Valuation.Integral

/-!
# Scalar costs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet

open Filter Blk
open scoped Ac Classical

variable {F : Type} [Field F] (S : Sheet F)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R R' T T' C C' : Type}

lemma abs_le_one (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    {x : F} (h : IsIntegral ℤ x) : v x ≤ 1 := by
  let w : Valuation F NNReal := {
    toFun y := ⟨v y, v.nonneg y⟩
    map_zero' := Subtype.ext (map_zero v)
    map_one' := Subtype.ext (map_one v)
    map_mul' _ _ := Subtype.ext (map_mul v ..)
    map_add_le_max' := hv
  }
  exact (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp h.tower_top

variable (K : ℕ+) {x y : F}

@[simp] lemma log_one : S.log K 1 = 0 := by simp [log]

lemma log_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    S.log K (x*y) = S.log K x + S.log K y := by
  simp [log, Real.log_mul ((S.abs K).pos hx).ne' ((S.abs K).pos hy).ne', mul_add]

lemma log_mono (hx : x ≠ 0) (h : S.abs K x ≤ S.abs K y) : S.log K x ≤ S.log K y :=
  mul_le_mul_of_nonneg_left (Real.log_le_log ((S.abs K).pos hx) h) (S.pos K).le

lemma log_nonpos (hx : x ≠ 0) (h : IsIntegral ℤ x) : S.log K x ≤ 0 :=
  (S.log_one K) ▸ S.log_mono K hx (by rw [map_one]; exact abs_le_one _ (S.nonarch K) h)

open Tensor in
lemma charge_zero : (S.tariff K).charge 0 = ⊥ := by
  simp [tariff, Tariff.charge, Tariff.scale, Tariff.abs, wlog]
  exact WithBot.mul_bot (by exact_mod_cast (S.pos K).ne')

open Tensor in
lemma charge (hx : x ≠ 0) : (S.tariff K).charge x = S.log K x := by
  simp [tariff, Tariff.charge, Tariff.scale, Tariff.abs, wlog, (S.abs K).pos hx, log]

lemma log_add_le {d : ℝ}
    (hx : x ≠ 0 → S.log K x ≤ d) (hy : y ≠ 0 → S.log K y ≤ d)
    (h : x+y ≠ 0) : S.log K (x+y) ≤ d := by
  rcases eq_or_ne x 0 with rfl | a
  · rw [zero_add] at h ⊢; exact hy h
  rcases eq_or_ne y 0 with rfl | b
  · rw [add_zero]; exact hx a
  rcases le_max_iff.mp (S.nonarch K x y) with h' | h'
  · exact (S.log_mono K h h').trans (hx a)
  · exact (S.log_mono K h h').trans (hy b)

lemma log_sum_le {ι : Type*} {d : ℝ} {f : ι → F} (s : Finset ι)
    (hf : ∀ i, f i ≠ 0 → S.log K (f i) ≤ d) :
    (∑ i ∈ s, f i) ≠ 0 → S.log K (∑ i ∈ s, f i) ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.log_add_le K (hf a) ih

lemma eventual_log_le [CharZero F] {R C : ℕ+ → Type} {M : ∀ K, Matrix (R K) (C K) F}
    {r : GrowthRate} (hm : MatBD r M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in S.U, ∀ i j, M K i j ≠ 0 → S.log K (M K i j) ≤ ε := by
  obtain ⟨d,hd⟩ := hm.denom
  have dn : (d.val : F) ≠ 0 := by exact_mod_cast d.pos.ne'
  filter_upwards [(S.tiny d).eventually (gt_mem_nhds hε)] with K he
  intro i j hij
  rw [← inv_mul_cancel_left₀ dn (M K i j),
    S.log_mul K (inv_ne_zero dn) (mul_ne_zero dn hij)]
  exact (add_le_of_nonpos_right (S.log_nonpos K (mul_ne_zero dn hij) (hd ..))).trans he.le

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
