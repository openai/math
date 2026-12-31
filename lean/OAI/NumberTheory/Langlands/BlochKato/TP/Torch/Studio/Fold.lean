module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Data.ZMod.Basic

/-!
# Packing by a circular character

Given a finite difference set, choose a character to a circle of
circumference comparable to its size, putting all nonzero differences
at distance >1 from 0. Rounding down to unit cells loses only bounded
additive error.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℚ V] {ι : Type} [Fintype ι]

private lemma phase {T : ℝ} (hT : Fintype.card ι * 2 < T)
    (z : ι → ℤ) (hz : ∀ i, z i ≠ 0) :
    ∃ t : AddCircle T, ∀ i, 1 < ‖z i • t‖ := by
  let : Fact (0 < T) := ⟨lt_of_le_of_lt (by positivity) hT⟩
  let bad (i : ι) := (fun t : AddCircle T => z i • t) ⁻¹' Metric.closedBall 0 1
  have hi (i : ι) : volume (bad i) ≤ ENNReal.ofReal 2 := by
    rw [show volume (bad i) = volume (Metric.closedBall (0 : AddCircle T) 1) from
      (Measure.measurePreserving_zsmul _ (hz i)).measure_preimage
        measurableSet_closedBall.nullMeasurableSet,
      AddCircle.volume_closedBall, mul_one]
    exact ENNReal.ofReal_le_ofReal (min_le_right ..)
  by_contra! h
  have he : (⋃ i, bad i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := h t
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [bad, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hle := (measure_iUnion_fintype_le volume bad).trans
    (Finset.sum_le_sum (fun i _ => hi i))
  rw [he, AddCircle.measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle
  exact hT.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle)

private lemma circle {T : ℝ} (hT : Fintype.card ι * 2 < T)
    (v : ι → V) (hv : ∀ i, v i ≠ 0) :
    ∃ f : V →+ ℝ, ∀ i, 1 < ‖(f (v i) : AddCircle T)‖ := by
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => g (v i))
  choose z hz using hb
  have hi (i) : (z i : ℚ) = (b : ℤ) * g (v i) := by
    simpa only [zsmul_eq_mul, eq_intCast] using hz i
  have hn (i) : z i ≠ 0 := by
    apply Int.cast_ne_zero (α := ℚ) |>.mp
    rw [hi]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)) (hg i)
  obtain ⟨t, ht⟩ := phase hT z hn
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
  let f : V →+ ℝ := {
    toFun x := (((b : ℤ) * g x : ℚ) : ℝ) * r
    map_zero' := by simp
    map_add' := by intros; simp [mul_add, add_mul] }
  refine ⟨f, fun i => ?_⟩
  have he : f (v i) = z i • r := by
    change (((b : ℤ) * g (v i) : ℚ) : ℝ) * r = _
    rw [← hi, Rat.cast_intCast, zsmul_eq_mul]
  rw [he, AddCircle.coe_zsmul]
  exact ht i

private lemma cell_hit (x y : ℝ) (n : ℕ) (h : (⌊x⌋ : ZMod n) = ⌊y⌋) :
    ‖((x - y : ℝ) : AddCircle (n : ℝ))‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (⌊x⌋ - ⌊y⌋) n).mp
    (by rw [Int.cast_sub, h, sub_self])
  have eq : k • (n : ℝ) = (⌊x⌋ : ℝ) - ⌊y⌋ := by
    rw [zsmul_eq_mul, mul_comm]; exact_mod_cast hk.symm
  have hle : ‖((x - y - k • (n : ℝ) : ℝ) : AddCircle (n : ℝ))‖ ≤ 1 := by
    apply le_trans QuotientAddGroup.norm_mk_le_norm
    rw [Real.norm_eq_abs, eq, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  rwa [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, sub_zero] at hle

private lemma carry (x y : ℝ) (n : ℕ) :
    (⌊x+y⌋ : ZMod n) - (⌊x⌋ + (⌊y⌋ : ZMod n)) ∈ ({0, 1} : Set (ZMod n)) := by
  have h₀ := Int.le_floor_add x y
  have h₁ : ⌊x+y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  rcases (show ⌊x+y⌋ = ⌊x⌋ + ⌊y⌋ ∨ ⌊x+y⌋ = ⌊x⌋ + ⌊y⌋ + 1 by omega) with h | h
  · simp [h]
  · simp [h]

theorem perfect_fold (D : Finset V) (n : ℕ) (hn : D.card * 2 < n) :
    ∃ f : V → ZMod n,
      (∀ x y, f (x + y) - (f x + f y) ∈ ({0, 1} : Set _)) ∧
      (∀ x y, x - y ∈ D → f x = f y → x = y) := by
  classical
  have ht : Fintype.card ↥(D.erase 0) * 2 < (n : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Finset.card_erase_le ..)) hn
  obtain ⟨g, hg⟩ := circle ht (fun i => i.val)
    (fun i => (Finset.mem_erase.mp i.property).1)
  refine ⟨fun x => ⌊g x⌋, fun x y => ?_, fun x y h h' => ?_⟩
  · beta_reduce
    rw [map_add]
    exact carry ..
  · by_contra hne
    apply (hg ⟨x - y, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, h⟩⟩).not_ge
    change ‖(g (x - y) : AddCircle (n : ℝ))‖ ≤ 1
    rw [map_sub]
    exact cell_hit _ _ _ h'

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
