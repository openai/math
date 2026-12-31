module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-dimensional random threshold rounding

Average downshift scale normalized to [0,1). Positive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open MeasureTheory Set
namespace Jitter

/-- Unit rounding. -/
def down (x t : ℝ) : ℝ := ⌊x - t⌋₊


lemma floor_mono_real : Monotone (fun u : ℝ => (⌊u⌋₊ : ℝ)) :=
  fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h)

@[fun_prop]
lemma measurable_down : Measurable (fun p : ℝ × ℝ => down p.1 p.2) :=
  floor_mono_real.measurable.comp (measurable_fst.sub measurable_snd)

lemma down_nonneg (x t : ℝ) : 0 ≤ down x t := Nat.cast_nonneg _

lemma down_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : down x t ≤ x :=
  le_trans (floor_mono_real (sub_le_self x ht)) (Nat.floor_le hx)

lemma sub_down_lt {x t : ℝ} (ht : t ≤ 1) : x - down x t < 2 := by
  unfold down
  linarith [Nat.lt_floor_add_one (x - t)]

abbrev coin : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure coin := ⟨by simp [coin]⟩

lemma integrable_down {x : ℝ} (hx : 0 ≤ x) : Integrable (down x) coin := by
  have m := measurable_down.comp (measurable_const (a:=x) |>.prodMk measurable_id')
  apply Integrable.of_bound m.aestronglyMeasurable x
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (down_nonneg _ _)] using down_le hx ht.1.le


lemma integral_down (x : ℝ) : ∫ t, down x t ∂coin = max (x - 1) 0 := by
  rcases le_total x 1 with hx|hx
  · rw [max_eq_right (by linarith)]
    apply integral_eq_zero_of_ae
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    simp [down, Nat.floor_eq_zero.mpr (show x - t < 1 by linarith [ht.1])]
  let n := ⌊x - 1⌋₊
  have hn := Nat.floor_le (show 0 ≤ x - 1 by linarith)
  have hn' := Nat.lt_floor_add_one (x - 1)
  let I := Ioc (0 : ℝ) (x - 1 - n)
  calc
    _ = ∫ t, (n : ℝ) + I.indicator (fun _ => (1 : ℝ)) t ∂coin := by
        apply integral_congr_ae
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have h0 : 0 ≤ x - t := by linarith [ht.2]
        dsimp only [down]
        by_cases ha : t ∈ I
        · rw [indicator_of_mem ha]
          change _ = (n:ℝ)+1
          have h := ha.2
          norm_cast
          rw [Nat.floor_eq_iff h0]
          push_cast
          constructor <;> linarith [ht.1]
        · rw [indicator_of_notMem ha, add_zero]
          have h : ¬t ≤ x - 1 - n := fun hh => ha ⟨ht.1, hh⟩
          rw [Nat.cast_inj, Nat.floor_eq_iff h0]
          constructor <;> linarith [ht.2]
    _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioc)]
        rw [integral_const]
        unfold coin I
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr
          (Ioc_subset_Ioc_right (by linarith))]
        simp [max_eq_left (show 0 ≤ x - 1 by linarith),
          max_eq_left (show 0 ≤ x - 1 - n by linarith)]

lemma integral_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ t, |down x t - down y t| ∂coin ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge h)
  have e t : 0 ≤ down x t - down y t :=
    sub_nonneg.mpr (floor_mono_real (by linarith))
  simp_rw [abs_of_nonneg (e _)]
  rw [integral_sub (integrable_down hx) (integrable_down hy), integral_down, integral_down,
    abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total 0 (x-1) with z|z
  · rw [max_eq_left z]
    linarith [le_max_left (y-1) 0]
  · rw [max_eq_right z]
    linarith [le_max_right (y-1) 0]

def roll (δ x t : ℝ) : ℝ := δ * down (x / δ) t

lemma measurable_roll {X : Type*} [MeasurableSpace X] (δ : ℝ)
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => roll δ (f x) (g x)) :=
  by
    have m := measurable_down.comp ((hf.div_const δ).prodMk hg)
    exact (measurable_const (a:=δ)).mul m

lemma roll_nonneg {δ : ℝ} (h : 0 < δ) (x t : ℝ) : 0 ≤ roll δ x t :=
  mul_nonneg h.le (down_nonneg _ _)

lemma roll_le {δ x t : ℝ} (h : 0 < δ) (hx : 0 ≤ x) (ht : 0 ≤ t) : roll δ x t ≤ x :=
  (le_div_iff₀' h).mp (down_le (by positivity) ht)

lemma lt_roll {δ x t : ℝ} (h : 0 < δ) (ht : t ≤ 1) :
    x < roll δ x t + 2 * δ := by
  unfold roll
  have := (div_lt_iff₀ h).mp (sub_lt_iff_lt_add.mp (sub_down_lt (x:=x/δ) ht))
  linarith

lemma finite_roll {δ : ℝ} (h : 0 < δ) {X : Type*} {f : X → ℝ}
    {B} (hb : ∀ x, f x ≤ B) (t : ℝ) :
    (range (fun x => roll δ (f x) t)).Finite := by
  refine ((finite_Iic ⌊B/δ - t⌋₊).image fun n : ℕ => δ * (n:ℝ)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨⌊f x / δ - t⌋₊, Nat.floor_mono
    (sub_le_sub_right (div_le_div_of_nonneg_right (hb _) h.le) _), rfl⟩

lemma integral_roll {δ x y : ℝ} (h : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ t, |roll δ x t - roll δ y t| ∂coin ≤ |x-y| := by
  simp only [roll, ← mul_sub, abs_mul, abs_of_pos h, integral_const_mul]
  rw [← le_div_iff₀' h]
  simpa [← sub_div, abs_div, abs_of_pos h] using
    integral_gap (show 0 ≤ x/δ by positivity) (show 0 ≤ y/δ by positivity)

end Jitter
end OAI.NumberTheory.Langlands.BlochKato
