module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathScroll
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KitBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.Probability.Langlands.Call

/-!
# Trivial bath calculus of a measured tensor category
-/

open MeasureTheory
open scoped OAI.NumberTheory.Langlands.Ac

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands Probability.Langlands

variable (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

/-- No bounds on objects or arrows. -/
@[expose] public def kit : Kit C := by
  refine' {
    rank := len C
    fits := fun _ s ↦ 0 ≤ s
    Free := fun _ ↦ True
    Cap := ℝ
    cost := 0
    Pays := fun _ {_ _} _ ↦ True
    rank_nonneg := (len C).nonneg
    rank_zero := (len C).zero
    rank_bip := (len C).bip
    rank_unit := len_tUnit _
    rank_tensor := len_tObj
    zero_of_rank := ?_
    fits_mono := fun h h' ↦ h.trans h'
    fits_zero := le_rfl
    fits_bip := fun h _ ↦ h
    fits_unit := le_rfl
    fits_tensor := fun h h' ↦ add_nonneg h h'
    cost_nonneg := fun _ ↦ le_refl 0
    exists_pays := fun _ ↦ ⟨0, trivial⟩
    .. }
  · exact fun {X} ↦ len_faithful C X
  all_goals intros; simp

/-- Vertical law: arrow rank at 0. -/
@[expose] public def scroll : Scroll C where
  law _ _ f := ENNReal.ofReal ((len C).rk f) • Measure.dirac 0


public theorem good (X : C) : (kit C).good X := ⟨0, le_rfl⟩

variable {C}

omit [TensorMeasured C] in
public theorem scroll_call (A B : Dress C) (f) (t) :
    callPayoff ((scroll C).law A B f) t = (len C).rk f * max (-t) 0 := by
  simp [scroll, callPayoff_smul_measure, callPayoff_dirac,
    ENNReal.toReal_ofReal ((len _).rk_nonneg _)]

omit [TensorMeasured C] in
lemma scroll_tail (A B : Dress C) (f) (t) :
    tail ((scroll C).law A B f) t = if t < 0 then (len C).rk f else 0 := by
  by_cases h : t < 0 <;> simp [tail, scroll, measureReal_def, h,
    ENNReal.toReal_ofReal ((len _).rk_nonneg _)]

local notation "R" => Length.rk (len C)

omit [Tensor C] [TensorMeasured C] in
lemma split {W X Y Z : C} (f : Mor W X) (g : Mor X Y) (q : Mor Y Z)
    (h : (f ≫ₐ g) ≫ₐ q = 0) :
    R (f ≫ₐ g) + R (g ≫ₐ q) ≤ R g := by
  nth_rw 1 [← (len C).rk_seq_add g q]
  rw [add_comm]
  exact add_le_add le_rfl ((len C).sb_mono
    (le_inf (f.range_seq_le g) (Mor.range_le_ker_iff.mpr h)))

lemma row {X Y D : C} (f : Mor X Y) (g : Mor D (Y ⊗ₒ Y)) {l r}
    (hl : l ≫ₐ g = f ⊗ₐ aid Y) (hr : r ≫ₐ g = aid Y ⊗ₐ f) :
    len C Y ^ 2 - R g ≤ (len C Y - R f)^2 := by
  have h := split l g (f.range.proj ⊗ₐ aid Y) (by rw [hl, ← tMap_seq, f.seq_range_proj]; simp)
  have h' := (len C).rk_seq_le_right r (g ≫ₐ f.range.proj ⊗ₐ aid Y)
  rw [← Mor.seq_assoc, hr, ← tMap_seq] at h'
  rw [hl, rk_tensor_map, Length.rk_aid] at h
  simp [rk_tensor_map] at h'
  have hr' : len C f.range.quot = len C Y - R f :=
    eq_sub_of_add_eq' ((len C).sb_add_quot f.range)
  rw [hr'] at h'
  linarith

lemma col {X Y D : C} (f : Mor X Y) (g : Mor (X ⊗ₒ X) D) {l r}
    (hl : g ≫ₐ l = f ⊗ₐ aid X) (hr : g ≫ₐ r = aid X ⊗ₐ f) :
    len C X ^ 2 - R g ≤ (len C X - R f)^2 := by
  have h := split (f.ker.incl ⊗ₐ aid X) g l (by
    rw [Mor.seq_assoc, hl, ← tMap_seq, f.ker_incl_seq]; simp)
  have h' := (len C).rk_seq_le_left ((f.ker.incl ⊗ₐ aid X) ≫ₐ g) r
  rw [Mor.seq_assoc, hr, ← tMap_seq] at h'
  rw [hl, rk_tensor_map, Length.rk_aid] at h
  simp [rk_tensor_map] at h'
  rw [eq_sub_of_add_eq ((len C).ker_add_rk f)] at h'
  linarith

omit [TensorMeasured C] in
lemma clean (A B : Dress C) (f) : (scroll C).clean A B f := by
  simp [Scroll.clean, scroll_call]

omit [TensorMeasured C] in
lemma iso (A B : Dress C) (f) : (scroll C).isometry A B f :=
  ⟨clean .., clean ..⟩

public theorem scroll_law : (scroll C).Law (kit C) where
  finite _ _ f := by
    simp [scroll]
    constructor; simp
  mass := by
    intro A B _ _ M f g
    simp [scroll, measureReal_def, ENNReal.toReal_ofReal ((len _).rk_nonneg _)]
    exact ((len C).rk_seq_le_left ..).trans ((len C).rk_le_tgt f)
  ceiling := by
    intro A B a b ha hb c f _
    simp [scroll, not_lt.mpr (add_nonneg (add_nonneg ha.nonneg hb.nonneg)
      ((kit C).cost_nonneg c))]
  add _ _ f g t := by
    rw [scroll_call, scroll_call, scroll_call, ← add_mul]
    exact mul_le_mul_of_nonneg_right ((len C).rk_add_le ..) (le_max_right ..)
  seq _ _ _ f g u v := by
    rw [scroll_call, scroll_call, scroll_call]
    have h : max (-(u+v)) 0 ≤ max (-u) 0 + max (-v) 0 :=
      max_le (by rw [neg_add]; exact add_le_add (le_max_left ..) (le_max_left ..))
        (add_nonneg (le_max_right ..) (le_max_right ..))
    refine (mul_le_mul_of_nonneg_left h ((len C).rk_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((len C).rk_seq_le_left ..) (le_max_right ..))
      (mul_le_mul_of_nonneg_right ((len C).rk_seq_le_right ..) (le_max_right ..))
  id _ := by simp [scroll, kit]
  tensor _ _ _ _ f g := by
    simp only [scroll]
    rw [rk_tensor_map, ENNReal.ofReal_mul ((len C).rk_nonneg f),
      Measure.conv_smul_left, Measure.dirac_zero_conv, mul_smul]
  free := by intros; apply clean
  fuse_one _ := iso ..
  fuse_pair _ _ _ := iso ..
  assoc _ _ _ := iso ..
  braid _ _ := iso ..
  lunit _ := iso ..
  runit _ := iso ..
  row := by
    intro A B D _ _ _ f g l r _ _ _ _ hl hr t
    rw [scroll_tail, scroll_tail]
    split
    · exact row f g hl hr
    · simp
  col := by
    intro A B D _ _ _ f g l r _ _ _ _ hl hr t
    rw [scroll_tail, scroll_tail]
    split
    · exact col f g hl hr
    · simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
