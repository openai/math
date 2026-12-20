module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthBasic

/-!
# Submodularity and mask integrals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open MeasureTheory
open scoped Classical

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)
variable (x : F L) (c d : ι → ℝ)

theorem flag_inf : b.flag (c ⊓ d) = b.flag c ⊓ b.flag d :=
  cut_ext fun t => by
    rw [cut_inf, cut_flag, cut_flag, cut_flag, ← mask_inter]
    congr 1
    ext; simp

theorem flag_sup : b.flag (c ⊔ d) = b.flag c ⊔ b.flag d :=
  cut_ext fun t => by
    rw [cut_sup, cut_flag, cut_flag, cut_flag, ← mask_union]
    congr 1
    ext; simp

theorem width_submodular :
    b.width x (c ⊓ d) + b.width x (c ⊔ d) ≤ b.width x c + b.width x d := by
  unfold width
  rw [neg_inf, neg_sup, flag_inf, flag_inf, flag_sup, flag_sup]
  simp_rw [pair_comm x]
  linarith [pair_supermod (b.flag c) (b.flag d) x,
    pair_supermod (b.flag (-c)) (b.flag (-d)) x]

theorem flag_add_const (a : ℝ) : b.flag (fun i => c i + a) = shift (b.flag c) a := by
  rw [← cadd_anchor, ← b.flag_const, ← flag_add]
  rfl

theorem width_add_const (a : ℝ) : b.width x (fun i => c i + a) = b.width x c := by
  rw [width, flag_add_const, show -(fun i => c i + a) = fun i => (-c) i + -a by
    funext i; simp [add_comm],
    flag_add_const, pair_shift_right, pair_shift_right, width]
  ring

theorem width_submodular_left (y : F L) :
    b.width (x ⊓ y) c + b.width (x ⊔ y) c ≤ b.width x c + b.width y c := by
  unfold width
  linarith [pair_supermod x y (b.flag c), pair_supermod x y (b.flag (-c))]

theorem len_flag_neg : len (b.flag (-c)) = -len (b.flag c) := by
  have h := congrArg len (b.flag_add c (-c))
  simp [len_cadd] at h
  linarith

private theorem layer_sub (t : ℝ) :
    -layer (fun U => pair (ind U) (b.flag c)) x t -
      layer (fun U => pair (ind U) (b.flag (-c))) x t =
    b.width (indic (cut x t)) c := by
  simp only [layer, ind_top, pair_comm (anchor _), pair_anchor, len_flag_neg, width, indic]
  split <;> ring

theorem integrable_width :
    Integrable (fun t => b.width (indic (cut x t)) c) volume := by
  simp_rw [← layer_sub]
  exact (integrable_layer_pair ..).neg.sub (integrable_layer_pair ..)

theorem integral_width : ∫ t, b.width (indic (cut x t)) c = b.width x c := by
  simp_rw [← layer_sub]
  rw [integral_sub, integral_neg,
    integral_layer_pair, integral_layer_pair, width]
  · exact (integrable_layer_pair ..).neg
  · exact integrable_layer_pair ..

theorem flag_indicator (A : Set ι) : b.flag (A.indicator 1) = indic (b.mask A) :=
  cut_ext fun t => by
    rw [cut_flag, indic, cut_ind]
    split
    · rename_i h
      rw [← b.mask_univ]
      congr 1
      ext i; by_cases i ∈ A <;> simp [*, h.trans zero_le_one]
    split
    · congr 1
      ext i; by_cases i ∈ A <;> simp [*]
    · rw [← b.mask_empty]
      congr 1
      ext i; by_cases i ∈ A <;> simp [*]

theorem width_indicator (U : L) (A : Set ι) :
    b.width (indic U) (A.indicator 1) =
      len U - (len (U ⊓ b.mask A) + len (U ⊓ b.mask Aᶜ)) := by
  rw [width, flag_indicator, show -(A.indicator 1 : ι → ℝ) = fun i =>
    Aᶜ.indicator 1 i + -1 by funext i; by_cases i ∈ A <;> simp [*],
    flag_add_const, pair_shift_right, flag_indicator]
  simp only [indic, pair_ind, len_ind]
  ring

theorem width_sum_le {κ : Type*} (s : Finset κ) (p : κ → ι → ℝ) :
    b.width x (∑ i ∈ s, p i) ≤ ∑ i ∈ s, b.width x (p i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (b.width_add_le ..).trans (by gcongr)

theorem width_le_sum :
    b.width x c ≤ ∑ i, |c i| * b.width x (({i} : Set ι).indicator 1) := by
  conv_lhs =>
    rw [show c = ∑ i, c i • (({i} : Set ι).indicator 1 : ι → ℝ) by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]]
  simp_rw [← width_smul]
  exact b.width_sum_le ..

theorem width_of_split (h : ∀ t, b.Split (cut x t)) : b.width x c = 0 := by
  have z (A : Set ι) : b.width x (A.indicator 1) = 0 := by
    rw [← b.integral_width]
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [width_indicator, Pi.zero_apply, sub_eq_zero]
    have k := ((h t).coarsen (fun i => decide (i ∈ A))).len_eq
    simpa [Fintype.sum_bool, inf_comm _ (cut x t)] using! k
  exact le_antisymm ((b.width_le_sum x c).trans (by simp_rw [z]; simp)) (b.width_nonneg ..)


end OAI.NumberTheory.ShaFiniteness.Blocks
