module

public import OAI.NumberTheory.BSD.C07.Pair.Braid
public import OAI.NumberTheory.BSD.C07.Pair.One.Results
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Slope and volume lemmas
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory

namespace OAI.NumberTheory.BSD.C07

variable {l e cap : ℝ}

@[simp] theorem primitive_zero (l e : ℝ) : primitive l e 0 = 0 := by simp [primitive]

theorem primitive_of_nonpos (hl : 0 < l) (hc : 0 ≤ cap) (he : e ≤ 0) :
    primitive l e cap = 0 := by
  simp [primitive, max_eq_right he,
    max_eq_right (show e - l * cap ≤ 0 by cash)]

theorem primitive_sub (l e a b : ℝ) :
    primitive l e b - primitive l e a = primitive l (e - l * a) (b - a) := by
  unfold primitive
  rw [show e - l * a - l * (b - a) = e - l * b by ring]
  ring

theorem primitive_bounds (hl : 0 < l) (hc : 0 ≤ cap) :
    primitive l e cap ∈ Icc (cap * max (e - l * cap) 0) (cap * max e 0) := by
  unfold primitive
  constructor <;> cash

theorem primitive_increments (hl : 0 < l) {a b : ℝ} (hab : a ≤ b) :
    primitive l e b - primitive l e a ∈
      Icc ((b - a) * max (e - l * b) 0) ((b - a) * max (e - l * a) 0) := by
  rw [primitive_sub, show e - l * b = e - l * a - l * (b - a) by ring]
  exact primitive_bounds hl (sub_nonneg.mpr hab)

theorem primitive_nonneg (hl : 0 < l) (hc : 0 ≤ cap) : 0 ≤ primitive l e cap :=
  (mul_nonneg hc (le_max_right ..)).trans (primitive_bounds hl hc).1

theorem primitive_mono_cap (hl : 0 < l) : Monotone (primitive l e) :=
  fun _ _ hab => sub_nonneg.mp ((primitive_sub ..).symm ▸ primitive_nonneg hl (sub_nonneg.mpr hab))

theorem primitive_eq_integral (hl : 0 < l) (hc : 0 ≤ cap) :
    primitive l e cap = ∫ t in 0..cap, max (e - l * t) 0 := by
  rw [← integral_of_increments (F := primitive l e) hc, primitive_zero, sub_zero]
  exact fun _ _ _ hxy _ => primitive_increments hl hxy

theorem primitive_mono_e (hl : 0 < l) (hc : 0 ≤ cap) {e' : ℝ} (h : e ≤ e') :
    primitive l e cap ≤ primitive l e' cap := by
  rw [primitive_eq_integral hl hc, primitive_eq_integral hl hc]
  apply intervalIntegral.integral_mono_on hc
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)
  intro t _
  gcongr

theorem primitive_integrable (l cap a b : ℝ) :
    IntervalIntegrable (fun x => primitive l x cap) volume a b :=
  Continuous.intervalIntegrable (by unfold primitive; fun_prop) ..

namespace PairOne

/-- Area of a triangle. -/
def area (l e cap : ℝ) : ℝ := ∫ x in 0..e, primitive l x cap

@[simp] theorem area_zero (l cap : ℝ) : area l 0 cap = 0 := by simp [area]

theorem area_of_nonpos (hl : 0 < l) (hc : 0 ≤ cap) (he : e ≤ 0) :
    area l e cap = 0 := by
  unfold area
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  rw [uIcc_of_ge he]
  exact fun _ h => primitive_of_nonpos hl hc h.2

theorem area_sub (l a b cap : ℝ) :
    area l b cap - area l a cap = ∫ t in a..b, primitive l t cap := by
  unfold area
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (primitive_integrable ..) (primitive_integrable ..)).symm

theorem integral_primitive (hl : 0 < l) (hc : 0 ≤ cap) (d : ℝ) {w : ℝ} (he : e ≤ w) :
    (∫ t in d..w, primitive l (e - t) cap) = area l (e - d) cap := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => primitive l x cap),
      ← area_sub, area_of_nonpos hl hc (sub_nonpos.mpr he), sub_zero]

theorem area_increment_lower (hl : 0 < l) (hc : 0 ≤ cap) {j k : ℝ} (h : j ≤ k) :
    (k - j) * primitive l j cap ≤ area l k cap - area l j cap := by
  rw [area_sub, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on h intervalIntegrable_const
    (primitive_integrable ..) (fun _ hx => primitive_mono_e hl hc hx.1)

theorem area_nonneg (hl : 0 < l) (hc : 0 ≤ cap) : 0 ≤ area l e cap := by
  rcases le_total e 0 with h | h
  · exact (area_of_nonpos hl hc h).ge
  · exact intervalIntegral.integral_nonneg h (fun _ _ => primitive_nonneg hl hc)

/-- Target for the tangent lower bound. -/
def tangent (l s j cap : ℝ) : ℝ :=
  area l j cap + (s - j) * primitive l j cap

@[simp] theorem tangent_self (l s cap : ℝ) : tangent l s s cap = area l s cap := by simp [tangent]

theorem tangent_increment_lower (hl : 0 < l) (hc : 0 ≤ cap) (s : ℝ) {j k : ℝ} (h : j ≤ k) :
    (s - k) * (primitive l k cap - primitive l j cap) ≤
      tangent l s k cap - tangent l s j cap := by
  unfold tangent
  cash only [area_increment_lower hl hc h]

end PairOne

section

variable {L : Type*} [CompleteLattice L] [IsModularLattice L]
  {α : Type*} [LinearOrder α] {x y : α → L} {a b d : α}

theorem braid_inf_prefix (hx : MonotoneOn x (Icc a b)) (hy : AntitoneOn y (Icc a b))
    (hd : d ∈ Icc a b) :
    (⨆ t ∈ Icc a b, x t ⊓ y t) ⊓ x d = ⨆ t ∈ Icc a d, x t ⊓ y t := by
  let r := ⨆ t ∈ Icc a d, x t ⊓ y t
  have hr : r ≤ x d :=
    iSup₂_le fun t ht => inf_le_left.trans (hx ⟨ht.1, ht.2.trans hd.2⟩ hd ht.2)
  refine le_antisymm ?_ (le_inf
    (iSup₂_le fun t ht => le_iSup₂_of_le t (show t ∈ Icc a b from ⟨ht.1, ht.2.trans hd.2⟩) le_rfl) hr)
  calc
    _ ≤ (r ⊔ y d) ⊓ x d := by
      refine inf_le_inf_right _ (iSup₂_le fun t ht => ?_)
      rcases le_total t d with h | h
      · exact le_sup_of_le_left (le_iSup₂_of_le t (show t ∈ Icc a d from ⟨ht.1, h⟩) le_rfl)
      · exact le_sup_of_le_right (inf_le_right.trans (hy hd ht h))
    _ = r ⊔ (x d ⊓ y d) := by rw [sup_inf_assoc_of_le _ hr, inf_comm]
    _ ≤ r := sup_le le_rfl (le_iSup₂_of_le d (show d ∈ Icc a d from ⟨hd.1, le_rfl⟩) le_rfl)

end

theorem short_steps_down {P : ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hstart : P b)
    (hstep : ∀ x y, a ≤ x → x < y → y ≤ b → y - x ≤ δ → P y → P x) :
    P a := by
  rw [← neg_neg a]
  apply short_steps (P := fun x => P (-x)) (neg_le_neg hab) hδ (by rwa [neg_neg])
  intro x y hx hxy hy hd
  exact hstep _ _ (by cash) (neg_lt_neg hxy) (by cash) (by cash)

namespace PairOne

theorem lower_slope_of_approx {a b p : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ q, q < p → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, a ≤ x → x < y → y ≤ b → y - x ≤ δ → (y - x) * q ≤ F y - F x) :
    (b - a) * p ≤ F b - F a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rw [← le_div_iff₀' (sub_pos.mpr hlt)]
  apply le_of_forall_lt_imp_le_of_dense
  intro q hq
  rw [le_div_iff₀' (sub_pos.mpr hlt)]
  obtain ⟨δ, hδ, h⟩ := h q hq
  apply short_steps (P := fun x => (x - a) * q ≤ F x - F a) hab hδ (by simp)
  intro x y hx hxy hy hd ih
  cash only [ih, h x y hx hxy hy hd]

theorem lower_primitive {F : ℝ → ℝ} {p : ℝ} (hl : 0 < l) (hc : 0 ≤ cap) (hp : 0 ≤ p)
    (h0 : 0 ≤ F 0)
    (h : ∀ x y, 0 ≤ x → x < y → y ≤ cap →
      (y - x) * (p * max (e - l * y) 0) ≤ F y - F x) :
    p * primitive l e cap ≤ F cap := by
  rw [primitive_eq_integral hl hc, ← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (sub_le_self (F cap) h0)
  apply integral_le_of_increments hc
  · intro x _ y _ h
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left (by gcongr) _) le_rfl) hp
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with rfl | lt
  · simp
  · exact h x y hx lt hy

theorem upper_primitive {F : ℝ → ℝ} {p : ℝ} (hl : 0 < l) (hc : 0 ≤ cap) (hp : 0 ≤ p)
    (h0 : F 0 = 0)
    (h : ∀ x y, 0 ≤ x → x < y → y ≤ cap →
      F y - F x ≤ (y - x) * (p * max (e - l * x) 0)) :
    F cap ≤ p * primitive l e cap := by
  rw [primitive_eq_integral hl hc, ← intervalIntegral.integral_const_mul]
  rw [show F cap = F cap - F 0 by rw [h0, sub_zero]]
  apply le_integral_of_increments hc
  · intro x _ y _ h
    exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left (by gcongr) _) le_rfl) hp
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with rfl | lt
  · simp
  · exact h x y hx lt hy

end PairOne

end OAI.NumberTheory.BSD.C07
