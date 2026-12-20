module

public import OAI.NumberTheory.BSD.C05.Var.Call.Sweep
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Area

/-!
# Energy gain

Pass from finite strike intervals to scalar degree energy, and from
small to general probe directions.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open MeasureTheory

namespace Game
open Canvas

variable {C : Canvas P} (G : Game C)

variable {X Y : P.Swatch} {i : P.I}

/-! ### Rescaling -/

lemma interp (hy : 0 ≤ Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (t) :
    G.H (G.D + a • Y) t - G.H G.D t ≤ a * (G.H (G.D + Y) t - G.H G.D t) := by
  rw [sub_le_iff_le_add]
  apply G.H_le (add_nonneg G.pd.nonneg (P.smul_nonneg ha hy))
  intro U
  have h₁ := mul_le_mul_of_nonneg_left (G.le_H G.pd.nonneg t U) (sub_nonneg.mpr ha')
  have h₂ := mul_le_mul_of_nonneg_left (G.le_H (add_nonneg G.pd.nonneg hy) t U) ha
  simp only [raw, Paint.dot_add_left, Paint.dot_smul_left] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def bill (B : ℝ) (Y : P.Swatch) :=
  ∫ t in -B..B, (G.H (G.D + Y) t - G.H G.D t)

variable {R : Rail}

lemma allow_le (y : P.axis i → ℝ) {b : ℝ} (hb : b^2 ≤ 1/4) :
    G.allow R (b • y, 1/4) R.B ≤ b^2 * G.bill R.B (P.probe i y) := by
  rw [bill, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono R.left_mem.2
    ((continuous_const.mul ((G.H_continuous _).sub (G.H_continuous _))).intervalIntegrable ..)
    ((continuous_const.mul ((G.H_continuous _).sub (G.H_continuous _))).intervalIntegrable ..)
    (fun t => ?_)
  simp only [plus, jump, Paint.probe_smul, ← mul_smul]
  have h := G.interp (P.probe_nonneg i y) (a := (1/4)⁻¹ * b^2)
    (by positivity) (by linarith) t
  linarith only [h]

lemma small_probe (y : P.axis i → ℝ) :
    ∃ b : ℝ, 0 < b ∧ b^2 ≤ 1/4 ∧ {p | G.Good p} ∈ 𝓝 (b • y, (1:ℝ)/4) := by
  have hl : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := (hl.smul_const y).prodMk_nhds (tendsto_const_nhds (x := (1:ℝ)/4))
  rw [zero_smul] at hp
  exact (Eventually.and (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin) (Eventually.and
    ((hl.pow 2).eventually_le_const (by norm_num))
    (hp.eventually (eventually_eventually_nhds.mpr G.good_near)))).exists

lemma Sweep.need_general {G : Game C} (F : G.Sweep) (hr : G.swing ≤ R.B)
    (hf : F.strikes ⊆ R.span) {x : P.axis i → ℝ}
    (hk : P.k i = 1) (hx : P.probe i x ≤ G.D) (y) :
    G.need R (P.probe i y) + F.square (P.mix i x y) ≤ G.bill R.B (P.probe i y) := by
  obtain ⟨b,hb,hb',hg⟩ := G.small_probe y
  have h := (F.need_le hr hf hk hx hg).trans (G.allow_le y hb')
  dsimp only at h
  rw [Paint.probe_smul, Paint.mix_smul_right, need_smul, square_smul, ← mul_add] at h
  exact le_of_mul_le_mul_left h (pow_pos hb _)

/-! ### Bounded strike support -/

def width (X : P.Swatch) := X ⬝ₘ C.envelope + Degree.volumeFee G.a

lemma scalar_top (hx : 0 ≤ X) :
    (G.scalar X).d ⊤ = X ⬝ₘ C.d ⊤ + Degree.receipt G.pt G.a ⊤ := by
  rw [scalar, Degree.d_fee_eq _ _ _ (Degree.reg_top _), C.draft.view_top hx, draft_d]

lemma call_tail (hx : 0 ≤ X) {s} (h : G.width X ≤ s) :
    (G.scalar X).call s = 0 := by
  refine le_antisymm (G.H_le hx fun U => ?_) (Degree.call_nonneg ..)
  have hs := mul_le_mul_of_nonneg_right h (len_nonneg (C.cut U))
  have hd := P.dot_mono_right hx (C.d_le_len U)
  rw [width] at hs
  rw [Paint.dot_smul_right] at hd
  rw [raw, award]
  linarith only [hs,hd,Degree.receipt_le G.pt G.a (C.cut U)]

lemma put_tail (hx : 0 ≤ X) {s} (h : G.width X ≤ s) :
    (G.scalar X).put (-s) = 0 := by
  have hb : X ⬝ₘ C.envelope ≤ s :=
    (le_add_of_nonneg_right (Degree.volumeFee_nonneg _)).trans h
  refine le_antisymm ?_ (Degree.put_nonneg ..)
  rw [Degree.put_eq, scalar_top _ hx, neg_mul, ← sub_eq_add_neg, sub_nonpos, sub_le_iff_le_add]
  refine G.H_le hx (fun U => ?_)
  have hs := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (len_le_total (C.cut U)))
  have hd := P.dot_mono_right hx (C.d_sub_le U)
  rw [Paint.dot_smul_right, Paint.dot_sub_right] at hd
  rw [raw, award]
  linarith only [hs,hd,Degree.receipt_monotone G.pt G.a (le_top (a := C.cut U))]

def folds (X : P.Swatch) (t : ℝ) := (G.scalar X).call t + (G.scalar X).put (-t)

lemma continuous_folds (X) : Continuous (G.folds X) :=
  (G.scalar X).continuous_call.add ((G.scalar X).continuous_put.comp continuous_neg)

lemma folds_tail (hx : 0 ≤ X) {s} (h : G.width X ≤ s) : G.folds X s = 0 := by
  rw [folds, G.call_tail hx h, G.put_tail hx h, add_zero]

lemma finite (hx : 0 ≤ X) : (G.scalar X).Finite := by
  let B := max (G.width X) 0
  have h₁ : IntegrableOn (G.folds X) (Set.Ioc 0 B) :=
    (G.continuous_folds X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h₂ : IntegrableOn (G.folds X) (Set.Ioi B) :=
    (integrableOn_zero ..).congr_fun (fun t ht =>
      (G.folds_tail hx ((le_max_left _ _).trans (Set.mem_Ioi.mp ht).le)).symm) measurableSet_Ioi
  have h := h₁.union h₂
  rw [Set.Ioc_union_Ioi_eq_Ioi (le_max_right ..)] at h
  exact Degree.finite_iff_area.mpr h

lemma energy_eq (hx : 0 ≤ X) {B} (hB : 0 ≤ B) (hw : G.width X ≤ B) :
    (G.scalar X).energy = ∫ t in 0..B, G.folds X t := by
  rw [(G.finite hx).energy_area, intervalIntegral.integral_of_le hB]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self (fun t ht => G.folds_tail hx (hw.trans ?_))
  exact le_of_not_ge fun h => ht.2 ⟨ht.1,h⟩

lemma bill_eq {B} (hB : 0 ≤ B) (hy : 0 ≤ G.D + Y)
    (hw : G.width G.D ≤ B) (hw' : G.width (G.D + Y) ≤ B) :
    G.bill B Y = (G.scalar (G.D + Y)).energy - (G.scalar G.D).energy +
      B * (Y ⬝ₘ C.d ⊤) := by
  let f t := G.H (G.D + Y) t - G.H G.D t
  have hc : Continuous f := (G.H_continuous _).sub (G.H_continuous _)
  have hi := (hc.comp continuous_neg).intervalIntegrable 0 B (μ := volume)
  rw [Function.comp_def] at hi
  have h₁ : (∫ t in 0..B, f (-t) + f t) = G.bill B Y := by
    rw [intervalIntegral.integral_add hi (hc.intervalIntegrable ..),
      intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..)
        (hc.intervalIntegrable ..)]
    rfl
  have e : (fun t => f (-t) + f t) =
      fun t => (G.folds (G.D + Y) t - G.folds G.D t) + (Y ⬝ₘ C.d ⊤) := by
    funext t
    dsimp only [f, H, folds]
    rw [Degree.put_eq, Degree.put_eq, G.scalar_top hy,
      G.scalar_top G.pd.nonneg, Paint.dot_add_left]
    ring
  have hwX := (G.continuous_folds G.D).intervalIntegrable 0 B (μ := volume)
  have hwY := (G.continuous_folds (G.D+Y)).intervalIntegrable 0 B (μ := volume)
  rw [← h₁, e, intervalIntegral.integral_add (hwY.sub hwX) intervalIntegrable_const,
    intervalIntegral.integral_sub hwY hwX, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, energy_eq G hy hB hw', energy_eq G G.pd.nonneg hB hw]

/-! ### Gain -/

lemma exists_rail (F : G.Sweep) (Z) :
    ∃ R : Rail, G.swing ≤ R.B ∧ F.strikes ⊆ R.span ∧
      G.width G.D ≤ R.B ∧ G.width Z ≤ R.B := by
  obtain ⟨B,hB⟩ := (((((F.finite_strikes.image abs).insert G.swing).insert
    (G.width G.D)).insert (G.width Z)).insert 1).bddAbove
  simp only [upperBounds, Set.mem_ofPred_eq, Set.forall_mem_insert, Set.forall_mem_image] at hB
  obtain ⟨hb,hz,hd,hs,hf⟩ := hB
  exact ⟨⟨B,zero_lt_one.trans_le hb⟩,hs,(fun _ ht => abs_le.mp (hf ht)),hd,hz⟩

/-- The two-endpoint variation gain with mixed square bonus. -/
lemma gain (F : G.Sweep) {x : P.axis i → ℝ}
    (hk : P.k i = 1) (hx : P.probe i x ≤ G.D) (y) :
    (G.scalar G.D).energy + G.base (P.probe i y) + F.square (P.mix i x y)
      ≤ (G.scalar (G.D + P.probe i y)).energy := by
  obtain ⟨R,hs,hf,hd,hy⟩ := G.exists_rail F (G.D + P.probe i y)
  have h := F.need_general hs hf hk hx y
  rw [need, G.bill_eq R.pos.le (add_nonneg G.pd.nonneg (P.probe_nonneg _ _)) hd hy] at h
  linarith only [h]

lemma simple_gain (hk : P.k i = 1) (y : P.axis i → ℝ) :
    (G.scalar G.D).energy + G.base (P.probe i y) ≤ (G.scalar (G.D + P.probe i y)).energy := by
  have hx : P.probe i 0 ≤ G.D := by rw [Paint.probe_zero]; exact G.pd.nonneg
  simpa only [noSweep_square, add_zero] using G.gain G.noSweep hk hx y

end Game
end OAI.NumberTheory.BSD.C05.Variation
