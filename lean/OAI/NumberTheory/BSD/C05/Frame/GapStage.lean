module
public import OAI.NumberTheory.BSD.C05.Frame.Bench
public import OAI.NumberTheory.BSD.C05.Frame.Steps.Wallet
import OAI.NumberTheory.BSD.C05.Frame.Stage
import OAI.NumberTheory.BSD.C05.Frame.Transfer

noncomputable section
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast BigOperators Classical

namespace OAI.NumberTheory.BSD.GFrame

namespace Bench

variable (B : Bench)

private lemma K_sum (v) :
    0 ≤ B.toStudio.D (B.p v) B.K + B.toStudio.D (B.p (-v)) B.K := by
  refine le_trans ?_ (add_le_add (B.lower_K v) (B.lower_K (-v)))
  rw [wdot_neg_right, wdot_neg_right, ← neg_add, add_neg_cancel]

variable [Palette]

private lemma bridge (s : B.State) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    signAlpha ^ 4 * ((𝔼 b, size (cadd (B.pc s (B.c (signPair b)))
          (B.pc s (-B.c (signPair b)))) ^ 2) / 2)
      ≤ 20*t * B.energy + 30/t^3 * B.gain s := by
  have sq_baseline v :
      size (cadd (B.pc s v) (B.pc s (-v))) ^ 2 = 2 * B.defect s v (-v) := by
    rw [size_sq_cadd, B.size_pc, B.size_pc, wnorm_neg, wnorm_sq B.w_nonneg, defect, wdot_neg_right]
    ring
  simp_rw [sq_baseline, ← Finset.mul_expect]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sign_defect_le (wEuclidean B.w) (B.pc s) (B.pc_smul s) ?_ ?_ B.c
    ⟨B.cxy, rfl⟩ (fun z => wnorm B.w (B.c z) ^ 2)
    (fun z => B.defect s (B.c z) (-B.c z)) ?_ ?_ ht ht'
  · intro x; rw [norm_wEuclidean B.w_nonneg, B.size_pc]
  · intro x y; rw [← map_sub, norm_wEuclidean B.w_nonneg]; exact B.dist_pc_le s x y
  · intro z; rw [norm_wEuclidean B.w_nonneg]
  · intro z
    rw [defect, wdot_neg_right, norm_wEuclidean B.w_nonneg, wnorm_sq B.w_nonneg,
      sub_neg_eq_add, add_comm]

end Bench

open Studio

variable [Palette] [Wallet] [Dial]

public lemma Inputs.gain {B : ℕ → Bench} (h : Inputs B) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ s : (B n).State,
      (B n).slope s ≤ ε ∧ δ ≤ (B n).gain s := by
  obtain ⟨d,hd,C,hC,hgap⟩ := h.gap
  let u := signAlpha ^ 4 * ((d / (C+1))^2 / 2)
  have hu : 0 < u := by have := signAlpha_pos; unfold u; positivity
  let t := min (u / 160) 1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨(u / 2) / (30 / t^3), by positivity, ?_⟩
  intro ε hε
  obtain ⟨η,hη,step⟩ := initial_refinement hd hC.le hε
  filter_upwards [hgap η hη, h.slope.eventually (ge_mem_nhds hη), h.second] with n ho hs hm
  obtain ⟨R,hR,X,hX,hsize,hD,opening⟩ := ho
  obtain ⟨s,hs',bound⟩ := step (B n).toStudio (B n).K_nonneg hX hR hs hsize hD
    (B n).p (B n).c (B n).ok_p (B n).K_sum opening
  refine ⟨s,hs',?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 30 / t^3)]
  have : u ≤ 20*t * (B n).energy + 30/t^3 * (B n).gain s :=
    le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right bound (by norm_num))
      (pow_nonneg signAlpha_pos.le _)) ((B n).bridge s ht (min_le_right ..))
  have m : 20*t * (B n).energy ≤ 20*t * 4 :=
    mul_le_mul_of_nonneg_left ((B n).energy_le hm) (by positivity)
  linarith only [this, m, show t ≤ u/160 from min_le_left ..]

end OAI.NumberTheory.BSD.GFrame
