module
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
import OAI.NumberTheory.HeckeWeil.AR.Generation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Uniform ramps

A depth family of primal cuts with length `max (w - max d 0) 0`
gives a graded flag of uniform law on `[0, Rw]`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Mixed
variable {L : Type*} [RankLat L]

structure IsRamp (w : ℚ) (g : ℝ → L) : Prop where
  total_eq : total L = w
  anti : Antitone g
  len_eq (t : ℝ) : len (g t) = max (w - max t 0) 0

def rampFlag (R : ℝ) (g : ℝ → L) : F L :=
  assemble _ (fun t => g (t / R))

namespace IsRamp

variable {w : ℚ} {g : ℝ → L} (h : IsRamp w g) {R : ℝ}

include h

theorem nonneg : (0 : ℝ) ≤ w := h.total_eq ▸ total_nonneg L

theorem top {t : ℝ} (ht : t ≤ 0) : g t = ⊤ := by
  rw [← len_eq_total, h.len_eq, h.total_eq]
  cash only [ht, h.nonneg]

theorem bot {t : ℝ} (ht : (w : ℝ) ≤ t) : g t = ⊥ := by
  rw [← len_eq_zero, h.len_eq]
  cash only [ht]

theorem lipschitz : LipschitzWith 1 g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [dist_comm, dist_rank_of_le (h.anti hxy), h.len_eq, h.len_eq,
      NNReal.coe_one, one_mul, Real.dist_eq]
  cash only [hxy]

theorem cut_rampFlag (hR : 0 < R) (t : ℝ) :
    cut (rampFlag R g) t = g (t / R) := by
  have hc : Continuous (fun u => g (u / R)) :=
    h.lipschitz.continuous.comp (continuous_id'.div_const _)
  refine congrFun (cut_assemble (isFil_bounded (X := F L) (fun u => g (u / R)) ?_
    (fun _ => hc.continuousAt.continuousWithinAt) 0 (R*w) ?_ ?_)) t
  · exact fun _ _ le => h.anti (div_le_div_of_nonneg_right le hR.le)
  · exact fun _ le => h.top (div_nonpos_of_nonpos_of_nonneg le hR.le)
  · exact fun _ lt => h.bot ((le_div_iff₀' hR).mpr lt.le)

theorem cap (hR : 0 < R) : InCap 0 (R*w) (rampFlag R g) := by
  rw [InCap, anchor_le_iff, le_anchor_iff, h.cut_rampFlag hR, zero_div]
  refine ⟨h.top le_rfl, fun t ht => ?_⟩
  rw [h.cut_rampFlag hR]
  exact h.bot ((le_div_iff₀' hR).mpr ht.le)

theorem len_rampFlag (hR : 0 < R) : len (rampFlag R g) = w * (R*w/2) := by
  have hb := mul_nonneg hR.le h.nonneg
  rw [len_capped hb (h.cap hR)]
  calc
    _ = ∫ t in 0..R*w, w - t / R := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb]
      intro t ht
      dsimp only
      rw [h.cut_rampFlag hR, h.len_eq, max_eq_left (div_nonneg ht.1 hR.le),
          max_eq_left (sub_nonneg.mpr ((div_le_iff₀' hR).mpr ht.2))]
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
            ((continuous_id'.div_const R).intervalIntegrable ..),
          intervalIntegral.integral_const, intervalIntegral.integral_div,
          integral_id, smul_eq_mul]
      cash only [hR]

end IsRamp
end OAI.NumberTheory.BSD.Mixed
