module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolynomialScale

/-!
# Scale properties for the height
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

variable [M : World] [Arith M]
open RealAPI

structure Crisp (f : HeightScale) (k : ★ ℝ) : Prop where
  huge : Huge k
  bnd (x) : f.σ.Bnd x ↔ Poly k |x|

namespace Crisp

variable {f : HeightScale} {k : ★ ℝ} (h : Crisp f k)
include h

lemma tiny {y} (g : k ≤ y) : f.σ.Tiny (sExp (-y/2)) := by
  intro firm
  obtain ⟨n,e⟩ := (h.bnd _).mp firm.inv
  rw [neg_div,RealAPI.exp_neg,inv_inv,abs_of_pos (exp_pos _)] at e
  have a := log_le_log (exp_pos _) e
  rw [log_exp,← rpow_natCast,log_rpow h.huge.pos] at a
  have t := h.huge.log_div_tiny.mul_limited (Limited.natCast n) (1/2) (by norm_num)
  push_cast at t
  have d := (le_abs_self _).trans_lt t
  rw [div_mul_eq_mul_div,div_lt_iff₀ h.huge.pos] at d
  linarith

lemma base : ∃ y ∈ f.L, k ≤ y := by
  obtain ⟨x,r⟩ := f.snap_exists ((h.bnd k).mpr (by rw [abs_of_pos h.huge.pos]; exact Poly.self))
  have a := r.near.tiny.lt f.σ.rad_one
  exact ⟨x+1,f.L.add_mem r.mem f.L.one_mem,by linarith⟩

lemma nearby {x d} (s : x ∈ f.L) (p : 0 < d) : ∃ y ∉ f.L, |y-x| < d := by
  let b := min (d/2) (sExp (-k/2))
  have bp : 0 < b := lt_min (by positivity) (exp_pos _)
  refine ⟨x+b,fun m => bp.ne' (f.panel.small.zero ?_ ?_), ?_⟩
  · simpa using f.L.sub_mem m s
  · exact (h.tiny le_rfl).of_le (by rw [abs_of_pos bp]; exact min_le_right ..)
  · rw [add_sub_cancel_left,abs_of_pos bp]
    exact lt_of_le_of_lt (min_le_left ..) (by linarith)

end Crisp
end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
