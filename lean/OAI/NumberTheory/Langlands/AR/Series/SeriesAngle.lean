module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesDegree
public import OAI.NumberTheory.Langlands.AR.Series.SeriesSp
import Mathlib.Data.EReal.Inv

/-!
# Intersection defect in the limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

open Filter hiding map_sup map_inf
open scoped Topology

variable {I J : Type} {n : I → ℝ} (s : Series n J) [Serre.Available.{0}] {X : s.rows.cat}

def defect (v : I) (U V : Sb (s.gen X)) (a b : ℝ) : ℝ :=
  rk (s.sp v U a b ⊓ s.sp v V a b) - rk (s.sp v (U ⊓ V) a b)

theorem tendsto_defect (v x y a b) :
    Tendsto (fun i => s.k i * (s.R i).defect v (x i) (y i) a b) s.U.f
      (𝓝 (s.defect v (s.g X x) (s.g X y) a b)) := by
  rw [defect, ← map_inf, sp_g, sp_g, sp_g, ← map_inf]
  simp only [AR.defect, mul_sub]
  exact ((s.w v X a b).tendsto_rk _).sub ((s.w v X a b).tendsto_rk _)

variable [s.U.CI] {s}

theorem Nonpos.angle (h : s.Nonpos) (X : s.rows.cat)
    (U V : Sb (s.gen X)) (S : Finset I) (a b : I → ℝ) :
    s.d X U + s.d X V + ((∑ v ∈ S, n v * s.defect v U V (a v) (b v)) : ℝ) ≤
      s.d X (U ⊔ V) + s.d X (U ⊓ V) := by
  obtain ⟨x, rfl, hx⟩ := s.attains U
  obtain ⟨y, rfl, hy⟩ := s.attains V
  have hd :
      Tendsto (fun i => s.k i * ∑ v ∈ S, n v * (s.R i).defect v (x i) (y i) (a v) (b v)) s.U.f
        (𝓝 (∑ v ∈ S, n v * s.defect v (s.g X x) (s.g X y) (a v) (b v))) := by
    simp_rw [Finset.mul_sum, mul_left_comm (s.k _) (n _)]
    exact tendsto_finsetSum S fun v _ => tendsto_const_nhds.mul (s.tendsto_defect ..)
  rw [← map_sup, ← map_inf]
  refine h.le_d_add (add_limit (add_limit hx hy (h.d_lt_top _) (h.d_lt_top _))
    (EReal.tendsto_coe.mpr hd) ?_ (EReal.coe_lt_top _)) _ _ ?_
  · exact (add_nonpos (h.d_nonpos _) (h.d_nonpos _)).trans_lt (by simp)
  · intro i
    have hp := EReal.coe_nonneg.mpr (s.pos i).le
    simp only [rawD, EReal.coe_mul,
      ← EReal.left_distrib_of_nonneg_of_ne_top hp (EReal.coe_ne_top _)]
    exact mul_le_mul_of_nonneg_left ((s.R i).angle _ _ _ S a b) hp

end OAI.NumberTheory.Langlands.AR.Series
