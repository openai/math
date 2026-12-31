module

public import OAI.NumberTheory.Langlands.JointJensenOnCurves
public import OAI.NumberTheory.Langlands.BLine.Limits
public import OAI.NumberTheory.Langlands.BLine.PSHBasic
public import OAI.NumberTheory.Langlands.LMS.Grading
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Projecting words in any joint system
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace SlideProjection

open BLine Jensen Filter
open scoped Topology

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
variable (h : A.Same B)

/-- Offset gap, aiming for the projection rank. -/
def wave (i : S A × S B) (x : S h.sum) :=
  gap x (S.sum h i.1 i.2) + (A.dim / h.sum.dim) * rk i.1

lemma wave_bound (i : S A × S B) (x y : S h.sum) :
    |wave h i x - wave h i y| ≤ dist x y := by
  have k (a b : S h.sum) : wave h i a - wave h i b ≤ dist a b := by
    unfold wave
    rw [add_sub_add_right_eq_sub]
    refine (sub_le_iff_le_add.mpr (gap_triangle ..)).trans ?_
    simpa using BTMetric.gap_le_dist a b
  exact abs_sub_le_iff.mpr ⟨k x y,(k y x).trans_eq (dist_comm ..)⟩

lemma settle (x : S h.sum) :
    ∀ᶠ i in atBot ×ˢ atTop, wave h i x = (A.dim / h.sum.dim) * rk (S.proj h x) := by
  obtain ⟨a,b,k⟩ := S.exists_sum_le h x
  obtain ⟨c,d,l⟩ := S.exists_sum_ge h x
  filter_upwards [tendsto_fst.eventually (eventually_le_atBot a),
    tendsto_snd.eventually (eventually_ge_atTop d)] with i hi hj
  rw [wave, gap_eq, S.sup_sum_cut h ((S.sum_mono h hi le_rfl).trans k)
    (l.trans (S.sum_mono h le_rfl hj))]
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [mul_add, mul_sub, S.rk_sum, S.rk_sum]
  have := h.sum.dim_pos
  field_simp
  ring

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]
variable {U : Set (BLine K)}

theorem project {x : K → S h.sum} (op : IsOpen U) (reg : RegOn U x)
    (test : ∀ y, WPSHOn U (fun z => gap (x z) y)) :
    WPSHOn U (fun z => rk (S.proj h (x z))) := by
  suffices g : WPSHOn U (fun z => (A.dim / h.sum.dim) * rk (S.proj h (x z))) by
    have e := div_pos A.dim_pos h.sum.dim_pos
    simpa only [inv_mul_cancel_left₀ e.ne'] using g.const_mul (inv_nonneg.mpr e.le)
  intro p hp
  apply wpshAt_of_tendsto (F := atBot ×ˢ atTop) (w := fun i z => wave h i (x z))
    (op.mem_nhds hp)
  · exact .of_forall fun _ => (test _).add (wpshOn_const _)
  · obtain ⟨M,hM⟩ := reg.bounded p hp
    refine ⟨M,?_⟩
    filter_upwards [tendsto_fst.eventually (settle h (S := S) 0), tendsto_snd.eventually hM]
      with q hq b
    refine le_trans ?_ b
    simpa [hq] using wave_bound h q.1 (x q.2) 0
  · intro z hz
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [tendsto_fst.eventually (settle h (x z)),
      tendsto_snd.eventually (Metric.tendsto_nhds.mp (reg.cont _ hz) ε he)] with q hq he
    rw [← hq, Real.dist_eq]
    exact (wave_bound ..).trans_lt he

theorem word {x : K → S h.sum} {g : Rack.Gens S K} (op : IsOpen U) (hg : On S U g)
    (hx : Expr S (HarmOn U) g x) : WPSHOn U (fun z => rk (S.proj h (x z))) :=
  project h op (hx.regOn hg.reg) (hg.wpshOn hx)

end SlideProjection
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
