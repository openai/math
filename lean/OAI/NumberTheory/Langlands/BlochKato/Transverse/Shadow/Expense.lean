module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shadow.Assess
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sending the call windows to infinity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


namespace Shadow

variable {o : Shadow F} {C : FlagChain F.Generic n}
    {Y : m.Index → ℝ → F} {total P : Curve m} {twice : ℝ}
    [F.Sound] [AxisAPI] [BasicAPI]

namespace Clean
variable (c : o.Clean C) (pos : ∀ s, 0 < P.curv s) (h : o.Paid Y total P twice)
include c pos h

lemma integrable_excess (s : m.Index) (i) : Integrable (o.excess s.val (Y s) C i) := by
  have call (t : m.Index) := c.excess_properties t.pos (h.valid t)
  let k (t : m.Index) := P.curv t / P.eval t.val
  have p t : 0 < k t := div_pos (pos t) (eval_pos pos t)
  refine integrable_of_intervalIntegral_norm_bounded
    (((2*o.tally C+twice) - Radar.strain C (o.profile Y))/2 / k s)
    (fun _ => ((call s i).1.intervalIntegrable ..).1) tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  simp_rw [Real.norm_eq_abs, fun x => abs_of_nonneg ((call s i).2 x)]
  rw [le_div_iff₀' (p s)]
  have nn j t : 0 ≤ k t * o.chunk Y C w j t :=
    mul_nonneg (p t).le (intervalIntegral.integral_nonneg (show -w ≤ w by linarith)
      (fun x _ => (call t j).2 x))
  refine le_trans (b := ∑ j, o.surcharge Y C w j P) ?_
    (by linarith only [c.chunks pos h hw])
  exact le_trans (b := o.surcharge Y C w i P)
    (Finset.single_le_sum (fun t _ => nn i t) (Finset.mem_univ s))
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun t _ => nn j t) (Finset.mem_univ i))

lemma energy :
    Radar.strain C (o.profile Y) + o.varianceTerm Y C P ≤ 2 * o.tally C + twice := by
  have limit : Tendsto (fun w => 2 * ∑ i, o.surcharge Y C w i P) atTop
      (𝓝 (o.varianceTerm Y C P)) := by
    simp only [surcharge, varianceTerm, spread, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun s _ => ?_
    rw [variance, mul_left_comm]
    exact ((intervalIntegral_tendsto_integral (c.integrable_excess pos h s i)
      tendsto_neg_atTop_atBot tendsto_id).const_mul _).const_mul _
  exact le_of_tendsto (tendsto_const_nhds.add limit)
    ((eventually_ge_atTop 0).mono fun _ hw => c.chunks pos h hw)

end Clean

omit [F.Sound] [AxisAPI] [BasicAPI] in
lemma still_paid (f : Film o.g o.p o.M.val 1) (pos : ∀ s, 0 < P.curv s) :
    o.Paid (fun s => o.still s.val) 0 P 0 where
  valid s := ⟨F.rolls_triangle .., by
    simp
    exact (Trail.area s.pos zero_le_one).transfer
      ((eventually_ge_atTop 0).mono fun _ => f.triangle s.pos)⟩
  witnesses ε he := ((eventually_ge_atTop 0).mono fun t ht => by
    have cvx : 0 ≤ (t • P).curv := fun s => mul_nonneg ht (pos s).le
    refine ⟨_, fun s => F.rolls_triangle .., o.near_rfl _, polygon ..,
      fun s => o.g.zero (polygon_le_triangle _ _ _ s), ?_⟩
    rw [Budgeted,f.polygon_area cvx,one_mul,ENNReal.toReal_ofReal (by positivity)]
    exact ⟨ENNReal.ofReal_ne_top, by rw [inner_zero_right]; linarith⟩).frequently
