module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Compound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology ENNReal

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L : P.RAb}

/-! ## Closedness criterion -/

private lemma closed_of_limit [P.Saturated] (B : Balls L) (S : Subobject L)
    (hs : Tendsto (fun t => h (S.part ⊓ B.ball t) 0) (𝓝[>] 0) (𝓝 0)) :
    B.IsClosed S := by
  apply h_eq_zero.mp
  by_contra H
  obtain ⟨ε,hε,sum⟩ := ENNReal.exists_pos_sum_of_countable' H ℕ
  /- Choose a rapidly decreasing sequence of radii. -/
  obtain ⟨u,hu,hu',lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have k : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, .of_forall hu'⟩
  obtain ⟨m,hm,he⟩ := extraction_forall_of_eventually fun n =>
    (hs.comp k).eventually (ge_mem_nhds (hε n))
  let t n := u (m n) / 2
  have pos n : 0 < t n := half_pos (hu' _)
  have limit : Tendsto t atTop (𝓝 0) := by
    simpa using (lim.comp hm.tendsto_atTop).div_const 2
  refine sum.not_ge (h_le fun U z hz => Part.cost_le_loc ?_)
  /- Simultaneous local approximants. -/
  refine (Loc.all fun n => (Part.add_apply ..).mp (B.cl_le _ (pos n) hz)).mono ?_
  intro V f hf
  choose x y hx hy e using hf
  have diff (n) : (S.part ⊓ B.ball (u (m n))).has (x (n+1) - x n) := by
    refine ⟨S.isGroup_part.sub (hx _) (hx _), ?_⟩
    have eq : x (n+1) - x n = y n - y (n+1) := by
      rw [sub_eq_sub_iff_add_eq_add, e, add_comm, e]
    rw [eq]
    refine B.ball_mono ?_ (B.sub_mem (pos _).le (pos _).le (hy _) (hy _))
    have := hu (hm (Nat.lt_succ_self n))
    dsimp [t]; linarith
  /- Pay the sum of costs to freeze all approximants. -/
  let p (n) {W : P.C} (g : W ⟶ V) := L.res g (x (n+1) - x n) = 0
  refine (cost_mono ?_).trans (cost_all_nat p ε ?_ ?_)
  · intro W g hg
    have h (n) : L.res g (x n) = L.res g (x 0) := by
      induction n with
      | zero => rfl
      | succ n ih => exact (by simpa [p, sub_eq_zero] using hg n : L.res g (x (n+1)) = L.res g (x n)).trans ih
    have ee : L.res g (L.res f z) = L.res g (x 0) := by
      refine sub_eq_zero.mp (B.eq_zero fun r hr => ?_)
      obtain ⟨n,hn⟩ := (limit.eventually (ge_mem_nhds hr)).exists
      rw [← h n, ← e n, PreAb.res_add, add_sub_cancel_left]
      exact B.ball_mono hn ((B.ball _).res g (hy n))
    rw [ee]
    exact S.part.res g (hx _)
  · intro n _ _ g a hg
    unfold p at *
    rw [Pre.res_comp, hg, PreAb.res_zero]
  · intro n W g
    apply le_trans _ (he n)
    have := cost_le_h 0 ((S.part ⊓ B.ball (u (m n))).res g (diff n))
    simpa [p, Part.cost, ← Part.bot_eq_zero] using this

/-! ## Discrete truncation -/

namespace Net

private def grain (N : Net L) : Balls N.D where
  ball r := (Balls.unit _).ball r ⊓ N.slice r
  ball_nonpos h := by rw [Balls.ball_nonpos _ h, bot_inf_eq]
  neg_ball r := by rw [Balls.unit_ball]; split <;> simp [neg_slice]
  add_ball hr hs :=
    le_inf ((add_le_add inf_le_left inf_le_left).trans (Balls.add_ball _ hr hs))
      ((add_le_add inf_le_right inf_le_right).trans (N.add_slice hr hs))
  sep := bot_unique ((iInf₂_mono fun _ _ => inf_le_left).trans_eq (Balls.sep _))
  exhaust := by
    refine top_unique ((le_of_eq N.exhaust.symm).trans (iSup_le fun r =>
      le_iSup_of_le (max r 1) (le_inf ?_ (N.slice_mono (le_max_left ..)))))
    rw [Balls.unit_ball, _root_.ite_eq_right (not_lt.mpr (le_max_right ..))]
    exact le_top

private lemma grain_complete (N : Net L) : N.grain.Complete := by
  intro U x r hr hs hx
  obtain ⟨y,hy⟩ := Balls.unit_complete.exists_hasLim x r hr hs fun n => (hx n).1
  refine ⟨y, Balls.HasLim.bounds (fun t _ => ?_) hr hs hx⟩
  filter_upwards [hy (1/2) (by norm_num)] with n hn
  rw [Balls.unit_ball, _root_.ite_eq_left (by norm_num), Part.bot_apply] at hn
  rw [hn]
  exact Part.zero _

namespace Profile

open Real (log exp)

variable {N : Net L} (g : N.Profile) {a : Scale}

include g

lemma source : LCDiscrete (N.zoom 1).D := by
  let B : Gauge (N.zoom 1).D := ⟨_, grain_complete _⟩
  have ht t : h (B.ball t) 0 ≤ ENNReal.ofReal (N.b t) :=
    (h_mono_left inf_le_right _).trans_eq (g.integral_slice t)
  have hc : B.IsLC := by
    intro s _ ε hε
    filter_upwards [eventually_gt_atTop 0, g.sublinear.eventually (ge_mem_nhds hε)] with t hp h
    exact (h_anti_right _ bot_le).trans ((ht t).trans <|
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp h))
  exact (hc.discrete_iff zero_lt_one).mpr ((ht 1).trans_lt ENNReal.ofReal_lt_top).ne

/-! ## Dimension -/

lemma rank (ha : a.Large) : (g.ban ha).rank = ENNReal.ofReal g.d := by
  refine tendsto_nhds_unique ((g.ban ha).h_ball_limit) ?_
  have e : Tendsto (fun t => log (1 + exp (-t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by simp)
  have lim : Tendsto (fun t => g.d * (log (1+exp (-t)) - -t) / t) atTop (𝓝 g.d) := by
    have f := ((e.div_atTop tendsto_id).add_const 1).const_mul g.d
    rw [zero_add, mul_one] at f
    refine f.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [id_eq]
    field
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_ofReal lim) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have lb := g.ball_lower ha zero_lt_one (Real.exp_pos (-t))
    rw [Real.log_one, Real.log_exp, zero_sub, neg_neg] at lb
    refine le_trans ?_ (ENNReal.div_le_div_right lb _)
    rw [← ENNReal.ofReal_div_of_pos ht, mul_div_cancel_right₀ _ ht.ne']
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have ub := g.ball_upper ha zero_lt_one (Real.exp_pos (-t))
    rw [Real.log_exp] at ub
    rw [ENNReal.ofReal_div_of_pos ht]
    exact ENNReal.div_le_div_right ub _

lemma target (ha : a.Large) : (g.ban ha).Finite :=
  Ban.finite_iff.mpr (by rw [g.rank]; exact ENNReal.ofReal_ne_top)

lemma dim (ha : a.Large) : Vol.dim (N.zoom a).X = g.d := by
  change (g.ban ha).dim = _
  rw [← Ban.toReal_rank, g.rank, ENNReal.toReal_ofReal g.nonneg]

/-! ## Integral realization -/

lemma tally (a : Scale) {r : ℝ} (hr : 0 ≤ r) :
    h ((imageSubobject (N.iota a)).part ⊓ (N.zoom a).balls.ball r) 0 +
      (kernel (N.iota a)).entropy = ENNReal.ofReal (Function.rightLim N.b r) := by
  rw [← g.count a hr, count_preimage, ← h_image_of_mono
    (Part.preimage ..) _ (imageSubobject (N.iota a)).arrow, Part.image_preimage, Part.image_zero]
  rfl

/-- Length of the kernel of the integral form. -/
lemma kernel_entropy (a : Scale) :
    (kernel (N.iota a)).entropy = ENNReal.ofReal (Function.rightLim N.b 0) := by
  simpa using g.tally a (le_refl 0)

/-- Counting on the image lattice. -/
lemma image_count (a : Scale) {r : ℝ} (hr : 0 ≤ r) :
    h ((imageSubobject (N.iota a)).part ⊓ (N.zoom a).balls.ball r) 0 =
      ENNReal.ofReal (Function.rightLim N.b r - Function.rightLim N.b 0) := by
  rw [ENNReal.ofReal_sub _ (g.right_nonneg _), ← g.tally a hr, g.kernel_entropy,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

lemma closed (ha : a.Large) : LCClosed (imageSubobject (N.iota a)) := by
  apply ((g.target ha).isLC.isClosed_iff _).mp
  apply closed_of_limit
  have hright := continuousWithinAt_rightLim_Ici (g.b_mono.tendsto_rightLim 0)
  have lim : Tendsto (Function.rightLim N.b) (𝓝[>] 0) (𝓝 (Function.rightLim N.b 0)) :=
    hright.mono Set.Ioi_subset_Ici_self
  have t := ENNReal.tendsto_ofReal (lim.sub_const (Function.rightLim N.b 0))
  rw [sub_self, ENNReal.ofReal_zero] at t
  exact t.congr' (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) =>
    (g.image_count a hr.le).symm)

private lemma realization (ha : a.Large) :
    IsForm (N.iota a) ∧ integralOrigin (N.iota a) - (g.ban ha).ballOrigin = g.c := by
  have kc : LCFinite (kernel (N.iota a)) := by
    show _ ≠ ⊤
    rw [g.kernel_entropy]
    exact ENNReal.ofReal_ne_top
  have hc : (g.ban ha).CanCount (N.iota a) :=
    ⟨g.target ha, g.source, kc, g.closed ha⟩
  refine (hc.tendsto_iff _).mp (g.right_asymptotic.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  change _ = (h (((N.zoom a).balls.ball t).preimage (N.iota a)) 0).toReal -
    Vol.dim (N.zoom a).X * log t
  rw [g.dim ha, g.count a ht, ENNReal.toReal_ofReal (g.right_nonneg _)]

lemma isForm (ha : a.Large) : IsForm (N.iota a) :=
  (g.realization ha).1

lemma integral_origin (ha : a.Large) :
    integralOrigin (N.iota a) + volR ((N.zoom a).balls.ball 1) = g.c := by
  simpa [Ban.ballOrigin] using! (g.realization ha).2

end Profile
end Net
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
