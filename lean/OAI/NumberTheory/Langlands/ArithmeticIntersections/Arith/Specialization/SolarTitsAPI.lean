module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.Prism.PrismLimitLayer
import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Asymptotic isometry on a dense arithmetic

Apply the prism layer formula after scaling to the Tits pairing.
Thus it's enough to compare this pairing on indicators of cuts.
By continuity assume them rational. The excess of local overlap
over the generic amount is bounded independently of width:
apply degree supermodularity in the lattice changed according to the
**second** cut.

Ordinary place; we don't assert this at every evaluation.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Langlands

open _root_.Filter _root_.Topology Place

variable {R : Arith} [LMS.CompletionTheory.{0}] [LengthComplete R.G]
  {v : R.Place} (s : Specialization v) [s.Good] (A : Row R.B)

omit [LMS.CompletionTheory.{0}] in
private theorem strip_rk {t : ℝ} (ht : 0 ≤ t) (U : A.bdl.Cut) :
    rk (s.strip 0 t A.bdl U) = t * rk U := by
  rw [(s.strip_sheet A.bdl).rank ht U]
  simp

private theorem overlap_lim {U V : A.bdl.Cut}
    (hU : A.bdl.Rational U) (hV : A.bdl.Rational V) :
    Tendsto (fun t => rk (s.strip 0 t A.bdl U ⊓ s.strip 0 t A.bdl V) / t)
      atTop (𝓝 (rk (U ⊓ V))) := by
  let d := fun X => (A.bdl.d X).toReal
  let c := (d (U⊔V) + d (U⊓V) - d U - d V) / v.weight

  have lim : Tendsto (fun t => rk (U ⊓ V) + c / t) atTop (𝓝 (rk (U ⊓ V))) := by
    simpa using (tendsto_const_nhds (x := rk (U ⊓ V))).add
      (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id)
  suffices h : ∀ᶠ t in atTop, rk (s.strip 0 t A.bdl U ⊓ s.strip 0 t A.bdl V) / t ∈
      Set.Icc (rk (U ⊓ V)) (rk (U ⊓ V) + c / t) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (h.mono fun _ hx => hx.1) (h.mono fun _ hx => hx.2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let f := s.strip 0 t A.bdl
  have m : Monotone f := s.monotone_strip ..
  change rk (f U ⊓ f V) / t ∈ Set.Icc _ _
  constructor
  · rw [le_div_iff₀ ht, mul_comm, ← s.strip_rk A ht.le]
    exact rk_mono (le_inf (m inf_le_left) (m inf_le_right))
  have e (X) (hX : A.bdl.Rational X) :
      (f V).form.d X = ↑(d X + v.weight * rk (f X ⊓ f V)) := by
    have dx : (d X : EReal) = A.bdl.d X :=
      EReal.coe_toReal (A.bdl.d_ne_top _) (Bundle.d_ne_bot.mpr hX)
    unfold f
    rw [s.d_J_lat A, s.J_strip A ht.le, EReal.coe_add, dx]
  have k : (f V).form.d U + (f V).form.d V ≤
      (f V).form.d (U ⊔ V) + (f V).form.d (U ⊓ V) :=
    (f V).form.rep.d_add_d_le U V
  rw [e _ hU, e _ hV, e _ (hU.sup hV), e _ (hU.inf hV),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inf_idem, inf_eq_right.mpr (m le_sup_right), inf_eq_left.mpr (m inf_le_right),
    show rk (f (U ⊓ V)) = _ from s.strip_rk A ht.le _] at k
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', ← sub_le_iff_le_add']
  apply (le_div_iff₀ v.weight_pos).mpr
  linarith only [k]

variable [LMS.JTheory.{0}]

private noncomputable def p (F G : Score2 A.bdl.Cut) : ℝ :=
  A.dim * pairing (s.solar.dir (A.ofScore F)) (s.solar.dir (A.ofScore G))

private noncomputable def z (G : Score2 A.bdl.Cut) (t : ℝ) : v.Total A :=
  ⟨s.app (dilate t (A.ofScore G))⟩

private theorem tendsto_p (F G : Score2 A.bdl.Cut) :
    Tendsto (fun t => (s.prismSystem A).J F (z s A G t) / t)
      atTop (𝓝 (p s A F G)) := by
  have h := ((s.solar.dir (A.ofScore F)).tendsto_pairing
    (s.solar.dir (A.ofScore G)) 0).neg.const_mul A.dim
  rw [neg_neg] at h
  refine h.congr' (.of_forall fun t => ?_)
  dsimp [z]
  rw [s.solar.laws.dir_ray, ← neg_div, ← s.solar.laws.J_eq, ← mul_div_assoc,
    ← s.prismSystem_J]
  rfl

private theorem p_rat {U V : A.bdl.Cut} (hU : A.bdl.Rational U) (hV : A.bdl.Rational V) :
    p s A (.ind U) (.ind V) = pairing (Score2.ind U) (.ind V) := by
  refine tendsto_nhds_unique (tendsto_p ..) ?_
  rw [Score2.pairing_eq, Score2.toScore_ind, Score2.toScore_ind, Score.ind_pair_ind]
  refine (s.overlap_lim A hU hV).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [z]
  rw [s.app_dilate_ind _ ht, s.J_strip A ht.le]

omit [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] in
private theorem continuous_ind {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [MetricSpace L] [RankMetric L] :
    Continuous (Score2.ind : L → Score2 L) := by
  have pair (u v : L) : pairing (Score2.ind u) (.ind v) = rk (u ⊓ v) := by
    rw [Score2.pairing_eq, Score2.toScore_ind, Score2.toScore_ind, Score.ind_pair_ind]
  have norm (u : L) : dist (Score2.ind u) 0 ^ 2 = rk u := by
    rw [← pairing_self, pair, inf_idem]
  have d (u v : L) : dist (Score2.ind u) (.ind v) = √(dist u v) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_eq_rdist u v]
    congr 1
    have h := pair u v
    rw [pairing, norm, norm] at h
    rw [rdist, gap, gap, inf_comm v]
    linarith
  exact continuous_iff_continuousAt.mpr fun u => tendsto_iff_dist_tendsto_zero.mpr
    (by simpa [d] using ((continuous_id'.tendsto u).dist (tendsto_const_nhds (x := u))).sqrt)

private theorem closed_p :
    IsClosed {q : Score2 A.bdl.Cut × Score2 A.bdl.Cut |
      p s A q.1 q.2 = pairing q.1 q.2} := by
  have c := (s.solar.laws.dir_cone A).lipschitz.continuous.comp A.continuous_ofScore
  exact isClosed_eq (continuous_const.mul ((c.comp continuous_fst).pairing
    (c.comp continuous_snd))) (continuous_fst.pairing continuous_snd)

private theorem p_ind [IsDense R] (U V : A.bdl.Cut) :
    p s A (.ind U) (.ind V) = pairing (Score2.ind U) (.ind V) := by
  have c : Continuous (fun q : A.bdl.Cut × A.bdl.Cut =>
      (Score2.ind q.1, Score2.ind q.2)) :=
    (continuous_ind.comp continuous_fst).prodMk (continuous_ind.comp continuous_snd)
  have hm := closure_minimal ?_ ((s.closed_p A).preimage c)
    (A.bdl.dense.prod A.bdl.dense (U,V))
  · exact hm
  intro q h
  change p s A (.ind q.1) (.ind q.2) = pairing (Score2.ind q.1) (.ind q.2)
  exact s.p_rat A h.1 h.2

private theorem p_all_left {G : Score2 A.bdl.Cut} (hg : G.toScore.Bounded)
    (h : ∀ u, p s A (.ind u) G = pairing (Score2.ind u) G)
    (F : Score2 A.bdl.Cut) :
    p s A F G = pairing F G := by
  obtain ⟨a,b,ha,hb⟩ := hg
  let M := |a| + |b|
  have k : G.toScore.InRange (-M) M := by
    exact ⟨(Score.constant_mono (by unfold M; grind)).trans ha,
      hb.trans (Score.constant_mono (by unfold M; grind))⟩
  refine tendsto_nhds_unique (tendsto_p ..) ?_
  rw [Score2.pairing_eq]
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine (s.prismSystem A).tendsto_ratio_pair_of_ind hM ?_ ?_ F.l2 G.l2
  · intro t ht
    unfold z
    rw [← mul_neg]
    apply (s.sends_app _).bounds
    rw [Row.toScore_dilate, Row.toScore_ofScore, Score2.dilate_eq]
    exact k.scale ht.le
  · intro u
    have l := tendsto_p s A (.ind u) G
    rw [h, Score2.pairing_eq] at l
    exact l

variable [IsDense R]

private theorem p_bounded (F G : Score2 A.bdl.Cut) (hg : G.toScore.Bounded) :
    p s A F G = pairing F G := by
  refine p_all_left s A hg (fun u => ?_) F
  have h := p_all_left s A (G := .ind u) (Score.bounded_ind u) (fun _ => p_ind ..) G
  unfold p at *
  rw [pairing_comm, pairing_comm (Score2.ind _)]
  exact h

private theorem p_eq (F G : Score2 A.bdl.Cut) :
    p s A F G = pairing F G := by
  have h : Tendsto (fun n => (F, G.binApprox n)) atTop (𝓝 (F,G)) :=
    tendsto_const_nhds.prodMk_nhds G.tendsto_binApprox
  have k := (s.closed_p A).mem_of_tendsto h
  exact k (.of_forall fun n => s.p_bounded A F (G.binApprox n) (G.finiteStep_binStep n).bounded)

theorem dir_isometry :
    Isometry (fun x : R.generic A => s.solar.dir x) := by
  refine isometry_iff_dist_eq.mpr fun x y => ?_
  have k := s.p_eq A (A.toScore x) (A.toScore y)
  unfold p at k
  rw [Row.ofScore_toScore, Row.ofScore_toScore, Row.pairing_toScore] at k
  have h := mul_left_cancel₀ A.dim_ne_zero k
  rw [pairing, pairing, s.solar.laws.dir_norm, s.solar.laws.dir_norm] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [h])

variable {A} in
theorem tendsto_ratio (x y : R.generic A) :
    Tendsto (fun t => dist (s.solar (dilate t x)) (s.solar (dilate t y)) / t)
      atTop (𝓝 (dist x y)) := by
  rw [← (s.dir_isometry A).dist_eq]
  simpa only [s.solar.laws.dir_ray] using (s.solar.dir x).tendsto_ratio (s.solar.dir y) 0 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
