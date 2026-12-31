module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MeasureTheory.Langlands.WeakScaled.WeakIntegral
import OAI.MeasureTheory.Langlands.Weak.WeakRect
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Pairing in a joint position

For fixed high and low L² scores, the pairing is continuous in the position.
Indeed continuity of overlaps gives weak continuity of pair laws; also marginals
are fixed, so the sum of squares serves as a subsidy with continuous integral.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Joint

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory Set Filter _root_.Topology

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} [H.Complete] [L.Complete]
  {Ω : Type} [TopologicalSpace Ω]
  (J : Joint H L Ω) {X : W}

@[simp]
theorem pair_swap (ω : Ω) (F : Score (L.pred X)) (G : Score (H.pred X)) :
    J.swap.pair ω F G = J.pair ω G F := Score.pair_comm ..

theorem pair_ind_ind (ω : Ω) (x : H.pred X) (y : L.pred X) :
    J.pair ω (.ind x) (.ind y) = rk ((J.left ω).app x ⊓ (J.right ω).app y) := by
  simp [pair]

namespace Agree

variable {J} {i : B.Emb H} {j : B.Emb L}

theorem pair_ind_right (h : J.Agree i j) (ω : Ω) (F : Score (H.pred X)) (x : B.pred X) :
    J.pair ω F (.ind (j.app x)) = F.pair (.ind (i.app x)) := by
  simpa only [pair, RankHom.mapScore_ind, WireSys.Emb.rankHom_apply, h ω x,
    WireSys.Emb.rankHom_scale, one_mul] using
    ((J.left ω).rankHom X).pair_mapScore F (.ind (i.app x))

variable [B.Complete]

theorem score (h : J.Agree i j) (ω : Ω) (F : Score (B.pred X)) :
    ((J.left ω).rankHom X).mapScore ((i.rankHom X).mapScore F) =
    ((J.right ω).rankHom X).mapScore ((j.rankHom X).mapScore F) :=
  Score.ext (funext fun _ => h ω _)

theorem pair_right (h : J.Agree i j) (ω : Ω) (F : Score (H.pred X)) (G : Score (B.pred X)) :
    J.pair ω F ((j.rankHom X).mapScore G) = F.pair ((i.rankHom X).mapScore G) := by
  rw [pair, ← h.score, RankHom.pair_mapScore, WireSys.Emb.rankHom_scale, one_mul]

theorem pair_left (h : J.Agree i j) (ω : Ω) (F : Score (B.pred X)) (G : Score (L.pred X)) :
    J.pair ω ((i.rankHom X).mapScore F) G = ((j.rankHom X).mapScore F).pair G := by
  rw [pair, h.score, RankHom.pair_mapScore, WireSys.Emb.rankHom_scale, one_mul]

end Agree

private theorem moment {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {F G : Score A} (hF : F.L2) (hG : G.L2) :
    Integrable (fun p => p.1 ^ 2 + p.2 ^ 2) (F.pairLaw G) ∧
    ∫ p, p.1 ^ 2 + p.2 ^ 2 ∂F.pairLaw G = F.pair F + G.pair G := by
  have a := (F.realizes_fst G).l2_iff.mp hF
  have b := (F.realizes_snd G).l2_iff.mp hG
  rw [← Score.law_pairGrid, integral_add a b]
  refine ⟨a.add b, ?_⟩
  simp only [sq]
  rw [← (F.realizes_fst G).pair (F.realizes_fst G), ← (F.realizes_snd G).pair (F.realizes_snd G)]

variable {F : Score (H.pred X)} {G : Score (L.pred X)}

theorem continuous_pair (hF : F.L2) (hG : G.L2) :
    Continuous fun ω => J.pair ω F G := by
  rw [continuous_iff_continuousAt]
  intro ω
  let μ (w) := (((J.left w).rankHom X).mapScore F).pairLaw (((J.right w).rankHom X).mapScore G)
  have weak : WeakScaled (𝓝 ω) (fun _ => 1) μ (μ ω) := by
    refine ⟨.of_forall fun _ => zero_le_one, ?_⟩
    simp only [Real.toNNReal_one, one_smul]
    refine Weak.tendsto_of_upper dense_univ dense_univ ?_ ?_
    · have mass (w) : (μ w).real univ = H.mass X := by
        rw [Score.pairLaw_real_univ]
        exact ((J.left w).mass_eq X).symm
      change Tendsto (fun w => (μ w).real univ) _ (𝓝 ((μ ω).real univ))
      simp only [mass]
      exact tendsto_const_nhds
    · intro s _ t _
      change Tendsto (fun w => (μ w).real (Ici s ×ˢ Ici t)) _ (𝓝 ((μ ω).real _))
      simp only [μ, Score.pairLaw_real_Ici_prod_Ici]
      exact (J.overlap (F.ge s) (G.ge t)).tendsto ω
  let q (p : ℝ × ℝ) := p.1 ^ 2 + p.2 ^ 2
  have mm (w) : Integrable q (μ w) ∧ ∫ p, q p ∂μ w = F.pair F + G.pair G := by
    simpa only [RankHom.pair_mapScore, WireSys.Emb.rankHom_scale, one_mul] using
      moment (hF.mapScore ((J.left w).rankHom X)) (hG.mapScore ((J.right w).rankHom X))
  have wgt : WeakScaled.Weight μ (μ ω) q :=
    ⟨by unfold q; fun_prop, fun p => add_nonneg (sq_nonneg _) (sq_nonneg _),
      fun w => (mm w).1, (mm ω).1⟩
  have t := weak.subsidy (f := fun p => p.1 * p.2) wgt
    ⟨_, .of_forall fun w => by rw [one_mul, (mm w).2]⟩ wgt
    (by simp only [one_mul, (mm _).2]; exact tendsto_const_nhds)
    (continuous_fst.mul continuous_snd) fun ε hε => ⟨1, fun p => by
      rw [one_mul]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg hε.le (wgt.nonneg p))
      unfold q
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p.1 + p.2)], by nlinarith [sq_nonneg (p.1 - p.2)]⟩⟩
  simp only [one_mul] at t
  exact t

theorem integrable_pair [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hF : F.L2) (hG : G.L2) :
    Integrable (fun ω => J.pair ω F G) μ :=
  (J.continuous_pair hF hG).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### Layer identity in mean -/

private theorem measurable_left {α : Type} [MeasurableSpace α] (f : α → ℝ → ℝ)
    (hm : ∀ t, Measurable fun a => f a t)
    (hl : ∀ a t, Tendsto (f a) (𝓝[<] t) (𝓝 (f a t))) :
    Measurable (Function.uncurry f) := by
  classical
  let d := TopologicalSpace.denseSeq ℝ
  have h (n : ℕ) (p : α × ℝ) : ∃ i, d i ∈ Ioo (p.2 - 1 / (n + 1 : ℝ)) p.2 :=
    (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (sub_lt_self _ (by positivity)))
  have m (n : ℕ) : Measurable fun p => f p.1 (d (Nat.find (h n p))) :=
    Measurable.find (p := fun i (p : α × ℝ) => d i ∈ Ioo (p.2 - 1 / (n + 1 : ℝ)) p.2)
      (fun i => (hm (d i)).comp measurable_fst) (fun _ =>
        (measurableSet_lt (measurable_snd.sub_const _) measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd)) (h n)
  apply measurable_of_tendsto_metrizable m
  rw [tendsto_pi_nhds]
  intro p
  have hi n := (Nat.find_spec (h n p)).2
  have lo n := (Nat.find_spec (h n p)).1.le
  apply (hl p.1 p.2).comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hi⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := p.2)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds lo fun n => (hi n).le

theorem norm_pair_le (hF : F.L2) (hG : G.L2) (ω : Ω) :
    ‖J.pair ω F G‖ ≤ F.pair F + G.pair G := by
  obtain ⟨m, e⟩ := moment (hF.mapScore ((J.left ω).rankHom X)) (hG.mapScore ((J.right ω).rankHom X))
  simp only [RankHom.pair_mapScore, WireSys.Emb.rankHom_scale, one_mul] at e
  rw [← e]
  refine norm_integral_le_of_norm_le m (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [sq_nonneg (p.1 + p.2)]
  · nlinarith [sq_nonneg (p.1 - p.2)]

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem measurable_pair_ind_ge (hF : F.L2) (G : Score (L.pred X)) :
    Measurable fun p : Ω × ℝ => J.pair p.1 F (.ind (G.ge p.2)) := by
  refine measurable_left (fun ω t => J.pair ω F (.ind (G.ge t)))
    (fun _ => (J.continuous_pair hF (Score.bounded_ind _).l2).measurable) fun ω t => ?_
  simp only [pair, RankHom.mapScore_ind]
  have hc := (Score.uniformContinuous_pair_ind (hF.l1.mapScore ((J.left ω).rankHom X))).continuous
  exact (hc.tendsto _).comp ((((J.right ω).rankHom X).continuous.tendsto _).comp
    (G.tendsto_ge_left t))

theorem pair_by_layer [CompactSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (hF : F.Bounded) (hG : G.Bounded) :
    let g t := (∫ ω, J.pair ω F (.ind (G.ge t)) ∂m) - if t ≤ 0 then F.mean else 0
    Integrable g ∧ (∫ ω, J.pair ω F G ∂m) = ∫ t, g t := by
  intro g
  let f ω t := J.pair ω F (.ind (G.ge t)) - if t ≤ 0 then F.mean else 0
  have row ω : J.pair ω F G = ∫ t, f ω t := by
    simpa only [f, pair, RankHom.mapScore_ind, Score.pairLayer, RankHom.ge_mapScore,
      RankHom.mean_mapScore, WireSys.Emb.rankHom_scale, one_mul] using
      ((hF.l2.mapScore ((J.left ω).rankHom X)).pair_by_layer
        (hG.l2.mapScore ((J.right ω).rankHom X))).2
  have col : g = fun t => ∫ ω, f ω t ∂m := by
    funext t
    rw [integral_sub (J.integrable_pair hF.l2 (Score.bounded_ind _).l2) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  suffices hi : Integrable (Function.uncurry f) (m.prod volume) by
    rw [col]
    refine ⟨hi.integral_prod_right, ?_⟩
    simp_rw [row]
    exact integral_integral_swap hi
  have hm : Measurable (Function.uncurry f) :=
    (J.measurable_pair_ind_ge hF.l2 _).sub
      (measurable_const.ite (measurableSet_le measurable_snd measurable_const) measurable_const)
  obtain ⟨a, ha, h⟩ := hG.exists_inRange
  let C := F.pair F + L.mass X + ‖F.mean‖
  have hc : Integrable ((Ioc (-a) a).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _)
  refine (hc.comp_snd m).mono' hm.aestronglyMeasurable (.of_forall ?_)
  rintro ⟨ω, t⟩
  change ‖J.pair ω F (.ind (G.ge t)) - _‖ ≤ (Ioc (-a) a).indicator _ t
  by_cases ht : t ∈ Ioc (-a) a
  · rw [indicator_of_mem ht]
    refine (norm_sub_le ..).trans (add_le_add
      ((J.norm_pair_le hF.l2 (Score.bounded_ind _).l2 ω).trans (add_le_add le_rfl ?_)) ?_)
    · rw [Score.ind_pair_ind, inf_idem]
      exact rk_mono le_top
    · split <;> simp
  · rw [indicator_of_notMem ht]
    rcases le_or_gt t (-a) with h' | h'
    · rw [ite_eq_left (h'.trans (neg_nonpos.mpr ha)), h.ge_eq_top h']
      simp [pair]
    · have hat : a < t := lt_of_not_ge fun hh => ht ⟨h', hh⟩
      rw [ite_eq_right (ha.trans_lt hat).not_ge, h.ge_eq_bot hat]
      simp [pair]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Joint
