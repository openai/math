module

public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import Mathlib.Tactic.LinearCombination

/-!
# Bounded finite rounding and respecting a parallel locus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem step_of_finite_range (X : Score L) (f : ℝ → ℝ)
    (hf : (range f).Finite) (hm : Monotone f) :
    (X.map f hm).FiniteStep :=
  (hf.powerset.image (fun s => X.grid.cut (f ⁻¹' s))).subset <| by
    rintro _ ⟨i,rfl⟩
    refine ⟨Ici i ∩ range f,inter_subset_right,?_⟩
    have e : f ⁻¹' (Ici i ∩ range f) = {x | i ≤ f x} := by ext; simp
    exact (congrArg X.grid.cut e).trans ((X.realizes.map f hm).cut_ge i)

private theorem roundMap {μ : Measure ℝ} [IsFiniteMeasure μ]
    (mass : μ.real univ = 1) {K ε : ℝ} (hk : 0 < K)
    (ae : ∀ᵐ x ∂μ, x ∈ Icc (-K) K) (int : Integrable (fun x => x) μ)
    (zero : ∫ x, x ∂μ = 0) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (range f).Finite ∧ ∫ x, f x ∂μ = 0 ∧
      ∀ x ∈ Icc (-K) K, -K ≤ f x ∧ f x ≤ K ∧ |x - f x| ≤ ε := by
  let d := min K (ε/2)
  have hd : 0 < d := lt_min hk (half_pos hε)
  let a := (K - d)/K
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (min_le_left ..)) hk.le
  have ak : a*K = K-d := div_mul_cancel₀ _ hk.ne'
  let r (x : ℝ) := ⌊a*x/d⌋
  have rm : Monotone r := fun _ _ h => Int.floor_mono (by gcongr)
  let clip x := min K (max (-K) x)
  let g (x : ℝ) := (r (clip x) : ℝ) * d
  have gm : Monotone g := by
    intro x y h
    unfold g clip
    gcongr
    exact rm (by gcongr)
  have gap (x) (hx : x ∈ Icc (-K) K) : a*x - d ≤ g x ∧ g x ≤ a*x := by
    unfold g clip r
    rw [max_eq_right hx.1, min_eq_right hx.2]
    refine ⟨?_, (le_div_iff₀ hd).mp (Int.floor_le _)⟩
    linear_combination (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (a*x/d))
  have gi : Integrable g μ := by
    refine (integrable_const (|g (-K)| + |g K|)).mono' gm.measurable.aestronglyMeasurable ?_
    refine ae.mono fun x hx => ?_
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [gm hx.1,neg_abs_le (g (-K)),abs_nonneg (g K)],
        by linarith [gm hx.2,le_abs_self (g K),abs_nonneg (g (-K))]⟩
  let c := ∫ x, g x ∂μ
  have hi := int.const_mul a
  have c₀ : c ≤ 0 := by
    simpa only [integral_const_mul a (fun x => x),zero,mul_zero] using
      integral_mono_ae gi hi (ae.mono fun x hx => (gap _ hx).2)
  have c₁ : -d ≤ c := by
    have h := integral_mono_ae (hi.sub (integrable_const d)) gi (ae.mono fun x hx => (gap _ hx).1)
    simp only [Pi.sub_apply] at h
    rwa [integral_sub hi (integrable_const d), integral_const_mul a (fun x => x), zero,mul_zero,
      integral_const,mass,one_smul,zero_sub] at h
  refine ⟨fun x => g x - c,fun _ _ h => sub_le_sub (gm h) le_rfl,?_,?_,?_⟩
  · refine ((finite_Icc (r (-K)) (r K)).image (fun i : ℤ => (i:ℝ)*d - c)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨r (clip x),⟨rm (le_min (by linarith) (le_max_left ..)),rm (min_le_left ..)⟩,rfl⟩
  · rw [integral_sub gi (integrable_const c),integral_const,mass,one_smul]
    exact sub_self _
  · have hn : 0 ≤ 1 - a :=
      sub_nonneg.mpr <| (div_le_one hk).mpr (by linarith)
    have de : d ≤ ε/2 := min_le_right ..
    rintro x hx
    obtain ⟨l,u⟩ := gap x hx
    refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
    · linear_combination a*hx.1 + ak + c₀ + l
    · linear_combination a*hx.2 + ak + c₁ + u
    · linear_combination (1-a)*hx.1 - ak + c₁ + u + 2*de
    · linear_combination (1-a)*hx.2 - ak + c₀ + l + 2*de

/-- Centered finite-step rounding within a fixed range. -/
theorem round (rank : rk (⊤:L) = 1) (X : Score2 L) (zero : X.mean = 0)
    {K ε : ℝ} (hk : 0 < K) (hr : X.InRange (-K) K) (hε : 0 < ε) :
    ∃ (Y : Score2 L) (f : ℝ → ℝ) (hm : Monotone f),
      Y.toScore = X.map f hm ∧ Y.mean = 0 ∧ Y.InRange (-K) K ∧
      Y.FiniteStep ∧ dist X Y ≤ ε := by
  have r := X.law_real_univ.trans rank
  have ae := Score.ae_mem_iff.mpr hr
  obtain ⟨f,hm,hf,h0,bd⟩ := roundMap r hk ae X.l2.l1 zero hε
  have kk : -K ≤ K := by linarith
  have h := (hr.map f hm).mono (bd _ ⟨le_rfl,kk⟩).1 (bd _ ⟨kk,le_rfl⟩).2.1
  refine ⟨⟨_,h.l2⟩,f,hm,rfl,?_,h,step_of_finite_range _ _ hf hm,?_⟩
  · exact (X.realizes.map f hm).mean.trans <| by rw [Score.law_grid,h0]
  · change X.d2 (X.map f hm) ≤ _
    rw [X.realizes.d2 (X.realizes.map f hm),Score.law_grid]
    refine Real.sqrt_le_iff.mpr ⟨hε.le,?_⟩
    rw [← mul_one (ε^2),← r]
    refine (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge).trans (norm_integral_le_of_norm_le_const ?_)
    refine ae.mono fun x hx => ?_
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bd _ hx).2.2 _

open Filter Topology

private theorem cut_cont [MetricSpace L] [RankMetric L] (U : Score2 L) :
    Continuous fun x => U.pair (.ind x) := by
  have sq (V W : Score2 L) :
      dist V W ^ 2 = V.pair V + W.pair W - 2 * V.pair W :=
    Score.d2_sq V.l2 W.l2
  have e (x y : L) : dist (Score2.ind x) (.ind y) = √(dist x y) := by
    rw [← Real.sqrt_sq dist_nonneg, sq,dist_eq_rdist]
    simp only [Score2.toScore_ind, Score.ind_pair_ind, inf_idem, rdist, gap, inf_comm y x]
    ring_nf
  have ci : Continuous (Score2.ind (L := L)) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      tendsto_iff_dist_tendsto_zero.mpr ?_
    simpa [e] using ((tendsto_id (α:=L) (x:=𝓝 x)).dist (tendsto_const_nhds (x:=x))).sqrt
  have c : Continuous (fun x => rk (x:L)) := continuous_rk
  have p (x) : U.pair (.ind x) = (U.pair U + rk x - dist U (.ind x)^2)/2 := by
    rw [sq, Score2.toScore_ind, Score.ind_pair_ind, inf_idem]
    ring
  simp_rw [p]
  exact ((continuous_const.add c).sub ((continuous_const.dist ci).pow _)).div_const _

open scoped RankMetric in
/-- If the polarization deficit against a centered opposing pair is zero,
it stays zero on monotone score transforms. -/
theorem parallel_map (U V X Y : Score2 L)
    (mu : U.mean = 0) (mv : V.mean = 0)
    (nonpos : ∀ x, U.pair (.ind x) + V.pair (.ind x) ≤ 0)
    (zero : U.pair X + V.pair X = 0)
    {f : ℝ → ℝ} {hm : Monotone f} (e : Y.toScore = X.map f hm) :
    U.pair Y + V.pair Y = 0 := by
  let := Ranked.metricSpace L
  let p x := -(U.pair (.ind x) + V.pair (.ind x))
  let s := {x | p x = 0}
  have closed : IsClosed s :=
    isClosed_eq ((cut_cont U).add (cut_cont V)).neg continuous_const

  have key (Z : Score2 L) : U.pair Z + V.pair Z = 0 ↔ ∀ᵐ t, Z.ge t ∈ s := by
    obtain ⟨a,b⟩ := U.l2.pair_by_layer Z.l2
    obtain ⟨c,d⟩ := V.l2.pair_by_layer Z.l2
    have neg (t) : p (Z.ge t) = -(U.pairLayer Z t + V.pairLayer Z t) := by
      simp [p, Score.pairLayer, mu, mv]
    rw [b,d, ← integral_add a c, ← neg_eq_zero, ← integral_neg]
    have nn : 0 ≤ (fun t => -(U.pairLayer Z t + V.pairLayer Z t)) :=
      fun t => le_trans (neg_nonneg.mpr (nonpos _)) (neg t).le
    rw [integral_eq_zero_iff_of_nonneg nn (a.add c).neg]
    simp_rw [← neg]
    rfl

  have dense := Measure.dense_of_ae ((key X).mp zero)
  have ge (t) : X.ge t ∈ s := by
    refine closed.mem_of_frequently_of_tendsto ?_ (X.tendsto_ge_left t)
    intro h
    obtain ⟨a,lt,w⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
    obtain ⟨u,hu,v⟩ := dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr lt)
    exact w hu v
  have gt (t) : Y.gt t ∈ s := by
    rw [e, Score.gt_map, iSup_subtype']
    rcases isEmpty_or_nonempty {u // t < f u} with h | h
    · rw [iSup_of_empty]
      simp [s,p]
    have anti : Antitone (fun u : {u // t < f u} => X.ge u) :=
      fun _ _ h => X.ge_antitone h
    exact closed.mem_of_tendsto (tendsto_atBot_iSup anti) (.of_forall fun u => ge u)
  exact (key Y).mpr <| .of_forall fun t =>
    closed.mem_of_tendsto (Y.tendsto_gt_left t) (.of_forall gt)

end OAI.NumberTheory.Langlands.BlochKato.Pump
