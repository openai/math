module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.FinLaw.Basic
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.FinLaw.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite thresholds sampling all single-layer costs

This small toolkit replaces Riemann/grid summation throughout the pump.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open _root_.MeasureTheory Set

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- An exact quadrature for closed-level integrals on (0,K]. -/
structure Samples (p : FinLaw ℝ) (K : ℝ) (X : Score L) : Prop where
  pos : 0 < K
  step : X.FiniteStep
  range : X.InRange 0 K
  sample (f : L → ℝ) :
    ∫ t in Ioc 0 K, f (X.ge t) = K * p.expect (fun i => f (X.ge i))

variable {p : FinLaw ℝ} {K : ℝ} {X : Score L}

theorem Samples.push (h : Samples p K X) {Y : Score M} (f : L → M)
    (e : ∀ i, Y.ge i = f (X.ge i)) :
    Samples p K Y where
  pos := h.pos
  step := (h.step.image f).subset <| by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,mem_range_self i,(e i).symm⟩
  range := by
    constructor
    · rw [← Y.ge_eq_top]
      rw [← Y.iSup_ge_eq_top]
      refine le_antisymm (le_iSup ..) <| iSup_le fun t => ?_
      rcases le_total t 0 with ha|ha
      · rw [e,e,h.range.ge_eq_top ha,h.range.ge_eq_top le_rfl]
      · exact Y.ge_antitone ha
    · intro t
      rw [Score.ge_constant]
      split
      · exact le_top
      rename_i ha
      rw [← Y.iInf_ge_eq_bot]
      refine le_iInf fun s => ?_
      rcases le_total s t with hb|hb
      · exact Y.ge_antitone hb
      · rw [e,e,h.range.ge_eq_bot (not_le.mp ha),
            h.range.ge_eq_bot ((not_le.mp ha).trans_le hb)]
  sample g := by
    simp_rw [e]
    exact h.sample (g ∘ f)

private theorem cells_integral (hX : X.FiniteStep) (K : ℝ) (f : L → ℝ) :
    let μ := volume.restrict (Ioc 0 K)
    letI : Fintype (range X.ge) := hX.fintype
    Integrable (fun t => f (X.ge t)) μ ∧
    ∫ t, f (X.ge t) ∂μ = ∑ x : range X.ge, μ.real {t | X.ge t = x} * f x := by
  classical
  intro μ
  let := hX.fintype
  let s (x : range X.ge) := {t | X.ge t = x}
  have hm (x) : MeasurableSet (s x) := by
    apply Set.OrdConnected.measurableSet
    constructor
    intro a ha b hb t ht
    exact le_antisymm ((X.ge_antitone ht.1).trans_eq ha)
      (le_trans (ge_of_eq hb) (X.ge_antitone ht.2))
  have e : (fun t => f (X.ge t)) =
      (fun t => ∑ x : range X.ge, (s x).indicator (fun _ => f x) t) := by
    funext t
    rw [Finset.sum_eq_single_of_mem ⟨_,mem_range_self t⟩ (Finset.mem_univ _)]
    · simp [s]
    intro x _ hx
    rw [indicator_of_notMem]
    exact fun E => hx <| Subtype.ext <| Eq.symm E
  have hi (x) : Integrable ((s x).indicator (fun _ => f x)) μ :=
    (integrable_const _).indicator (hm _)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun _ _ => hi _), ?_⟩
  rw [integral_finsetSum _ (fun _ _ => hi _)]
  simp_rw [integral_indicator (hm _), setIntegral_const, smul_eq_mul]
  rfl

theorem exists_samples (hK : 0 < K) (hX : X.FiniteStep) (hr : X.InRange 0 K) :
    ∃ p, Samples p K X := by
  let := hX.fintype
  choose t et using (fun x : range X.ge => x.property)
  let m (x : range X.ge) := (volume.restrict (Ioc 0 K)).real {s | X.ge s = x} / K
  have hm : ∑ x, m x = 1 := by
    have e := (cells_integral hX K (fun _ => 1)).2
    simp only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hK.le,
      smul_eq_mul,mul_one] at e
    unfold m
    rw [← Finset.sum_div, ← e, div_self hK.ne']
  refine ⟨(FinLaw.ofFintype m (fun _ => div_nonneg measureReal_nonneg hK.le) hm).map t,
    hK,hX,hr,fun f => ?_⟩
  rw [FinLaw.expect_map, FinLaw.expect_univ, Finset.mul_sum, (cells_integral hX K f).2]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FinLaw.ofFintype_apply, ← mul_assoc, et, mul_div_cancel₀ _ hK.ne']

variable [Ranked L]

namespace Samples

theorem lovasz (h : Samples p K X) (D : Degree L) (hf : ∀ i, D (X.ge i) ≠ ⊥) :
    D.lovasz X = ↑(K * p.expect (fun i => (D (X.ge i)).toReal)) := by
  let f (x) := (D x).toReal
  have e : D.layer X = (Ioc 0 K).indicator (fun t => (f (X.ge t) : EReal)) := by
    funext t
    rw [Degree.layer]
    rcases le_or_gt t 0 with ht|ht
    · simp [indicator,ht.not_gt,ht,h.range.ge_eq_top ht]
    rw [ite_eq_right ht.not_ge, sub_zero]
    rcases le_or_gt t K with hr|hr
    · rw [indicator_of_mem (show t ∈ Ioc 0 K from ⟨ht,hr⟩)]
      exact (EReal.coe_toReal (D.ne_top _) (hf _)).symm
    · rw [indicator_of_notMem (fun hm => hm.2.not_gt hr),h.range.ge_eq_bot hr,D.bot]
  rw [Degree.lovasz,e,eIntegral_indicator measurableSet_Ioc,
      eIntegral_coe (cells_integral h.step K f).1, h.sample]

variable [CutOK L] {Y : Score L}

theorem pair_right (h : Samples p K X) (hf : Y.L1) :
    Y.pair X = K * p.expect (fun i => Y.pair (.ind (X.ge i))) := by
  have e : Y.pairLayer X = (Ioc 0 K).indicator (fun t => Y.pair (.ind (X.ge t))) := by
    funext t
    rw [Score.pairLayer]
    rcases le_or_gt t 0 with ht|ht
    · simp [indicator,ht.not_gt,ht,h.range.ge_eq_top ht]
    rw [ite_eq_right ht.not_ge, sub_zero]
    rcases le_or_gt t K with hr|hr
    · rw [indicator_of_mem (show t ∈ Ioc 0 K from ⟨ht,hr⟩)]
    · rw [indicator_of_notMem (fun hm => hm.2.not_gt hr),
          h.range.ge_eq_bot hr,Score.pair_ind_bot]
  rw [(hf.pair_by_layer h.range.bounded).2,e,integral_indicator measurableSet_Ioc]
  exact h.sample (fun x => Y.pair (.ind x))

theorem pair {q : FinLaw ℝ} (h : Samples p K X) (g : Samples q K Y) :
    X.pair Y = K^2 * p.expect (fun i => q.expect (fun j => rk (X.ge i ⊓ Y.ge j))) := by
  rw [Score.pair_comm, h.pair_right g.range.l2.l1,
      sq,mul_assoc]
  congr 1
  rw [← FinLaw.expect_const_mul]
  refine FinLaw.expect_congr _ fun i _ => ?_
  rw [Score.pair_comm, g.pair_right (Score.bounded_ind _).l2.l1]
  simp only [Score.ind_pair_ind]

theorem d2_sq (h : Samples p K X) (g : Samples p K Y) :
    X.d2 Y ^ 2 = K^2 * p.expect (fun i => p.expect (fun j =>
      gap (X.ge (max i j)) (Y.ge (min i j)) +
      gap (Y.ge (max i j)) (X.ge (min i j)))) := by
  rw [Score.d2_sq h.range.l2 g.range.l2, two_mul,
      show X.pair Y + X.pair Y = X.pair Y + Y.pair X by rw [Score.pair_comm],
      h.pair h,g.pair g,h.pair g,g.pair h,
      ← mul_add, ← mul_add, ← mul_sub]
  congr 1
  simp_rw [← FinLaw.expect_add, ← FinLaw.expect_sub]
  refine p.expect_congr fun i _ => p.expect_congr fun j _ => ?_
  unfold gap
  rcases le_total i j with e|e
  · rw [inf_eq_right.mpr (X.ge_antitone e), inf_eq_right.mpr (Y.ge_antitone e),
        min_eq_left e, max_eq_right e,
        inf_comm (X.ge i) (Y.ge j), inf_comm (Y.ge i) (X.ge j)]
    ring
  · rw [inf_eq_left.mpr (X.ge_antitone e), inf_eq_left.mpr (Y.ge_antitone e),
        min_eq_right e, max_eq_left e]
    ring

end Samples

open Filter Topology

variable [Ranked M] [CutOK M]

omit [Ranked L] in
/-- Apply a map of cuts to a score when possible. -/
def mapCuts (f : L → M) (Y : Score L) : Score2 M :=
  Classical.epsilon fun Z => ∀ i, Z.ge i = f (Y.ge i)

variable [CutOK L]

private theorem flat (hX : X.FiniteStep) (t : ℝ) :
    ∃ s < t, X.ge s = X.ge t := by
  let := Ranked.metricSpace L
  have hc : IsClosed (X.ge '' Iio t) :=
    (hX.subset (image_subset_range ..)).isClosed
  exact hc.mem_of_tendsto (X.tendsto_ge_left t)
    (mem_of_superset self_mem_nhdsWithin (fun s hs => ⟨s,hs,rfl⟩))

theorem mapCuts_ge (hX : X.FiniteStep) {f : L → M} (hf : Monotone f)
    (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) (i : ℝ) :
    (mapCuts f X).ge i = f (X.ge i) := by
  obtain ⟨a,b,h⟩ := hX.bounded
  let Y : Score M := {
    ge := fun t => f (X.ge t)
    ge_eq := by
      intro t
      obtain ⟨s,hs,e⟩ := flat hX t
      exact le_antisymm (le_iInf₂ fun r hr => hf (X.ge_antitone hr.le)) <|
        iInf₂_le_of_le s hs (le_of_eq (congrArg f e))
    iSup_ge_eq_top := top_unique (le_iSup_of_le a (by rw [h.ge_eq_top le_rfl,ht]))
    iInf_ge_eq_bot := bot_unique (iInf_le_of_le (b+1) (by rw [h.ge_eq_bot (lt_add_one b),hb]))
  }
  have hY : Y.FiniteStep := (hX.image f).subset <| by
    rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t,rfl⟩
  have : ∃ Z : Score2 M, ∀ t, Z.ge t = f (X.ge t) := ⟨⟨_,hY.bounded.l2⟩,fun _ => rfl⟩
  exact Classical.epsilon_spec this i

end OAI.NumberTheory.Langlands.BlochKato.Pump
