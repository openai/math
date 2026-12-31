module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalDebt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma

/-! Window bound implies germ decay of specialization debt. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory Set
open scoped Topology ENNReal

variable {R : Arith} {P : PrimePlaces R}

lemma ReturnGerm.eventually_of_bill (γ : ReturnGerm P) (event : PIndex P → Prop)
    {u : ℝ} (hu : 0 < u)
    (bound : ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ E : (p : Nat.Primes) → P.Eval p → ℝ,
        (∀ p, Continuous (E p)) ∧
        (∀ p e, 0 ≤ E p e) ∧
        (∑ p ∈ returnWindow n (Icc (-C) C), ∫ e, E p e ∂P.law p) ≤ ε ∧
        ∀ p ∈ returnWindow n (Icc (-C) C),
          ∀ e, E p e < deltaPrime p * u → event (n,⟨p,e⟩)) :
    ∀ᶠ i in γ.filter, event i := by
  obtain ⟨C,c⟩ := exists_gt |γ.time|
  have near := Icc_mem_nhds (abs_lt.mp c).1 (abs_lt.mp c).2
  suffices h : ∀ᶠ i in γ.filter,
      i.2.1 ∈ returnWindow i.1 (Icc (-C) C) → event i by
    filter_upwards [h,γ.tendsto_time.eventually near] with i hi ti
    exact hi ((mem_returnWindow bddAbove_Icc).mpr ti)
  apply γ.eventually_of_measure
  refine ENNReal.tendsto_nhds_zero.mpr fun r hr => ?_
  obtain ⟨ε,_,pos,lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  filter_upwards [bound C ((abs_nonneg _).trans_lt c)
    (ε * u) (mul_pos (ENNReal.ofReal_pos.mp pos) hu)] with n hn
  obtain ⟨E,cont,nn,bd,hit⟩ := hn
  rw [pBeta,Measure.sum_apply_of_countable,
    tsum_eq_sum (s := returnWindow n (Icc (-C) C))]
  · have le : (∑ p ∈ returnWindow n (Icc (-C) C),
        (∫ e, E p e ∂P.law p) / u) ≤ ε := by
      rw [← Finset.sum_div]
      exact (div_le_iff₀ hu).mpr bd
    refine le_trans ?_ ((ENNReal.ofReal_le_ofReal le).trans lt.le)
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
      div_nonneg (integral_nonneg (nn p)) hu.le)]
    refine Finset.sum_le_sum fun p hp => ?_
    have markov := mul_meas_ge_le_integral_of_nonneg (μ := P.law p)
      (Eventually.of_forall (nn p))
      ((cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (deltaPrime p * u)
    rw [mul_right_comm] at markov
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).mpr markov))
    rw [Measure.smul_apply,(embedding_sigmaMk p).map_apply,smul_eq_mul,
      ENNReal.ofReal_mul (deltaPrime_positive p).le, ofReal_measureReal]
    apply mul_le_mul' le_rfl
    apply measure_mono (μ := P.law p)
    intro e he
    exact le_of_not_gt (fun g => he (fun _ => hit p hp e g))
  · intro p hp
    rw [Measure.smul_apply,(embedding_sigmaMk p).map_apply]
    rw [show Sigma.mk p ⁻¹' _ = ∅ from eq_empty_iff_forall_notMem.mpr ?_, measure_empty,smul_zero]
    exact fun _ h => h (fun h' => (hp h').elim)

namespace Tape.Label

open TimeGroup
variable {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}


lemma Window.tendsto_evalDebt (h : l.Window m)
    (γ : ReturnGerm P) (hs : γ.Selected m.sample)
    {w D : ℝ} (hw : 0 ≤ w) (hd : 0 < D)
    {K : Set (Profile G)} (hk : IsCompact K) (f : PIndex P → Profile G)
    (hf : ∀ᶠ i in γ.filter, f i ∈ K ∪ (·.right (tauBack i.1)) '' K) :
    Tendsto (fun i : PIndex P =>
        l.evalDebt i.2.1 w (depthLo i.2.1 D) 0 (f i) i.2.2 / deltaPrime i.2.1)
      γ.filter (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall (fun _ =>
    hb.trans_le (div_nonneg (evalDebt_nonneg ..) (deltaPrime_positive _).le)), fun u hu => ?_⟩
  refine ((m.selected_sample γ).mp hs).mp (hf.mp (γ.eventually_of_bill _ hu ?_))
  intro C hc ε hε
  filter_upwards [h hw hk hc hd ε hε] with n en
  obtain ⟨E,cont,nn,bd,cover⟩ := en
  refine ⟨E,cont,nn,bd, fun p hp e small hk' hp' => ?_⟩
  rw [mul_comm] at small
  exact (div_lt_iff₀ (deltaPrime_positive p)).mpr
    ((cover p hp hp' e (depthLo p D) 0 (by simp [depthLo]) _ hk').trans_lt small)

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
