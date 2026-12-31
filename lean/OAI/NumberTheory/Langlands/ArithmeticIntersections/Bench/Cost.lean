module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Gear
import OAI.NumberTheory.Langlands.RankedMoments

/-! Bills for movements at one payload scale. -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
open Search Filter ProbabilityTheory

variable {L D : Type} [CompleteLattice L] [Ranked L] [CompleteLattice D] {g n : ℕ}

theorem tail_sq_pos (g n : ℕ) : 0 < tailBase g n ^ 2 := pow_pos (Real.exp_pos _) _

lemma cheap {H : Score L → Score D} {h} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {f c} (hc : 0 ≤ c) (hb : Budgeted H h Λ f c) :
    Cheap H h f (c / (rms f * Λ)) := by
  intro t
  refine (hb t).trans (EReal.coe_le_coe
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hc ?_) ?_))
  · simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · apply inv_le_one_of_one_le₀
      exact Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
    · apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  · exact mul_nonneg (Real.sqrt_nonneg _) hΛ

lemma near [CutOK L] {p : Cfg g n} {f : Score L} (hf : IsSpike p f) : Near p f f :=
  ⟨hf.range,hf.sq,by
    rw [hf.sq]
    exact mul_le_of_le_one_right (mul_nonneg (rk_nonneg _) (sq_nonneg _))
      (sub_le_self _ (by positivity))⟩

variable [CutOK L]

lemma proxy (g n : ℕ) {f : Score L} (hf : f.InRange 0 1) : Proxy g n f f := by
  have hb : f.Bounded := ⟨_,_,hf⟩
  refine ⟨hb.l2, ?_⟩
  rw [Score.d2_self, zero_pow (by decide)]
  exact mul_nonneg (rk_nonneg _) (by positivity)

variable {o : OrdFrame} {T : PlaceTower} {M : First.Machine o T} {Y : o.plan.rows}
  [Ranked D] {p : Cfg g n} {H : Score (Sb (M.gen Y)) → Score D} {h : D → EReal}
  (A : M.Motor p.Λ H h)

include A

lemma cheap_some {f} (hf : f.InRange 0 1) (hP : ∃ c, M.Priced f c) :
    ∃ c, Cheap H h f c := by
  obtain ⟨c,hc⟩ := hP
  have hb := A.budget hf (le_max_left 0 c) (hc.mono (le_max_right _ _)) (le_max_right 0 _)
  exact ⟨_, cheap A.pos.le (le_max_left ..) hb⟩

lemma cheap_eventually {f} (hf : f.InRange 0 1) (hP : ∃ c, M.Priced f c) :
    ∀ᶠ c in atTop, Cheap H h f (c * tailBase g n ^ 2) := by
  obtain ⟨c,hc⟩ := cheap_some A hf hP
  filter_upwards [eventually_ge_atTop (c / tailBase g n ^ 2)]
    with _ hz using hc.mono ((div_le_iff₀ (tail_sq_pos ..)).mp hz)

lemma moves_eventually {f} (hf : f.InRange 0 1) (hP : ∃ c, M.Priced f c) :
    ∀ᶠ c in atTop, Moves H h g n c f := by
  filter_upwards [cheap_eventually A hf hP] with _ hz using ⟨_, proxy _ _ hf, hz⟩

lemma budget {f} (hf : IsSpike p f) {c} (hc : 0 ≤ c)
    (hP : M.Priced f (c * (1 + tolerance n))) :
    Budgeted H h p.Λ f (p.m * c * (1 + tolerance n)) := by
  have hn : 0 ≤ tolerance n := by unfold tolerance; positivity
  apply A.budget hf.range _ hP
  · rw [hf.mean, mul_div_cancel_left₀ _ A.rank.ne', mul_assoc]
  · positivity

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
