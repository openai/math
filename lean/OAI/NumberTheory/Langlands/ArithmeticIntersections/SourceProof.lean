module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.WindowProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SourceContact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Focus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Density

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Tape.Label

open Filter TimeGroup
open scoped Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]
variable [R.Excess] [HaveTapeRank]

lemma Phase.source_cheap (h : l.Phase m) {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    (t.T w).Cheap (fun n => l.kernel w (f.right (tauBack n))) := by
  intro ε he
  rcases hw.eq_or_lt with rfl|hw
  · have top (g) : l.kernel 0 g = ⊤ := by
      refine eq_of_le_of_rk_ge le_top ?_
      exact ((Sb.rk_top (t.T 0).gen).trans ((h.tape.rank le_rfl).trans (mul_zero _))).trans_le
        (rk_nonneg _)
    filter_upwards with n
    refine ⟨⊤, by simpa [top] using he.le, ?_⟩
    rw [Bundle.d_top,(h.tape.neutral le_rfl).deg,EReal.coe_le_coe_iff]
    linarith
  obtain ⟨c,a⟩ := h.separation.approx_tariff h.label h.tape hw f (div_pos he h.tape.mult_pos)
  have lim : Tendsto (fun n => c * Real.exp (-n) * t.mult) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).mul_const t.mult
  filter_upwards [lim.eventually (ge_mem_nhds he)] with n hn
  obtain ⟨g,_,tar,near⟩ := a (-n)
  refine ⟨l.kernel w g,?_,?_⟩
  · rw [dist_comm]
    refine ((h.label.kernel_laws h.tape hw.le).rdist_le ..).trans ?_
    rw [mul_comm]
    exact ((lt_div_iff₀ h.tape.mult_pos).mp near).le
  · have rt := (tar.regular h.label h.tape).kernel_rat h.label h.tape hw.le
    have bd := tar.bound h.label h.tape h.interpolates hw.le ∅ 0 0 (by simp)
    rw [Finset.sum_empty] at bd
    change c * Real.exp (-n) * t.mult ≤ ε at hn
    rw [← EReal.coe_toReal (Bundle.d_ne_top _ _) (Bundle.d_ne_bot.mpr rt),EReal.coe_le_coe_iff]
    linarith

lemma Phase.finish_source [EvalRank] [HaveTapeRow] (h : l.Phase m) (win : l.Window m) :
    l.source.Good m.sample 1 where
  toRankLaws := h.interpolates.rankLaws h.label h.tape
  visible hw := h.separation.visible_kernel h.label h.tape hw
  cheap hw := h.source_cheap hw
  canFocus := by
    intro w _ z D hz δ hd
    obtain ⟨f,_,hf⟩ := h.separation.exists_focus h.label h.tape h.interpolates hz hd
    exact ⟨f,hf w⟩
  contact := source_contact win (fun _ => h.validAt)
  sample := h.motion.sample h.horizon

end Tape.Label

public theorem tapeSourceProof [∀ R : Arith, R.Excess] [HaveTapeRank]
    [WindowTranslation] [Arith.EvalRank] [HaveTapeRow] :
    HaveTapeSource where
  result h := ⟨h.window_proof,h.finish_source h.window_proof⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
