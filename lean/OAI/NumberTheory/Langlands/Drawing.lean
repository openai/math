module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Junction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
import OAI.NumberTheory.Langlands.Budget
import OAI.NumberTheory.Langlands.Row.GenericMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Lovasz

/-! # One transported global symbol (generic levels and law) -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter _root_.MeasureTheory
open scoped _root_.Topology

/-- Copy a flag with prescribed law onto the given cuts. -/
lemma Score2.replay {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    (x : Score2 L) (f : ℝ → M) (hm : Antitone f)
    (hr : ∀ t, rk (f t) = rk (x.ge t))
    (ht : rk (⊤ : M) = rk (⊤ : L)) :
    ∃ y : Score2 M, y.ge = f ∧ y.law = x.law := by
  let := Ranked.metricSpace L
  let z : Score M := {
    ge := f
    ge_eq t := by
      refine eq_of_le_of_rk_ge (le_iInf₂ fun s hs => hm hs.le) ?_
      rw [hr]
      apply ge_of_tendsto ((continuous_rk.tendsto _).comp (x.toScore.tendsto_ge_left t))
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_trans (rk_mono (iInf₂_le s (show s < t from hs))) (hr s).le
    iSup_ge_eq_top := by
      refine eq_of_le_of_rk_ge le_top ?_
      rw [ht]
      apply le_of_tendsto ((continuous_rk.tendsto _).comp x.toScore.tendsto_ge_atBot)
      exact Eventually.of_forall fun s => (hr s).ge.trans (rk_mono (le_iSup f s))
    iInf_ge_eq_bot := by
      refine (eq_of_le_of_rk_ge bot_le ?_).symm
      rw [show rk (⊥ : M) = rk (⊥ : L) by simp [CutOK.rk_bot]]
      apply ge_of_tendsto ((continuous_rk.tendsto _).comp x.toScore.tendsto_ge_atTop)
      exact Eventually.of_forall fun s => (rk_mono (iInf_le f s)).trans (hr s).le
  }
  have hz : z.law = x.law :=
    z.law_unique ⟨inferInstance, fun t => (x.toScore.law_real_Ici t).trans (hr t).symm⟩
  exact ⟨⟨z, by rw [Score.L2,hz]; exact x.l2⟩, rfl, hz⟩

namespace ArithmeticIntersections.Arith.RowBridge

open Geometry.Langlands
open Selection

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S}
    {A : ∀ i, Row (R i).B} {B : Row S.B}
    [∀ i, Full (R i)] [Full S]

/-- Levelwise transport with unchanged laws. -/
structure Drawing (q : RowBridge p A B)
    (x : ∀ i, (R i).generic (A i)) (y : S.generic B) : Prop where
  tight (t) : Tight U (fun i => (A i).bdl) (fun i => ((A i).toScore (x i)).ge t)
  levels (t) : q.Cut (fun i => ((A i).toScore (x i)).ge t) ((B.toScore y).ge t)
  law (i) : displacement 0 (x i) = displacement 0 y
variable {x : ∀ i, (R i).generic (A i)} {y : S.generic B} {q : RowBridge p A B}

lemma Drawing.dist_sq (d : q.Drawing x y) (i) : dist (x i) 0 ^ 2 = dist y 0 ^ 2 := by
  rw [dist_comm, dist_comm y, BTMetric.dist_eq_d₂, BTMetric.dist_eq_d₂,
    ← integral_sq_displacement, d.law, integral_sq_displacement]

lemma Drawing.budget (d : q.Drawing x y) {H : ℝ} (hx : ∀ i, LevelBudget (x i) H) :
    LevelBudget y H := by
  intro t
  rw [EReal.neg_le]
  refine (d.levels t).le_d (Eventually.of_forall fun i => ?_)
  rw [← d.dist_sq i]
  exact EReal.neg_le.mp (hx i t)

lemma Drawing.cost (d : q.Drawing x y)
    (dim : ∀ i, (A i).dim = 1) (dim' : B.dim = 1)
    (hn : ∀ i, (A i).bdl.Neutral) (hn' : B.bdl.Neutral)
    {H : ℝ} (hc : ∀ i, (R i).rowCost (x i) ≤ H)
    (hb : (∀ i, LevelBudget (x i) H) ∨ Subsingleton I) :
    S.rowCost y ≤ H := by
  obtain ⟨i⟩ := NeBot.nonempty U.f
  rcases hb with hb | hb
  · apply (d.budget hb).cost dim' hn'
    exact_mod_cast (show (0 : EReal) ≤ H from
      ((R i).rowCost_nonneg (hn i) (x i)).trans (hc i))
  · apply le_trans _ (hc i)
    rw [rowCost_of_dim_one _ dim', rowCost_of_dim_one _ (dim i),
      Degree.cost, Degree.cost, EReal.neg_le_neg_iff]
    apply eIntegral_mono
    intro t
    rw [(neutral_degree _ (hn i)).layer_eq, (neutral_degree _ hn').layer_eq]
    refine (d.levels t).le_d (Eventually.of_forall fun j => ?_)
    rw [Subsingleton.elim j i]
    exact le_rfl

private lemma tight_single [Subsingleton I] (X : ∀ i, (A i).bdl.Cut) :
    Tight U (fun i => (A i).bdl) X := by
  obtain ⟨i⟩ := NeBot.nonempty U.f
  rw [tight_iff]
  intro ε hε
  choose y hr hy using fun j =>
    (IsDense.dense (A j).bdl).exists_dist_lt (X j) hε
  obtain ⟨z,hz⟩ := hr i
  refine ⟨(R i).deg z.obj, y, Eventually.of_forall fun j => ⟨?_,hy j⟩⟩
  rw [Subsingleton.elim j i, ← hz]
  exact Bundle.deg_le_d_fiber _ _

private lemma as_law (hd : B.dim = 1) (z : S.generic B) :
    displacement 0 z = (B.toScore z).law := by
  rw [← B.diffLaw_toScore_of_dim_one hd, Row.toScore_zero]
  exact Score.diffLaw_zero _
open ProbabilityTheory

theorem draw (q : RowBridge p A B)
    (dim : ∀ i, (A i).dim = 1) (dim' : B.dim = 1)
    {m : Measure ℝ} {c : ℝ} (hl : ∀ i, displacement 0 (x i) = m)
    (hc : ∀ i, dist (x i) 0 ^ 2 = c)
    {H : ℝ} (hb : (∀ i, LevelBudget (x i) H) ∨ Subsingleton I) :
    ∃ y, q.Drawing x y := by
  let s := fun i => (A i).toScore (x i)
  have ht t : Tight U (fun i => (A i).bdl) (fun i => (s i).ge t) := by
    rcases hb with hb | hb
    · refine tight_of_bdd _ (-(gaussianPDFReal 0 c.toNNReal t * H)) ?_
      refine Eventually.of_forall fun i => ?_
      rw [← hc i, EReal.coe_neg]
      exact EReal.neg_le.mp (hb i t)
    · exact tight_single _
  choose f hf using fun t => q.exists_Cut_of_tight (ht t)
  have hm : Antitone f := fun a b h => (hf b).mono (hf a)
    (Eventually.of_forall fun i => (s i).toScore.ge_antitone h)
  have hs i : (s i).law = m := (as_law (dim i) _).symm.trans (hl i)
  have hr i t : rk ((s i).ge t) = m.real (Set.Ici t) := by
    rw [← hs i, Score.law_real_Ici]
  obtain ⟨i⟩ := NeBot.nonempty U.f
  have hr' t : rk (f t) = rk ((s i).ge t) := by
    apply tendsto_nhds_unique (hf t).tendsto_rk
    simp [hr]
  obtain ⟨z,hz,he⟩ := (s i).replay f hm hr' <| by
    rw [Sb.rk_top, Sb.rk_top]
    exact dim'.trans (dim i).symm
  refine ⟨B.ofScore z, ht, ?_, ?_⟩
  · intro t
    rw [Row.toScore_ofScore, hz]
    exact hf t
  · intro j
    rw [hl j, as_law dim', Row.toScore_ofScore, he, hs i]

end ArithmeticIntersections.Arith.RowBridge
end OAI.NumberTheory.Langlands
