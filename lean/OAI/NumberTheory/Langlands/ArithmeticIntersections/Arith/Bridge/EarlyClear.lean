module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Early translates pass bridges into clear cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open ArithmeticIntersections


open WireSys Filter Topology

namespace Bridge

variable {I : Type} {U : UFrame I} {S : Arith} {B : S.Bundle}

private theorem approx_clear {R : I → Arith} {p : Passage U R S}
    {A : ∀ i, (R i).Bundle} (b : Bridge p A B)
    (hn : ∀ᶠ i in U.f, (A i).Neutral) (x : ∀ i, (A i).Cut)
    (h : ∀ ε > (0 : ℝ), ∃ x' : ∀ i, (A i).Cut,
      (∀ᶠ i in U.f, dist (x i) (x' i) < ε) ∧
      Tendsto (fun i => (A i).d (x' i)) U.f (𝓝 0)) :
    ∃ y, b.Cut x y ∧ B.Clear y := by
  have bd (x' : ∀ i, (A i).Cut) (ht : Tendsto (fun i => (A i).d (x' i)) U.f (𝓝 0)) :
      ∀ᶠ i in U.f, ((-1 : ℝ) : EReal) ≤ (A i).d (x' i) :=
    ht.eventually (le_mem_nhds (by exact_mod_cast neg_one_lt_zero))
  have tx : Tight U A x := by
    rw [tight_iff]
    intro ε hε
    obtain ⟨x',h1,h2⟩ := h ε hε
    exact ⟨_, x', (bd x' h2).and h1⟩
  obtain ⟨y,hy⟩ := b.exists_Cut_of_tight tx
  refine ⟨y, hy, ((b.neutral hn).nonpos y).antisymm ?_⟩
  let := p.coherent
  by_contra! hneg
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (Coherent.usc B y 0 hneg)
  obtain ⟨x',h1,h2⟩ := h _ (half_pos hε)
  obtain ⟨y',hy'⟩ := b.exists_Cut_of_tight (tight_of_bdd _ _ (bd x' h2))
  have hd : dist y' y < ε := by
    rw [dist_comm]
    exact (le_of_tendsto (hy.tendsto_dist hy') (h1.mono fun _ hi => hi.le)).trans_lt
      (half_lt_self hε)
  exact (hy'.upper h2).not_gt (hε' hd)

variable {R : Arith} [R.NeutralTensor] {p : Passage U (fun _ => R) S}
  {G : Type*} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X : R.N} {z : I → TimeGroup G}

theorem early_clear (b : Bridge p (fun _ => R.ofN X) B)
    (hd : D.sub.CodesDense) (hs : D.ScalesDegree) (q : D.sub.sys.pred X)
    (hz : Tendsto (fun i => (z i).1.toAdd) U.f atBot) :
    ∃ y, b.Cut (fun i => (D.action.act (z i) q).val) y ∧ B.Clear y := by
  refine b.approx_clear (Eventually.of_forall fun _ => R.neutral_ofN X) _ ?_
  intro ε hε
  obtain ⟨q', hq, hd⟩ := Metric.mem_closure_iff.mp (hd X q) ε hε
  refine ⟨fun i => (D.action.act (z i) q').val, Eventually.of_forall (fun i => ?_), ?_⟩
  · change dist (D.sub.incl (D.action.act (z i) q)) (D.sub.incl (D.action.act (z i) q')) < ε
    simpa only [Emb.dist_app]
  · let c := (R.wireDeg (D.sub.incl q')).toReal
    have hc : (c : EReal) = R.wireDeg (D.sub.incl q') :=
      EReal.coe_toReal (Bundle.d_ne_top (R.ofN X) q'.val) hq
    have ht : Tendsto (fun i => TimeGroup.scale (z i) * c) U.f (𝓝 0) := by
      simpa [TimeGroup.scale] using (Real.tendsto_exp_atBot.comp hz).mul_const c
    apply (show Tendsto (fun i => (↑(TimeGroup.scale (z i) * c) : EReal)) U.f (𝓝 0) by
      simpa using EReal.tendsto_coe.mpr ht).congr
    intro i
    change (↑(TimeGroup.scale (z i) * c) : EReal) = R.wireDeg (D.sub.incl _)
    rw [EReal.coe_mul, hc, ← hs _ (D.sub.incl_mem q'), D.eval_incl]

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
