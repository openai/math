module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Liftable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.RelA.RelABasic

/-!
# Liftable relations recover integral graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


namespace Bridge

variable {A' : ∀ i, (R i).Bundle} {B' : S.Bundle}

theorem Cut.eq_top_iff_rank_quot {b : Bridge p A B} {X Y} (h : b.Cut X Y) :
    Y = ⊤ ↔ Tendsto (fun i => (R i).rank (X i).quot) U.f (𝓝 0) := by
  rw [← top_le_iff, b.Cut_top.le_iff h]
  suffices e : ∀ i, gap ⊤ (X i) = (R i).rank (X i).quot from by simp_rw [e]
  intro i
  rw [gap, top_inf_eq, Sb.rk_top, Sb.rk_eq, sub_eq_iff_eq_add, add_comm]
  exact ((len (R i).G).sb_add_quot _).symm

theorem Cut.eq_bot_iff_rank {b : Bridge p A B} {X Y} (h : b.Cut X Y) :
    Y = ⊥ ↔ Tendsto (fun i => (R i).rank (X i).obj) U.f (𝓝 0) := by
  rw [← le_bot_iff, h.le_iff b.Cut_bot]
  suffices e : ∀ i, gap (X i) ⊥ = (R i).rank (X i).obj from by simp_rw [e]
  intro i
  rw [gap, inf_bot_eq]
  exact (sub_eq_self.mpr (Sb.rk_bot _))

variable {b : Bridge p A B} {b' : Bridge p A' B'}
  {r : ∀ i, RelA (A i).gen (A' i).gen} {t : RelA B.gen B'.gen}

theorem Rel.dom_top_iff (h : b.Rel b' r t) :
    t.dom = ⊤ ↔ Tendsto (fun i => (R i).rank (r i).dom.quot) U.f (𝓝 0) := by
  simp_rw [RelA.dom_eq]
  exact ((b.GenMor_fst b').push h.cut).eq_top_iff_rank_quot


theorem Rel.mulVal_bot_iff (h : b.Rel b' r t) :
    t.mulVal = ⊥ ↔ Tendsto (fun i => (R i).rank (r i).mulVal.obj) U.f (𝓝 0) := by
  simp_rw [RelA.mulVal_eq]
  exact ((b.GenMor_inr b').pull h.cut).eq_bot_iff_rank

theorem exists_lifts_of_liftable (b : Bridge p A B) (b' : Bridge p A' B')
    (h : Liftable U A A' r) : ∃ f, b.Lifts b' r f := by
  have td : Tendsto (fun i => ((A i).bip (A' i)).d (r i).sb) U.f (𝓝 ↑B.deg) := by
    simpa only [Function.comp_def, zero_add, EReal.sub_add_cancel] using Tendsto.comp
      (EReal.continuousAt_add (p := (0,B.deg)) (by simp) (by simp))
      (h.degree.prodMk_nhds (EReal.tendsto_coe.mpr b.tendsto_deg))
  obtain ⟨c,hc⟩ := exists_lt B.deg
  obtain ⟨X,hX⟩ := (b.bip b').exists_Cut_of_tight (tight_of_bdd _ _ (td.eventually_const_le
    (show (c : EReal) < B.deg by exact_mod_cast hc)))
  let t : RelA B.gen B'.gen := .ofSb X
  have ht : b.Rel b' r t := ⟨by simpa [t]⟩
  obtain ⟨g,eg⟩ := t.exists_mor (ht.dom_top_iff.mpr h.domain) (ht.mulVal_bot_iff.mpr h.unique)
  have ex : g.graph = X := by simpa [t] using congrArg RelA.sb eg
  rw [← ex] at hX
  have hg := (B.integral_iff_le_d_graph B' g).mpr (hX.upper td)

  have ed := hg.d_graph_eq
  obtain ⟨f,hf⟩ := hg
  refine ⟨f,⟨?_⟩⟩
  rw [hf]
  refine ⟨hX,?_,?_⟩
  · exact Bundle.d_ne_bot.mp (by rw [ed]; simp)
  · rwa [ed]

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
