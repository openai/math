module

import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Positive-depth gates readable at approved components -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Context Forms PrimeSpectrum Sites

variable {k : Type} [Field k] {G : Ground} (g : Game G k) {A : Arena G} (s : Scores A g.R)

/-- Positive depth conditional on one leg. -/
def Depth {n} (i : Fin n) (u : g.Chart (free G.Z n)) : Prop :=
  ∃ (U : Set G.Pt) (δ : ℝ), IsOpen U ∧ U.Nonempty ∧ 0 < δ ∧
    ∀ z, z i = 1 → ∀ p ∈ U, (δ : EReal) ≤ s.depth (A.inc p) (g.read z u)

/-- Banner: open gate inequalities for every approved component. -/
def Banner {n} (C : Set (Component (.of k (g.Chart (free G.Z n))))) : Prop :=
  ∀ c ∈ C, ∀ j, ∃ u, c.locus j ≤ basicOpen u ∧ ∃ i, g.Depth s i u

variable {g s} [G.Top] [s.Play g.model] (o : G.Retained)
  (hl : (g.stage (free G.Z 1)).Localizes 1 s)
include hl

private theorem yoke (j : ℕ) :
    ∃ (w : Pattern G.Pt), w.carrier ⊆ (o.slot j : Set G.Pt) ∧ ∃ u,
      (∀ x ∈ (g.stage (free G.Z 1)).unaryIdeal 1 s w, u ∣ x) ∧ g.Depth s 0 u := by
  obtain ⟨p,hp⟩ := o.nonempty j
  obtain ⟨F,w,hF,hw,u,hu⟩ :=
    hl.gate_avoid (.baseOn _) (o.open_slot j) Set.Subset.rfl

  obtain ⟨δ,hδ,e⟩ := hu.pass hF p hp
  obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp e
  refine ⟨w, hw, u, fun _ => hl.dvd_of_mem hu, U, δ, ho, ⟨_,hm⟩, hδ, fun z hz => ?_⟩
  have : z = 1 := funext fun i => by rw [Subsingleton.elim i 0]; exact hz
  subst z
  exact fun _ h => hU h

lemma SingleRules.banner (h : g.SingleRules s) :
    g.Banner s ((g.xMarks s o).approvals.approved (g.origin _)) := by
  rintro _ ⟨r,rfl⟩ j
  obtain ⟨w, hw, u, hd, hu⟩ := yoke o hl j
  rw [← h.single_on] at hd
  refine ⟨u,(r.compatible _ j).trans ?_,0,hu⟩
  exact (h.single.patch_anti (show w.foot ≤ _ from hw) _).trans
    (h.single.patch_le_basic hd)

lemma CurveRules.banner (h : g.CurveRules s) (r) :
    g.Banner s ((g.cMarks r s o).approvals.approved (g.board r true _)) := by
  rintro _ ⟨c,rfl⟩ j
  obtain ⟨w, hw, u, hd, hu⟩ := yoke o hl j
  rw [← h.line_board r true] at hd
  refine ⟨u,(c.compatible _ j).trans ?_,0,hu⟩
  exact ((h.laws r true).unary.patch_anti (show w.foot ≤ _ from hw) _).trans
    ((h.laws r true).unary.patch_le_basic hd)

lemma CurveRules.banner_power [HaveComponent k] (h : g.CurveRules s) (r n) :
    g.Banner s ((g.powAp r s o n).approved (g.board r true _)) := by
  intro c hc0 j
  obtain ⟨i,hc⟩ := (mem_powAp r o _ _).mp hc0
  let a := (coord (free G.Z n) i).toOne
  let f := g.boardSub (res := r) (sep := true) (g.plan a)
  rw [← (g.cMarks r s o).approvals.image f] at hc
  obtain ⟨c,hc,rfl⟩ := hc
  obtain ⟨u,hu,_,U,δ,ho,hn,hδ,hd⟩ := h.banner o hl r c hc j
  refine ⟨coeff (baseMap f) u, ?_, i, U, δ, ho, hn, hδ, ?_⟩
  · rw [Component.locus_map, ← preimage_basicOpen]
    exact fun _ hp => hu hp
  · intro z hz p hp
    rw [g.coeff_boardSub, g.read_map]
    have he : a.act z = 1 := by funext j; simp [a,Subst.act,hz]
    rw [he,(s.pres_move _).depth _ (hl.rat _)]
    exact hd 1 rfl p hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

