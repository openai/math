module
import OAI.Geometry.PlaneColoring.Cover.FourfoldDust

public import OAI.Geometry.PlaneColoring.Pipes.Score.RegalProofOrder
public import OAI.Geometry.PlaneColoring.Regal.MeshFacts
public import OAI.Geometry.PlaneColoring.Regal.Semantics
public import OAI.Geometry.PlaneColoring.Cover.PipesDiagonals

/-!
# Nodes rules
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover} {x : ℂ} {r q : Palette}

lemma asBlocker {p : Mask} (hc : p.card = 2) (h : H.Letter x (palette p)) :
    H.Blocker x (palette p) :=
  ⟨h,(palette_two.mpr hc).ge⟩

lemma contains_mem {p : Mask} :
    Contains p (fun a => color a ∈ q) ↔ palette p ⊆ q :=
  ⟨Contains.sub,fun h _ ha => h ((p.has_iff _).mp ha).2⟩

private lemma missing_def {p : Mask} (hc : p.card = 2) :
    ¬ Missing H x (palette p) ↔
      ¬ H.Crown x ∨ ¬ Contains p (fun a => color a ∈ H.M x) ∨
        PairHas (palette p) (H.Edge x) ∨ H.Letter x (palette p) := by
  rw [Missing,and_iff_right (palette_two.mpr hc),contains_mem]
  simp only [not_and_or,not_not]

private lemma Missing.pair (h : Missing H x q) :
    ∃ a b, q = {a,b} ∧ a ∈ H.M x ∧ b ∈ H.M x ∧ a ≠ b ∧
      ¬ H.Edge x a b ∧ ¬ H.Blocker x {a,b} := by
  obtain ⟨-,card,sub,he,hb⟩ := h
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  exact ⟨a,b,rfl,sub (by simp),sub (by simp),ab,fun e => he ⟨_,_,ab,rfl,e⟩,fun h => hb h.1⟩

variable [H.Good] [H.HasParity]

lemma Missing.five (h : Missing H x q) : (H.M x).card = 5 := by
  refine h.1.resolve_left fun d => ?_
  obtain ⟨a,b,-,ha,hb,ne,e,no⟩ := h.pair
  exact no (d.of_nonedge ha hb ne e)

lemma Missing.unique (h : Missing H x q) (h' : Missing H x r) : q = r := by
  obtain ⟨a,b,rfl,ha,hb,ne,e,no⟩ := h.pair
  obtain ⟨c,d,rfl,hc,hd,ne',e',no'⟩ := h'.pair
  exact h.1.missing_unique ha hb ne e no hc hd ne' e' no'

private lemma two_crown (hq : H.Blocker x q) (hr : H.Blocker x r) (ne : q ≠ r) :
    H.Crown x := by
  have := hq.card_ge
  have := hq.two_more
  have := Cover.HasParity.card_le H x
  by_cases h : (H.M x).card = 5
  · exact .inr h
  exact .inl ⟨by omega,_,_,ne,hq,hr⟩

private lemma four_blocker (hc : 4 ≤ (H.M x).card) :
    ∃ p : Mask, p.card = 2 ∧ H.Letter x (palette p) := by
  obtain ⟨q,hq⟩ : ∃ q, H.Blocker x q := by
    rcases hc.eq_or_lt with e|gt
    · exact Cover.HasParity.four_exists H x e.symm
    exact Cover.exists_blocker H gt
  refine ⟨mask q,palette_two.mp ?_,?_⟩
  · simpa using hq.card
  · simpa using hq.1

namespace Plan
open MeshFacts
variable (p : Plan) (s : Pipes.Score H)

lemma obs_rules : ObsRules (p.obs s) := by
  constructor
  case fan => exact (p.fan s).rules
  all_goals dsimp only [Stage.Rigid,obs]; intros
  case rigid_crown | rigid_next => rename_i hv i j; rw [point_eq i j hv]
  all_goals rename_i hv hd i j; rw [point_eq i j hv,angle_eq i j hd]

lemma nodes_rules : NodesRules (p.nodes s) := by
  constructor
  case prev => exact p.obs_rules s
  all_goals
    dsimp only [Stage.Rigid,Stage.All,nodes,obs,Model.sig,Model.view,fan_point]
  case rigid_seat | rigid_missing => intro v _ hv i j; rw [point_eq i j hv]
  case four_blocker => exact fun _ _ => four_blocker
  case five_crown =>
    intro v i h
    exact .inr ((Cover.HasParity.card_le H _).antisymm h)
  case crown_four =>
    intro v i hc
    change 4 ≤ (H.M (p.point i v)).card
    rcases hc.card with h|h <;> rw [h]; decide
  case two_blockers =>
    rintro v r q ⟨rc,qc,ne⟩ i hr hq
    exact two_crown (asBlocker rc hr) (asBlocker qc hq) (fun e => ne (palette_injective e))
  case four_cross =>
    rintro v r a b ⟨rc,ra,b6,rb⟩ i hr hb h4
    obtain ⟨a6,ha⟩ := (r.has_iff a).mp ra
    have e := (asBlocker rc hr).four_cross (Nat.le_of_not_gt h4) ha hb
      (fun h => rb ((r.has_iff b).mpr ⟨b6,h⟩))
    exact ⟨_,_,e.ne,palette_pair a6 b6,e⟩
  case seat_def => exact fun _ _ _ => not_and_or
  case seat_solid => exact fun _ _ _ h => h.1.solid h.2
  case seat_tame => exact fun _ _ _ h => (h.1.pointed h.2).tame
  case seat_blocker =>
    rintro v a a6 i ⟨hc,ha⟩
    obtain ⟨b,hb⟩ := hc.blocker_at ha
    refine .intro b hb.pair_ne.symm ?_
    rw [palette_pair a6 (codeC_lt _),color_codeC]
    exact hb.1
  case next_crown => exact fun _ _ _ _ h => h.crown
  case next_self => exact fun _ _ _ h => h.edge.ne rfl
  case next_edge => exact fun _ _ _ pair _ h => ⟨_,_,h.edge.ne,pair.pair_eq,h.edge⟩
  case next_anti => exact fun _ _ _ _ h => h.anti
  case next_orient => exact fun _ _ _ pair _ hc e => s.orient hc (e.getEdge pair.pair_eq)
  case next_succ =>
    rintro v a - i ⟨hc,ha⟩
    obtain ⟨b,hb⟩ := s.exists_next hc ha
    exact .intro b hb.edge.ne.symm (by simpa)
  case next_pred =>
    rintro v a - i ⟨hc,ha⟩
    obtain ⟨b,hb⟩ := s.exists_prev hc ha
    exact .intro b hb.edge.ne (by simpa)
  case next_unique_succ => exact fun _ _ _ _ pair _ h k => pair.ne (h.unique k)
  case next_unique_pred => exact fun _ _ _ _ pair _ h k => pair.ne (h.unique_pred k)
  case missing_def => exact fun _ _ hc _ => missing_def hc
  case missing_five => exact fun _ _ _ h => h.five.ge
  case missing_unique => exact fun _ _ _ ne _ h k => ne (palette_injective (h.unique k))

end Plan
end OAI.Geometry.PlaneColoring.Regal
