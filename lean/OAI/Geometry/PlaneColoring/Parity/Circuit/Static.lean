module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.FanObservations

/-!
# Realization: static cases

First layer of the interpretation. Rules about the center (all cases), and
the static word tests (including the pattern crossing, Case X).
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Words Fan Fan.Schema

variable {H : Cover} {s : Stage}

/-! ### Center rules -/

section
variable (m : Model H s) (i : s.Slot)

lemma exactly_center {p : Mask} (h : H.M m.base = palette p) :
    Exactly p (m.view.M i rootV) := by
  simp only [Model.view,m.point_root,h]
  refine ⟨fun c hc => ((Mask.has_iff ..).mp hc).2,?_⟩
  rintro ⟨c,hc,hy⟩
  have := ((Mask.has_iff ..).mp hc).2
  rw [palette_not,Finset.mem_compl] at this
  exact this hy

lemma link_iff {a b : C} (ha : a < 6) (hb : b < 6) :
    m.view.G i rootV (pair a b) ↔ Link H m.base (color a) (color b) := by
  simp only [Model.view,m.point_root,palette_pair ha hb,Link]

lemma layout_iff {a b c d e : C} (hf : IsFive a b c d e) :
    Layout (fun u v => m.view.G i rootV (pair u v)) a b c d e ↔
      Shape H m.base (color a) (color b) (color c) (color d) (color e) := by
  obtain ⟨ha,hb,hc,hd,he,_⟩ := hf
  simp only [Layout,Shape,link_iff m i,ha,hb,hc,hd,he]

lemma IsFive.colors {a b c d e : C} (hf : IsFive a b c d e) :
    centerFive = {color a,color b,color c,color d,color e} := by
  obtain ⟨ha,hb,hc,hd,he,h⟩ := hf
  rw [← palette_thirtyOne,← h]
  simp only [palette_or,palette_single ha,palette_single hb,palette_single hc,
    palette_single hd,palette_single he,Finset.singleton_union,
    Finset.insert_union]

lemma path_rule {a b c d e : C} (hf : IsFive a b c d e) (bad : Five H m.base) :
    m.view.G i rootV (pair a b) → m.view.G i rootV (pair b c) →
    m.view.G i rootV (pair c d) → m.view.G i rootV (pair d e) →
    ¬ m.view.G i rootV (pair a e) ∧
      (Contains 31 (m.view.solid i rootV) → m.view.E i rootV (pair a e)) := by
  have hm := bad.center.trans hf.colors
  obtain ⟨ha,hb,hc,hd,he,_⟩ := hf
  simp only [link_iff m i,ha,hb,hc,hd,he]
  intro h₁ h₂ h₃ h₄
  obtain ⟨hn,h⟩ := bad.bad _ _ _ _ _ hm h₁ h₂ h₃ h₄
  refine ⟨hn,?_⟩
  simp only [Model.view,m.point_root]
  intro hs
  have hedge := h (by
    intro x hx
    rw [bad.center,← palette_thirtyOne] at hx
    simpa using hs.use hx)
  exact ⟨_,_,hedge.ne,palette_pair ha he,hedge⟩

end

/-! ### Pattern rules -/

lemma no_pattern {w : Word} (hu : Unparsed w) {k : J} (hk : k < 6) (rev) :
    ¬ Pattern (has w) k rev := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by revert k; decide
  intro h
  cases rev
  · apply hu.2.1 (hex k)
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h
  · apply hu.2.2 (hex k)
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h

lemma pattern_cluster {s : Set Word} (k : J) (rev : Bool)
    (h : ∀ w ∈ s, Pattern (has w) k rev) :
    Pattern (fun l c => ∀ w ∈ s, has w l c) k rev :=
  ⟨fun _ hw => (h _ hw).1,fun _ hw => (h _ hw).2.1,
    fun _ hw => (h _ hw).2.2.1,fun _ hw => (h _ hw).2.2.2⟩

/-! ### Interpreting the rules -/

variable [H.Good]

def static (m : Model H s) : Static s := ⟨m.sig⟩

lemma staticView (m : Model H s) : (static m).toView = m.view := rfl

lemma staticRules {m : Model H s} (sc : Scene m) : StaticRules (static m) := by
  constructor
  case prev => exact m.rules
  all_goals simp only [staticView,observeA,observeH,observeY,agree_iff,uniform_iff]

  case four_center =>
    intro hr i
    exact exactly_center m i ((sc.four hr).1.center.trans palette_fifteen.symm)
  case four_empty =>
    intro p hr hp i
    simp only [Model.view,m.point_root]
    exact fun h => (sc.four hr).1.empty _ (Model.blocker hp h)
  case four_flip =>
    intro hr i
    obtain ⟨c,h₁,h₂⟩ := (sc.four hr).2 i
    refine .intro c ?_
    simp only [has,color_codeC]
    exact ⟨h₁,h₂⟩

  case four_blocker =>
    intro v hr i h
    obtain ⟨p,hp⟩ := (sc.five hr).blockers _ h
    have hp' : H.Blocker (m.point i v) (palette (mask p)) := by simpa
    exact ⟨_,multi_blocker m hp',hp'.1⟩
  case five_center =>
    intro hr i
    exact exactly_center m i ((sc.five hr).center.trans palette_thirtyOne.symm)
  case five_path =>
    intro _ _ _ _ _ hr hf i
    exact path_rule m i hf (sc.five hr)

  case no_layout =>
    intro _ _ _ _ _ hr hf i
    have hw : s.In 1 8 := ⟨hr.1,Nat.le_trans hr.2 (by decide)⟩
    rw [layout_iff m i hf]
    exact sc.noShape hr _ _ _ _ _ ((sc.five hw).center.trans hf.colors)
  case laid_out =>
    intro hr i
    exact (layout_iff m i (by unfold IsFive; decide)).mpr (sc.shape hr)

  case no_uniform => exact fun b hr i => (sc.unparsed hr i).1 b
  case no_pattern => exact fun _ rev hr hk i => no_pattern (sc.unparsed hr i) hk rev

  case cross_first =>
    intro hr i
    have c := sc.crossing hr i
    exact ⟨pattern_cluster _ _ c.first,c.miss_first⟩
  case cross_last =>
    intro hr i
    have c := sc.crossing hr i
    exact ⟨pattern_cluster _ _ c.last,c.miss_last⟩
  case cross_rotate => exact fun hr i => (sc.crossing hr i).normalized
  case cross_middle =>
    simp only [has]
    intro hr i he
    obtain ⟨hall,hne⟩ := sc.triple hr i he
    refine ⟨?_,hne⟩
    intro c _
    constructor
    · intro hc w hw
      exact (hall w hw) ▸ hc
    · rintro hn ⟨w,hw,hc⟩
      exact hn ((hall w hw) ▸ hc)

end OAI.Geometry.PlaneColoring.Parity.Circuit
