module

public import OAI.Geometry.PlaneColoring.Fan.OppositeTests
public import OAI.Geometry.PlaneColoring.Fan.ArcLaw

/-! # Realizing the test rules -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

open FiniteModel Schema

lemma Schema.Within.holds {p : Mask} {P : Color → Prop}
    (h : Within p (fun a => P (color a))) :
    ∀ a, P a → a ∈ palette p :=
  fun _ ha => h.mem (by simpa)

lemma Schema.Exactly.iff_mem {p : Mask} {P : Color → Prop}
    (h : Exactly p (fun a => P (color a))) :
    ∀ a, P a ↔ a ∈ palette p :=
  fun _ => ⟨h.2.holds _,fun ha => by simpa using h.1.use ha⟩

namespace Model

variable {H : Cover} {s : Stage} (m : Model H s) {v : V} {d : D}

def tests : Test s where
  toCell := m.cell
  U i v d t a := (m.frame i).Union (m.point i v) d t (color a)
  residual i v d t a := (m.frame i).Resid (m.point i v) d t (color a)
  free i v d t u a := Free H (m.point i v) ((m.frame i).angle d) t u (color a)
  four i v d t := Four H (m.point i v) ((m.frame i).angle d) t

lemma arrives (i) (hs : Step s.lot v d) (t) :
    Arrives (m.point i v) ((m.frame i).angle d) t
      (m.point i (v.step d)) ((m.frame i).angle (back d t)) := by
  rw [m.step i hs]
  refine ⟨rfl,?_⟩
  rw [Cut.center,(m.frame i).ray_back hs.2]
  split <;> abel

lemma tests_rules [H.Good] : TestRules m.tests := by
  constructor
  case prev => exact m.cell_rules
  all_goals
    dsimp only [tests,Stage.All,Stage.Rigid]
    try rw [patchY_eq]
    try rw [patchH_eq]
    try dsimp only [cell,neighbor,vertex,view,rail]

  case rigid_residual =>
    rintro v d t a ⟨hv,hd⟩ i j
    have ho : d.opp.fixed s.lot := ⟨hd.1.opp,by rw [D.j_opp]; exact hd.2⟩
    rw [Frame.Resid,Frame.Resid,m.sample_fixed i j hv hd,m.sample_fixed i j hv ho,
      m.point_fixed i j hv]
  case rigid_free =>
    rintro v d t u a ⟨hv,hd⟩ i j
    rw [m.point_fixed i j hv, m.angle_fixed i j hd]
  case rigid_four =>
    rintro v d t ⟨hv,hd⟩ i j
    rw [m.point_fixed i j hv, m.angle_fixed i j hd]

  case test_transferY | test_transferH =>
    intro v d t k h a g i
    rw [Frame.part_test]
    exact fun hz => Frequently.filter_mono hz ((m.frame i).trial_transfer g.1 g.2 _)
  case test_transferE =>
    intro v d t k h p g i
    rw [Frame.patch_test]
    exact fun hz => Frequently.filter_mono hz ((m.frame i).trial_transfer g.1 g.2 _)
  case test_no_O =>
    intro v d t p hd i
    rw [Frame.patch_test]
    exact (m.frame i).trial_no_O
  case test_tame =>
    intro v d t a hd i
    rw [Frame.part_test,Frame.part_test]
    exact (m.frame i).trial_not_tame hd

  case U_def =>
    intro v d t a hd i
    rw [Frame.Union,Frame.part_test,Frame.part_test]
  case residual_def =>
    intro v d t a hd i
    simp only [Frame.Resid,not_and_or,not_not]
  case U_residual => exact fun _ _ _ _ hd i => (m.frame i).residual hd
  case U_multi =>
    intro v d t a g i hx
    obtain ⟨b,ne,h⟩ := (m.frame i).union_multi g.1 hx t (color a)
    exact .intro b ne (by simpa)
  case residual_multi =>
    intro v d t a g i hx
    obtain ⟨b,ne,h⟩ := (m.frame i).union_multi g.1 hx t (color a)
    exact .intro b ne (by simpa using (m.frame i).residual g.1 h)
  case U_exact =>
    exact fun _ _ _ _ g i h =>
      (m.frame i).union_exact g.1 (palette_two.mpr g.2) h.iff_mem
  case residual_pair =>
    exact fun _ _ _ _ g i hx h =>
      (m.frame i).resid_pair g.1 hx (palette_two.mpr g.2) h.holds

  case free_obstruction =>
    exact fun _ _ _ _ _ hd i => (m.frame i).free_obstruction hd
  case free_bank =>
    intro v d t u h a g i hf
    have ar := m.arrives i g.1 t
    rcases g.2 with rfl | ⟨rfl,rfl⟩
    · rw [Frame.part_half]
      exact Frequently.filter_mono hf (bank_le_half ar u)
    · rw [Frame.part_thin]
      exact Frequently.filter_mono hf (bank_le_thin ar)
  case free_coverage =>
    exact fun _ _ _ _ _ _ => Rail.Y.free
  case free_hits =>
    intro v d t u p hd i hp
    obtain ⟨a,ha,hf⟩ := hp.hit u
    exact .intro a ha (by simpa)
  case free_again =>
    intro v d t u p a g i hp h
    obtain ⟨b,hb,ne,hf⟩ := (m.frame i).free_again g.1 hp h
    refine .intro b ?_ (by simpa)
    rw [palette_and,palette_not,palette_single g.2]
    simp [hb,ne]

  case four_of =>
    intro v d t p g i h hy
    rw [m.step i g.1] at h
    refine or_iff_not_imp_left.mpr fun hn =>
      four_of (fun _ h d => hn ⟨_,h,d⟩) (palette_two.mpr g.2) h (fun a ha => ?_)
    have := hy.use ha
    rw [color_codeC] at this
    exact this
  case bank_union =>
    rintro v d t h p ⟨hs,tag,c⟩ i hf hp
    have lt : (palette p).card < 4 := by rw [palette_card,c]; decide
    apply lt.not_ge
    refine hf.bound ?_ hp.holds
    rcases tag with rfl|rfl
    · rw [Frame.patch_even]
      exact (m.arrives i hs t).tends
    · rw [Frame.patch_half]
      exact (m.arrives i hs t).tends_resplit
  case rail_at_end =>
    intro v d t a hs i
    rw [m.step i hs]
    exact Rail.Y.end_mem
  case rail_thru =>
    intro v d t a hs i
    rw [m.step i hs]
    exact Rail.Core.through
  case rail_edge =>
    intro v d t p hs i
    rw [m.step i hs]
    exact Rail.E.end_edge

end Model
end OAI.Geometry.PlaneColoring.Fan
