module

public import OAI.Geometry.PlaneColoring.Fan.TestRealization
public import OAI.Geometry.PlaneColoring.Fan.Frame.ProofWing

/-! # Completing the Fan rules -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

namespace Model
open FiniteModel Schema

variable {H : Cover} {s : Stage} (m : Model H s)
variable {v : V} {d e f : D} {t u : Bool}

private lemma back_step (i) (hs : Step s.lot v d) :
    m.point i (v.step d) + ray ((m.frame i).angle d.opp) = m.point i v := by
  rw [m.step i hs,(m.frame i).ray_angle_opp hs.2]; abel

private lemma wing (i) (hs : Step s.lot v d) (u) :
    (m.frame i).wing (m.point i v) d u = side (m.point i v) (m.point i (v.step d)) u := by
  rw [m.step i hs]; rfl

private lemma back_wing (i) (hs : Step s.lot v d) (u) :
    (m.frame i).wing (m.point i (v.step d)) d.opp u =
      side (m.point i (v.step d)) (m.point i v) u := by
  rw [Frame.wing,m.back_step i hs]

private lemma approach_wing (i) (hs : Step s.lot v e) (hd : d.ok s.lot) (ne : e ≠ d) (t) :
    approach (m.point i (v.step e)) ((m.frame i).angle e.opp) t ≤
      (m.frame i).wing (m.point i v) d (outer d e t) := by
  rw [m.step i hs]
  exact (m.frame i).approach_wing hd hs.2 ne _ _

private lemma bond (i) (h : bondGuard s.lot v d e t f u) :
    Bond (m.point i (v.step e)) ((m.frame i).angle e.opp) t
      (m.point i ((v.step d).step f)) ((m.frame i).angle f.opp) u := by
  obtain ⟨hd,he,hf,tw⟩ := h

  have hs : Step s.lot v e := ⟨hd.1,he⟩
  rcases tw with ⟨ne,nf,dif⟩ | ⟨rfl,rfl,-⟩
  · have eq : outer d.opp f u = !(outer d e t) :=
      (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ dif
    have left := m.approach_wing i hs hd.2 ne t
    have right := m.approach_wing i hf hd.2.opp nf u
    rw [m.wing i hd] at left
    rw [eq,m.back_wing i hd] at right
    exact (Twist.of_side left right).bond
  · apply Bond.direct
    rw [m.step i hs,m.step i hf,dist_add_right]
    exact m.step_dist i hd

private lemma exclude (i) (hs : Step s.lot v d)
    {l} (hp : Patch (m.point i v) l)
    (le : l ≤ (m.frame i).wing (m.point i v) d u)
    {p : Mask}
    (hm : Meets H ((m.frame i).wing (m.point i (v.step d)) d.opp (!u)) (palette p)) :
    ¬ Within p (fun a => Seen H l (color a)) := by
  rw [m.wing i hs] at le
  rw [m.back_wing i hs] at hm
  exact fun h => hp.no_meets le h.holds hm

private def full : Sig s where
  toTest := m.tests
  sideY i v d u a := Seen H ((m.frame i).wing (m.point i v) d u) (color a)
  sideH i v d u a := Runs H (m.point i v) ((m.frame i).wing (m.point i v) d u) (color a)
  sideE i v d u p := Meets H ((m.frame i).wing (m.point i v) d u) (palette p)

private lemma full_rules [H.Good] : Rules m.full := by
  constructor
  case prev => exact m.tests_rules
  all_goals dsimp only [Stage.Rigid,Stage.All,full,tests,cell,neighbor,vertex,view,rail]

  case rigid_sideY | rigid_sideH | rigid_sideE =>
    rintro v d u a ⟨hv,hd⟩ i j
    rw [Frame.wing,Frame.wing,m.point_fixed i j hv,m.angle_fixed i j hd]
  case sideY_def =>
    intro v d u a hd i
    rw [Frame.part_half,Frame.part_half]
    exact (m.frame i).freq_wing hd _ _ (fun z => z ∈ H (color a))
  case sideH_def =>
    intro v d u a hd i
    rw [Frame.part_half,Frame.part_half]
    exact (m.frame i).freq_wing hd _ _
      (fun z => z ∈ connectedComponentIn (H (color a)) (m.point i v))
  case sideY_rail =>
    rintro v d e t a ⟨hs,hd,ne⟩ i h
    exact Frequently.filter_mono (Rail.Y.seen h) (m.approach_wing i hs hd ne t)
  case sideH_rail =>
    rintro v d e t a ⟨hs,hd,ne⟩ i h
    have r := Rail.Core.runs h
    rw [m.back_step i hs] at r
    exact Frequently.filter_mono r (m.approach_wing i hs hd ne t)
  case sideY_cover => exact fun _ _ _ _ i => (m.frame i).wing_seen _
  case sideH_cover => exact fun _ _ _ hd i => (m.frame i).solid_runs hd
  case side_sub => exact fun _ _ _ _ _ _ => Runs.seen
  case side_thru => exact fun _ _ _ _ _ i h => h.through ((m.frame i).wing_le ..)
  case side_twist =>
    intro v d u a hs i
    rw [m.wing i hs,m.back_wing i hs]
    exact (Twist.of_side le_rfl le_rfl).excludes

  case axial_Y =>
    intro v d t u a hd i
    rw [Frame.part_half]
    exact fun s h => ((m.frame i).axial hd ..).symm.excludes (Rail.Core.runs h) s
  case axial_H =>
    intro v d t u a hd i
    rw [Frame.part_half]
    exact fun h s => ((m.frame i).axial hd ..).excludes h (Rail.Y.seen s)

  case sideE_inner =>
    rintro v d u k p ⟨hd,hk,hin⟩ i
    rw [Frame.patch_whole]
    exact fun h => Frequently.filter_mono h ((m.frame i).wedge_wing hd hk hin _)
  case sideE_half =>
    intro v d u t p hd i
    rw [Frame.patch_half]
    exact fun h => Frequently.filter_mono h ((m.frame i).half_wing hd _ _ _)
  case side_probe =>
    intro v d u p hs i
    rw [m.wing i hs]
    intro h
    apply h.no_R (m.step_dist i hs) nhdsWithin_le_nhds
    apply (sign_side ..).mono
    intro z hz
    cases u
    · exact ne_of_lt hz
    · exact ne_of_gt hz
  case side_thin =>
    rintro v d u e p ⟨hs,he⟩ g i
    rw [Frame.part_thin]
    exact m.exclude i hs (.thin ..) ((m.frame i).thin_wing hs.2 he g _)
  case side_test =>
    rintro v d u e t p ⟨hs,he⟩ hin i
    rw [Frame.part_test]
    exact m.exclude i hs (scan_patch ..) (((m.frame i).trial_gap he _ _).trans
      ((m.frame i).wedge_wing hs.2 (he.shiftedGap t) hin _))

  case bond_multi =>
    intro v d e t f u p g i
    split
    · rintro ⟨-,q,hq,sub⟩
      obtain ⟨r,hr,dis⟩ := (m.bond i g).miss hq
      exact ⟨r,hr,dis.mono_left sub⟩
    · exact (m.bond i g).miss
  case bond_color =>
    exact fun _ _ _ _ _ _ _ g i => (m.bond i g).excludes

lemma extensionCore [H.Good] : ∃ x : Sig s, x.toView = m.view ∧ Rules x :=
  ⟨_,rfl,m.full_rules⟩

end Model
end OAI.Geometry.PlaneColoring.Fan
