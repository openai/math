module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Panorama
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Sound

/-!
# Proof of panorama provision

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open ArithmeticGeometry.Langlands

open Arith Mixed Reel
set_option autoImplicit false

namespace Raw

variable [Avg.HubAPI] [Flow.ZoomAPI] [Marking.HullAPI]
variable [HaveSun] {B : Base} [Full B.R] [B.Regular] {T : PlaceTower} {x y : Raw B T}

private theorem all_zoom (hx : x.Valid) (h : x.View y) :
    y.Valid ∧ y.marking ≤ x.marking.hull := by
  induction h with
  | here => exact ⟨hx,x.marking.le_hull⟩
  | @zoom y _ c Z hn hr ih =>
    obtain ⟨hv,le⟩ := ih
    obtain ⟨hd,k⟩ := Flow.ZoomAPI.good c hv.spindle hv.flow hn hr
    have hm : (y.zoom c Z).marking ≤ x.marking.hull :=
      sup_le (y.archive_le.trans le) (sup_le
        (k.trans ((Marking.hull_mono (y.flow_le.trans le)).trans (Marking.hull_hull _).le))
        (y.physical_le.trans le))
    exact ⟨⟨hv.spindle.zoom (Palettes.ready B) hn hr, hd, hv.physical, hv.archive,
      hx.joint.hull.mono hm⟩,hm⟩

end Raw

lemma panorama_proof [Avg.HubAPI] [Flow.ZoomAPI] [Marking.HullAPI] [Flow.QuotientsAPI]
    [PaintAPI] [BoxBranchAPI] [Digit.ShellAPI] : PanoramaAPI where
  get := by
    intro _ B _ _ T x hx
    have v {y} (h : x.View y) := (Raw.all_zoom hx h).1
    have q {y} (h : x.View y) p :=
      Flow.quotLaw (v h).spindle (v h).flow ((v h).joint.mono y.flow_le p)
    refine ⟨v,q,?_,?_⟩
    · refine Marking.sound_join_family fun y => Marking.sound_join_family fun h =>
        ((v h).archive.sound.sup ((v h).flow.sound.sup
          (Persistence.Portable.sound (v h).physical))).sup ?_
      exact fun p => (q h p).sound
    · intro m jm
      obtain ⟨n,le,top⟩ := jm.hull.exists_canopy
      have lm : m ≤ n := le_sup_right.trans ((Marking.le_hull _).trans le)
      intro p
      refine (top.joint p).mono' ?_
      intro e S U dom
      refine sup_le ?_ (lm p e S U)
      simp only [Raw.wide, iSup_apply]
      refine iSup_le fun y => iSup_le fun h => ?_
      have ly : y.marking ≤ n :=
        (Raw.all_zoom hx h).2.trans ((Marking.hull_mono le_sup_left).trans le)
      refine sup_le (ly p e S U) ?_
      have jq := (q h p).add n ((sup_eq_right.mpr (y.flow_le.trans ly)).symm ▸ top.joint p)
      exact le_sup_left.trans ((top p e dom).2 (jq e dom) le_sup_right)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
