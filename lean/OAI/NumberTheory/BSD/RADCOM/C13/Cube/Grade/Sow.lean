module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Seeds
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Over
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Base
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-!
# Calibrated seeds on the marker-only system
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

variable [EvalTheory]

open Calibration.Dawn Cones

namespace Scene

variable (s : Scene)

private abbrev sow (f : Profile s.G) := s.s.preKer (zs s.p) s.B s.B.mass f

private theorem seed [VMark.JointTheory] [PhaseV.ProfileTheory]
    {f} (t : s.Test f) : s.Seed f (s.sow f) := by
  have law := PhaseV.ProfileTheory.law (fun _ => s.axis.good) s.axis.finalStage.toValid
    s.axis.finalStage.toMasks
  have room := room s.p
  have pre := law.prefixes room s.B s.B.mass t.le
  constructor
  · apply pre.flat.over
    have slot := (s.axis.finalStage.toActions.jointLaw room.disjoint).slot_pd s.B s.B.mass
    change _ ⊆ (s.s.slot (zs s.p) s.B s.B.mass).dom
    rw [slot.dom]
    rw [show Y s.d ∪ zs s.p = s.m.markers from (marks_markers s.p).symm]
    exact tail_subset _ s.ta_pos.le s.tw_pos.le
  · intro a w ha hw
    unfold zObj
    rw [s.M.obj_marker s.z_valid rfl]
    exact pre.dp (yWidth_dp (fun i => s.ta_pos.trans (ha i)))
      (zWidth_dp s.ok.spread (fun i => s.tw_pos.trans (hw i)))

variable {ε} (u : Tiling s ε) (k : ℕ) {e L} (safe : Safe s.B s.ta s.tw e L)

private abbrev bank (safe : Safe s.B s.ta s.tw e L) : Bank where
  T := s.T
  W := s.D
  Ps := s.Ps
  G := s.G
  y := Y s.d
  K := s.K
  v := s.s
  Y := s.Q'
  good _ := s.axis.good
  valid := s.axis.finalStage.toValid
  masks := s.axis.finalStage.toMasks
  tests := s.axis.goodQ'
  cal := s.axis.finalStage.toCalibration

  B := s.B
  w := s.B.mass
  f := u.f k
  g := u.f (k+1)
  le := u.mono k.le_succ
  le_top := (u.test _).le
  e := e
  L := L
  nonneg := safe.pos.le
  slope := safe.slope

variable (τ : ℕ → s.T.E.dyadic)

private abbrev tgt : Target (s.bank u k safe) where
  z := zs s.p
  p := offset s.p τ
  room := room s.p
  valid := offset_valid s.ok.spread _
  signed _ _ := SignedTag.plus _


include safe in
private theorem qualified [Pen.Laws] [DawnTheory] :
    Calibration.Calibrated s.P s.Q'.g s.m s.ta s.tw
      (s.cut τ e L) (s.sow (u.f k)) (s.sow (u.f (k+1))) ε (quat (u.q k)) := by
  let x := s.tgt u k safe τ
  let D := tail s.p s.ta s.tw
  have law := DawnTheory.law x
  have hd : D ⊆ x.F.dom := law.dom.symm ▸ safe.event_tail s.ok.spread τ
  refine ⟨law.pixel.over hd, ?_⟩
  intro a w ha hw i
  let b := s.m.diag a w
  have spot : x.Spot b := by
    refine ⟨?_, safe.legal s.ok.spread τ (fun j => (ha j).le) (fun j => (hw j).le)⟩
    rw [show x.axes = s.m.markers from (marks_markers s.p).symm]
    exact diag_dp s.ok.spread (fun j => s.ta_pos.trans (ha j))
      (fun j => s.tw_pos.trans (hw j))
  have pair : x.Pair (s.m.Y i) (s.m.Z i) := ⟨y_mem i, mate_y s.p i⟩
  have fine : (x.F.over D).Fine :=
    ⟨s.relay.source_mixed.ex, s.relay.source_mixed.linear, mixedDom.nonempty ..⟩
  have y : (s.bank u k safe).Y.g.Valid := s.axis.goodQ'.good_g.toValid

  change CellCal _ _ _ _ _ _ (x.rank b)
    (Calibration.gram (x.F.over D) (s.bank u k safe).Y.g x.X x.l x.r b)
    (Calibration.layer (x.F.over D) (s.bank u k safe).Y.g x.l x.r b)
  rw [Calibration.gram_over hd law.fine fine y law.pixel,
    Calibration.layer_over hd law.fine fine y law.pixel.left law.pixel.right]
  constructor
  · rw [← s.marks.diagonal_diag_Y (w := w) a i, ← s.marks.diagonal_diag_Z (a := a) w i]
    exact law.homogeneous pair spot
  · have hm : s.m.Z i % 8 = 0 := by
      change (8 * _) % 8 = 0
      simp
    exact law.bound pair spot hm ⟨_, fun _ => rfl⟩ (u.close k).2

end Scene

public theorem seedTheory [VMark.JointTheory] [PhaseV.ProfileTheory]
    [Pen.Laws] [DawnTheory] : SeedTheory where
  sow s _ u := ⟨fun k => s.sow (u.f k), fun k => s.seed (u.test k),
    fun safe τ k => s.qualified u k safe τ⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
