module

public import OAI.Geometry.PlaneColoring.Fan.Position
public import OAI.Geometry.PlaneColoring.Fan.Fuzzy
public import OAI.Geometry.PlaneColoring.Cover.BeamIncidence

/-! # View rules: rigidity -/

open OAI.Tactic

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan.Model

open FiniteModel

variable {H : Cover} {s : Stage} (m : Model H s)
variable (i i' : s.Slot) {v : V} {d : D}

lemma phase_fixed (hd : d.fixed s.lot) :
    (m.frame i).phase d.j = (m.frame i').phase d.j :=
  m.agree i i' _ hd.1.2 hd.2

lemma angle_fixed (hd : d.fixed s.lot) :
    (m.frame i).angle d = (m.frame i').angle d := by
  rw [Frame.angle, Frame.angle, m.phase_fixed i i' hd]

lemma rail_fixed (hv : v.fixed s.lot) (hd : d.fixed s.lot) :
    m.rail i v d = m.rail i' v d := by
  funext t
  rw [rail, rail, m.point_fixed i i' hv, m.angle_fixed i i' hd]

lemma sample_fixed (hv : v.fixed s.lot) (hd : d.fixed s.lot) :
    (m.frame i).sample (m.point i v) d = (m.frame i').sample (m.point i' v) d := by
  funext t
  rw [Frame.sample,Frame.sample,m.point_fixed i i' hv,m.phase_fixed i i' hd]

theorem view_rules : ViewRules m.view := by
  constructor <;> dsimp only [view, Stage.Rigid]
  case rigid_A =>
    intro v d t c hv hd i j
    rw [m.sample_fixed i j hv hd]
  case rigid_B | rigid_railY | rigid_railH | rigid_railE =>
    intro v d t c hv hd i j
    rw [m.rail_fixed i j hv hd]
  case rigid_Y | rigid_H =>
    rintro v k c ⟨hv,hg,hd⟩ i j
    rw [Bin.of_not_gap hg, Frame.inBin_even, Frame.inBin_even,
      m.point_fixed i j hv, m.angle_fixed i j hd]
  case rigid_innerY | rigid_innerH =>
    rintro v k c ⟨hv,hg,hd⟩ i j
    rw [Bin.of_not_gap hg, Frame.inInner_iff _ hd.1, Frame.inInner_iff _ hd.1,
      m.point_fixed i j hv, m.angle_fixed i j hd]
    all_goals exact fun _ _ e h => h.congr e
  case rigid_fuzzyY | rigid_fuzzyH =>
    rintro v d t c ⟨hv,hd⟩ i j
    rw [Frame.inFuzzy_iff _ hd.1, Frame.inFuzzy_iff _ hd.1,
      m.point_fixed i j hv, m.angle_fixed i j hd]
    all_goals exact fun _ _ e h => h.congr e
  -- Remaining fields depend only on position.
  all_goals
    intros
    rename_i hv i j
    rw [m.point_fixed i j hv]

end OAI.Geometry.PlaneColoring.Fan.Model
