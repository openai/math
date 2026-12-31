module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter

/-!
# Activation of cutting slots

The G transactions must be available in the right apertures (F.D10).
Here we extract the coverage that will be used in the burner. We
need width in **window** coordinates, stability of shine tests under
such moves, and activation on every hard patch at the cut stage.
A positive cutting schedule is not an eligibility promise for the
hard patch itself; it must instead get us the minimum (soft)
coverage on the window. The transaction that needs hard coverage
will be launched only on the proper patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc G G.Head Place Aurora E.Band G.Band Band.Pre

variable [Request] [Design] [Forecast] [Zoom]
variable [Flute] [Geo.Camera] [G.Calendar]

variable {i : Issue}

theorem wings (h : i.Credible) (m : Hue i.menu) :
    (i.roll.chart m).Legal ∧ ∃ r, (i.roll.wing m).Aperture r := by
  obtain ⟨a, f⟩ := Calendar.launch i.y i.concert h.ready rfl
  have e : i.roll.wing m = ((a m.band).coil m.seat).wing :=
    congrArg (·.wing) (f.stage.spindle m)
  have tune := (f.valid m.band).tuned m.seat
  change (i.roll.wing m).chart.Legal ∧ _
  rw [e]
  exact ⟨tune.chart_legal, _, (tune.legal ((f.valid m.band).fits m.seat)
    (fun _ _ => rfl)).aperture⟩

/-- At any attached witness the chart sees full light. -/
theorem light (h : i.Credible) {m : Hue i.menu} {a : DSL.Coord K}
    (ha : Lyre.Attached (i.roll.wing m) a) : (i.roll.chart m).light a = 1 := by
  obtain ⟨_, _, ap⟩ := wings h m
  have := ha.2 0.8 (by norm_num)
  rw [real_scientific] at this
  exact ap.light (lt_of_lt_of_le (by norm_num) this)

variable [Size] [G.Shell]

private def point : EChi := ⟨0, ∅, 0, ∅⟩
private def yard (i : Issue) (s : Stage) : Yard i.menu Unit :=
  ⟨i.alter point, ∅, 0, 0, 0, gleam s, none⟩

open Elastic Elastic.Symbol
variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot]

variable {z : Slip} {r : Oracle} {j : Jar (program i)}
variable (h : Guide i z r j)
include h

/- The private lemmas share hypotheses. -/

set_option linter.unusedSectionVars false

private theorem dye (X) (m) :
    j.soft X m ↔
      X ∈ i.area ∧ Fuzzy (1e-20 * (program i).dial.Ldiam) ((program i).ann.level X) ∧
        X ∈ (i.alter point).footprint m := by
  rw [h.soft X m point, h.credible.suite.fuzzy, and_assoc]
  rfl

private theorem patch (s : Stage) (m) (X) :
    X ∈ (yard i s).patch m ↔ j.soft X m := by
  rw [h.soft X m point]
  exact and_iff_right (.inl rfl)

private theorem shiny (s : Stage) (m) (X) :
    (yard i s).Shiny m X ↔ j.hard s X m := by
  rw [h.hard s X m]
  exact forall_congr' (fun _ => and_imp)

private theorem shed : Band.Shelter j.a := by
  obtain ⟨_, _, req⟩ := h.sprite
  exact ⟨req.toFieldOK, h.ready.width, h.ready.regular⟩

private theorem at_floor {p} (hp : (program i).Shutter p) :
    Fuzzy (1e-20 * (program i).dial.Ldiam)
      ((program i).ann.level ((program i).ann.pocketChart p)) := by
  rw [(shed h).shutter_level hp]
  exact (shutter_iff.mp hp).1

/-- Any staying-in-shutter window move may be shared. -/
private theorem bridge (s : Stage) {p q} (hp : (program i).Shutter p)
    (hq : (program i).Shutter q)
    (pr : Price (program i).d (q 3-p 3)) (m : Hue i.menu) :
    let X := (program i).ann.pocketChart p
    let Y := (program i).ann.pocketChart q
    (j.soft X m ↔ j.soft Y m) ∧
      (j.soft X m → (j.hard s X m ↔ j.hard s Y m)) := by
  obtain ⟨a, f⟩ := Calendar.launch i.y i.concert h.credible.ready rfl
  have pband := (shed h).shutter_pocket hp
  have qband := (shed h).shutter_pocket hq
  have dp := hq.depth.sub hp.depth
  have sh : (program i).ann.pocketChart p ∈ (i.alter point).shutter ↔
      (program i).ann.pocketChart q ∈ (i.alter point).shutter := by
    rw [h.credible.suite.fuzzy, h.credible.suite.fuzzy]
    erw [and_iff_left (at_floor h hp), and_iff_left (at_floor h hq)]
    exact f.stage.hall_box _ pband _ qband dp pr
  have xy := f.stage.box (j := yard i s) (h.credible.suite.shelter (some point))
    _ pband _ qband dp pr (.inr sh) m
  dsimp only
  rw [←patch h s m, ←patch h s m, ←shiny h s m, ←shiny h s m]
  exact xy

/-- A bright point in the shutter, actually receiving Sprite pad ≥3/4,
has attachment. -/
private theorem from_pad {m p a}
    (hp : (program i).Shutter p) (e : (i.roll.chart m).pos a = (program i).ann.pocketChart p)
    (l : 0 < (i.roll.chart m).light a)
    (bright : 0.75 ≤ Place.Sprite.pad (program i) i.roll m p) :
    j.soft ((program i).ann.pocketChart p) m := by
  obtain ⟨_, faith, _⟩ := h.sprite
  obtain ⟨_, _, ap⟩ := wings h.credible m
  rw [faith.pad_at e l] at bright
  have pos : 0 < (i.roll.wing m).shine a.1 := by
    refine lt_of_le_of_ne (ap.shine _).1 ?_
    intro z
    rw [← z, mul_zero, zero_mul] at bright
    norm_num at bright
  have lamp : Geo.Lamp (i.roll.wing m) ((program i).ann.pocketChart p) := ⟨a, l, e⟩
  have canv := h.credible.suite.attune m a pos l (by rw [e]; exact at_floor h hp)
  rw [canv, ap.light (show 0 < (i.roll.wing m).canvas a by rw [canv]; exact one_pos),
      one_mul, mul_one] at bright
  erw [dye h]
  refine ⟨h.credible.suite.lamp _ _ lamp, at_floor h hp, a, ⟨?_, ?_⟩, e⟩
  · intro t lt
    have := K.real_strictMono lt
    rw [real_scientific] at this
    exact this.le.trans bright
  intro t lt
  have := K.real_strictMono lt
  rw [real_scientific] at this
  change _ ≤ (i.roll.wing m).canvas a
  rw [canv]
  exact this.le.trans (by norm_num)

/-- Soft and hard together get the stronger activation value. -/
private theorem pad_room {m p}
    (u : j.soft ((program i).ann.pocketChart p) m)
    (v : j.hard .cut ((program i).ann.pocketChart p) m) :
    0.78 ≤ Place.Sprite.pad (program i) i.roll m p := by
  obtain ⟨_, faith, _⟩ := h.sprite
  obtain ⟨_, fl, a, w, e⟩ := (dye h _ _).mp u
  have l := light h.credible w
  have pos := (show 0 < (1:K) by exact one_pos).trans_eq l.symm
  have v := (h.hard ..).mp v a w e 0.78 (by norm_num [gleam])
  rw [real_scientific] at v
  have canv := h.credible.suite.attune _ _
    (lt_of_lt_of_le (by norm_num) v) pos (by erw [e]; exact fl)
  rw [faith.pad_at e pos, l, canv, one_mul, mul_one]
  exact v

private theorem positive {m a} (lit : i.roll.Lit m a) :
    0 < (i.roll.chart m).light a := by
  obtain ⟨t, ht, le⟩ := lit
  exact ((map_zero K.real).symm.trans_lt (K.real_strictMono ht)).trans_le le

/-- Both directions of cut activation, and patch width. -/
theorem wick : Wick j where
  ap u := ((dye h _ _).mp u).1.1
  span hp hq pr :=
    ⟨(bridge h .cut hp hq pr _).1,
      fun u s => (bridge h s hp hq pr _).2 u⟩
  late _ := (h.hard ..).mpr (fun _ w _ => w.1)
  schedule c_win win _ u v := by
    obtain ⟨_, _, req⟩ := h.sprite
    exact req.schedule _ c_win _ win (pad_room h u v)
  works {c t} w := by
    obtain ⟨_, _, req⟩ := h.sprite
    have tone := req.tone _ w
    constructor
    · let p := Glass.center (j.a.y c)
      have win : p ∈ Glass.window (program i).d (j.a.y c) :=
        ⟨Price.zero, by change Price _ (j.a.y c - j.a.y c); rw [sub_self]; exact .zero⟩
      have lamp : Geo.Lamp (i.roll.wing t.hue) ((program i).ann.pocketChart p) :=
        ⟨_, positive h (tone.lit win), tone.pos win⟩
      have band : p ∈ (program i).ann.pocketBand := (shed h).pocket .zero
      have a := (Dial.admit_pocket h.ready.regular band).mp
        (h.credible.suite.lamp _ _ lamp).1
      exact Dial.Ap.mono a (mon_pos _).le (by norm_num)
    intro p hp win
    exact from_pad h hp (tone.pos win) (positive h (tone.lit win)) (req.pad _ w _ win)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
