module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open

/-!
# Setting of the low chamber

Specialization of the studio (ADS dann and dstations). Books for:
* preview (`cabinet false`): short chords (non-lip L staves), no programs;
* actual (`cabinet true`): short chords and connecting arcs. Programs in
  the short chords for renewal.
In both cases the hall and year for pens are **ahead**, but
synchronization uses the **current** year's time spacing.

`Valid`: guarantees, including cabinet credentials, agreement with
the annular background, synchronization and rescue.

Coefficients of the tape are set using the probe families of `Air`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc

variable [Zoom]

theorem Sync.period {s : Spacing K} {m : K} {d : Sky}
    (ht : Round s.inherited s.slow (d 2) (d 0)) (hz : IntK (m*d 1 / (2*K.pi))) (a : Sky) :
    Sync s m (d+a) a .ident := by
  refine ⟨-d 0, -d 1, ?_, ?_, ?_⟩
  · rw [Pi.add_apply, show a 2 - (d 2 + a 2) = -d 2 by abel]
    exact ht.neg
  · rw [mul_neg, neg_div]
    exact hz.neg
  · change _ = (((d+a).turn.trans (-d).turn).trans a.turn.symm)
    rw [← Sky.turn_add, show d + a + -d = a by abel, Rotate.Iso.trans_symm]

theorem Sync.rotates (s : Spacing K) (m : K) (a b : Sky) :
    Sync s m (still a + b) b a.turn := by
  refine ⟨0, 0, ?_, by simp, ?_⟩
  · change Round _ _ (b 2 - (0 + b 2)) 0
    rw [zero_add, sub_self]
    exact .zero
  · have he : b.turn.symm = (-b).turn := Rotate.Iso.symm_az ..
    rw [he]
    change _ = (((still a + b).turn.trans (0 : Sky).turn).trans _)
    rw [← Sky.turn_add, ← Sky.turn_add, add_zero, add_neg_cancel_right, Sky.turn_still]

end

section
open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Zoom]

abbrev toll (s : Slip) : Toll := { Toll.base s.year with charge := s.x * c 70 }

open scoped Classical
variable [Block] [Relay.Press] [T.Disk.Engine]

/-- Which pens. -/
@[no_expose] def roster (l : Lane) (active : Bool) : Finset Year.Cell :=
  (cells l .full).filter fun a =>
    (a.rank = 0 ∧ ¬ Geo.isLip a) ∨ (active ∧ a.rank = 4)

omit [Zoom] in
theorem mem_roster {l : Lane} {active : Bool} {a : Year.Cell} :
    a ∈ roster l active ↔
      a ∈ cells l .full ∧
      ((a.rank = 0 ∧ ¬ Geo.isLip a) ∨ (active ∧ a.rank = 4)) :=
  Finset.mem_filter

variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp]
variable [Script] [Cast] [NomNext] [Desk] [Desk.Compact] [Scenario] [Hand]

open Stage.Scenario
attribute [local instance] Scenario.calendar

abbrev sync := Sync (Calendar.slip 0).time hall.mz

def cabinet (active : Bool) : Studio.Cabinet where
  y := (Calendar.slip 1).year
  cells := roster Scenario.lane active
  ask a b := active ∧ a.rank = 0 ∧ ¬ Geo.isLip a ∧ b.1 = false ∧ b.2.val = 0
  stand := .ahead
  j := 0
  k := 0
  Λ := hall.lam
  toll := toll (Calendar.slip 1)
  scene := (Passport.file ahead .full true).scene
  cue := {f | Hears hall.ann (Calendar.slip 1) (1000 * (toll (Calendar.slip 1)).charge) f}

theorem mem_cabinet {active : Bool} {a : Year.Cell} :
    a ∈ (cabinet active).cells ↔
      a ∈ cells Scenario.lane .full ∧
      ((a.rank = 0 ∧ ¬ Geo.isLip a) ∨ (active ∧ a.rank = 4)) :=
  mem_roster

theorem cells_mono : (cabinet false).cells ⊆ (cabinet true).cells := by
  intro a h
  obtain ⟨ha,h|h⟩ := mem_cabinet.mp h
  · exact mem_cabinet.mpr ⟨ha,.inl h⟩
  · cases h.1

theorem move_mono : (cabinet false).air.move ⊆ (cabinet true).air.move :=
  fun _ ⟨l,h,g⟩ => ⟨l,cells_mono h,g⟩

theorem cabinet_lobby_rest (active v) :
    (cabinet active).lobby (Sky.rest v) = ahead.lobby .full v := by
  have : Sky.rest v = Passport.calm v := funext fun i => by fin_cases i <;> rfl
  rw [this]
  exact Passport.lobby_calm ahead .full true v

theorem preview_empty : IsEmpty (cabinet false).Slot :=
  ⟨fun s => Bool.false_ne_true s.yes.1⟩

theorem cabinet_drive (active) : (cabinet active).drive = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨⟨s,rfl⟩,hs⟩
  rw [s.stamp_batch] at hs
  exact Bool.false_ne_true (s.yes.2.2.2.1.symm.trans hs)

variable [Pen.Press] [Pen.Chief]

def booth (a : Year.Cell) (e : Bool) : Studio.Rescue.Booth (cabinet true).studio where
  wing v := (((cabinet true).lobby v).stave a).wing e
  slots := {s : (cabinet true).Slot | s.cell = a ∧ s.wing = e}
  sync := sync

end

/-! ## Guarantees -/

open ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

attribute [local instance] Scenario.calendar

class Valid : Prop where
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) : (cabinet active).Open
  healthy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active a x) :
    Healthy (((cabinet active).lobby a).base x)
  agree [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active a x) :
    |hall.ann.level x| ≤ 3 * (Calendar.slip 1).dial.Ldiam →
    ((cabinet active).lobby a).base x = hall.ann.gCart x
  venue [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) :
    UniformZ (1000 * (toll (Calendar.slip 1)).charge) (Function.uncurry (cabinet active).venue)
  arcade [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) :
    Arcade hall.ann (Calendar.slip 1) active (cabinet active).air
  eye [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) :
    Eye hall.ann (Calendar.slip 1) (cabinet active).back
  nom [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) {a b i} :
    sync a b i →
    Rotate.NomMatch i Set.univ ((cabinet active).lobby a).base ((cabinet active).lobby b).base
  cell [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) {a b i} :
    sync a b i → ∀ l ∈ (cabinet active).cells,
      Rotate.CellMatch ⟨i,false⟩ Set.univ (cabinet active).port 1 (cabinet active).y
        (cabinet active).scene.leaflet l false true
        ((cabinet active).lobby a) ((cabinet active).lobby b)
  sync [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) {a b i} :
    sync a b i → (cabinet active).studio.Sync a b i
  hard [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {a} :
    a ∈ (cabinet false).cells → ∀ e, Studio.Rescue.HardCard ∅ (Calendar.slip 1).year 0 (booth a e)
  quiet [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {σ : Type} [Finite σ]
      (t : (cabinet false).studio.Take σ) :
    t.Fine → ∀ d, d.size ≤ (cabinet false).studio.cap → ∀ θ X,
      hall.ann.level X ∈
        Set.Icc (1.49 * (Calendar.slip 1).dial.Ldiam) (1.51 * (Calendar.slip 1).dial.Ldiam) →
      t.h d (θ,X) = t.g d X

theorem Valid.rotates [Valid] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (active) :
    (cabinet active).studio.Rotates :=
  fun _ _ => Valid.sync _ (Sync.rotates ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip
