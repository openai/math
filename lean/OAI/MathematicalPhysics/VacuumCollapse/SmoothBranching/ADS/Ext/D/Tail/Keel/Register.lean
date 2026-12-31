module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# The sleeve packet

Register the decoder, payload writer, and the two-way compatibility.
For egress we still need a guarantee (`Ash`) on the outgoing metric
before writing. We also make available sharper widths for use during
the annual step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra Stage Silo

open Stage.Scenario

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables]

@[instance_reducible] def makeAwning : Awning :=
  ⟨fun d s => cold d.env.ann d.almanac (s.get 360000)⟩

variable [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

@[instance_reducible] def makeSleeve [Cast] : ArcticSleeve where
  g := unfoldSleeve Scenario.ann y point.almanac.X (Hand.old.get 360000)

section

open Calendar
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [T.Glide.Safe] [Forecast.Ready]

theorem facility {i : ℤ} (hi : Run i) :
    Facility Scenario.ann (slip i) point.env.ann (point.shift i).almanac := by
  have l := Scenario.link i
  have t := timing hi
  refine {
    chart := T.Glide.Safe.holds.link
    date := l
    step := Desk.X_shift i
    dial := Slip.reads_dial _ l.age l.oldPage (Desk.X_shift i) ?_
    freq := t.inherited_pos
    fee := t.inherited_price.mono (neg_nonpos.mpr (slip i).pos.le)
    regular := (T.Glide.Safe.holds.regular i hi).mono ?_ }
  · change Ev (((Desk.here.shift i).shift (-1)).X = stepR (-Desk.xw (i-1)))
    simpa only [sub_eq_add_neg, Mark.shift_add] using Desk.X_shift (i-1)
  · refine div_le_self (Desk.xw_pos i).le (one_le_pow₀ (Nat.one_le_cast.mpr ?_))
    exact (Desk.menu i).pos (by decide +kernel)

theorem facility_here :
    Facility Scenario.ann y point.env.ann point.almanac := by
  simpa only [Input.shift, Mark.shift_zero] using facility Calendar.today

theorem facility_next :
    Facility Scenario.ann z point.env.ann point.next.almanac :=
  facility (run (by decide))

end

variable [Cast]

/-- Sharp rates to use for Castoff. -/
class ArcticWax [ArcticSleeve] : Prop where
  wx [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (q : Grid.Q K) (d) :
    8*(y).x ≤ d → ExactPrice d (q 2) →
    Hol (ArcticSleeve.g ∘ Scenario.ann.pocketChart) (box (Grid.rate d) q)

section

attribute [local instance] makeAwning makeSleeve
variable [T.Glide.Safe] [Forecast.Ready] [FilterTheory] [TransferTheory] [AxK.Theory] [ElemTheory]

theorem makeArctic [Geo.Locate] : Arctic where
  read _ := facility_here.read (Hand.old.get 360000)

theorem makeArcticWax : ArcticWax where
  wx q d := facility_here.wx (Hand.old.get 360000) q d

end

/-! ### Round trip -/

variable [OutBed]

/-- Guarantee for the payload writer. -/
class Ash : Prop where
  fit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Fit Scenario.ann z OutBed.g

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def Record (f : Hy (Cloth ℝ)) : Prop :=
  ModelsOn (OutBed.g ∘ Scenario.ann.pocketChart) (Grid.data point.next.almanac.X f)
    Scenario.ann.pocketBand

open Classical in
def payload : Hy (Cloth ℝ) :=
  if h : ∃ f : Hy (Cloth ℝ), Record (@f) then h.choose else 0

theorem payload_record [Ash] [FilterTheory] [T.Glide.Safe] [Forecast.Ready] :
    Record payload := by
  have h : ∃ f, Record f := facility_next.encode Ash.fit
  unfold payload
  simp only [dite_eq_left h]; exact h.choose_spec

end

stage_state 360000 payload

attribute [local instance] makeAwning

theorem makeRoundtrip [Aperture] [Vista] [T.Glide.Safe] [Forecast.Ready] [Geo.Locate]
    [FilterTheory] [TransferTheory] [ElemTheory] [AxK.Theory]
    [Written] [payload.Packed] [Ash] :
    Roundtrip where
  exists_read := by
    intro _ _ _ _ _
    let f : Hy (Cloth ℝ) := Written.new.get 360000
    have e : Eq (α := Hy (Cloth ℝ)) f payload := by
      funext u
      exact Bus.get_eq payload.Packed.eqn
    have r : Record f := e.symm ▸ payload_record
    refine ⟨_, facility_next.read f, fun x l u => ?_⟩
    exact facility_next.decode Ash.fit r x ⟨l,u⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeAwning
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeSleeve
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeArctic
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeArcticWax
  SmoothBranching.ADS.Ext.D.Tail.Keel.makeRoundtrip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel
