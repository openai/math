module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlPayloadRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.AdjDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Demand

/-!
# Chamber playback

Interface for the chamber phase feedback problem; cf. PRS III.E and IV.C.
Macroscopic (no rapid phase) variables in acceleration normalization for
the reduced equations. One chamber and spectral twist at a time. Internal
fields and exact equations; in particular exact demands. NSA bounds on
jets with losses, allowing a negligible discrepancy in the equation
outside the interaction diamonds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Stab.Laser Stab.Port.Control Ultra
open scoped FastInstances

/-- Data for the chamber problem.
`wait` sets a window for each sending node, as number of ticks from slot
start. The physical duty half-duration is `r`, also the cap width;
gain factor `h^4`. -/
structure Form where
  way : Way
  side : Bool
  P : V 4 → WJ.LC (Fin 10) ℝ
  fund : Finset UnitID
  wait : UnitID → ℕ
  dev : UnitID → Device
  r : UnitID → ℝ
  h : UnitID → ℝ

namespace Form

abbrev d (F : Form) : ℝ := F.way.period

/-- Fundamental nodes. -/
def Funds (F : Form) : Prop :=
  ∀ i : UnitID, i ∈ F.fund ↔ F.way.has i ∧ i.Home F.way.ticks ∧ F.side = i.origin

def taper (F : Form) (i : UnitID) : ℝ → ℝ :=
  veil (i.slot + F.wait i)

def Quiet (F : Form) (w : CF) : Prop :=
  ∀ i, F.way.has i → F.side = i.origin →
    ∀ x ∈ F.way.diamond i (15 * Way.L), ∀ v, w v x = 0

end Form

structure Band.Guard (b : Band) (F : Form) : Prop extends Band.Nice b F.d where
  avoids (i : UnitID) : F.way.has i → F.side = i.origin →
    ∀ x ∈ F.way.diamond i (15 * Way.L), x ∉ tsupport b.column ∧ x ∉ tsupport b.sense

abbrev Script := UnitID → Bool → Desk → ℝ

/-- Admissible offset for the physical reading. -/
def Balanced (Ω : Scale) (F : Hy Form) (y : Hy Script) : Prop :=
  ∀ i : Hy UnitID, Ev (i ∈ F.fund) → ∀ b : Bool, Tame Ω.sub (y i b)

/-- A pinned reply, in complex form using real probes.
`q` is the column coefficient. `w` is the smooth part of the wave; `p`
the pole correction in each interaction diamond. `Z` is emission density.
`E` is the wave discrepancy. -/
structure Voice where
  q : ℂ
  w : CF
  E : CF
  p : UnitID → Bool → Wave
  Z : Script

/-- Source remaining after subtracting external, column and discrepancy
forcing; this must come from emission. -/
def Voice.delta (v : Voice) (F : Form) (z : ℂ) (band : Band) (f : CF)
    (b : Bool) : Wave :=
  Shard.act F.P (v.w (probe b)) - f (probe b) -
    roll F.d z band.column (probe b * v.q) - v.E (probe b)

/-- Exact equations.

* At each node the input for device demand is offset plus the long
  reading (incoming to the vertex) of the smooth part plus the short
  reading of the pole.
* Exterior emission is on outgoing lanes only, with taper squared;
  the formula is given for fundamental lanes (to use with echo covariance).
* Inside the diamond use the corrected field instead; the equation holds
  on the punctured domain with full untapered emission.
-/
structure Law (F : Form) (z : ℂ) (band : Band) (f : CF) (y : Script)
    (goal : ℂ) (v : Voice) : Prop where
  inactive : band.active = false → v.q = 0
  quiet : F.Quiet v.E
  peek (b) : band.peek (v.w (probe b)) = (probe b * goal).re
  demands (i b) : i ∈ F.fund →
    (F.dev i).Demands (F.h i) (F.r i) (F.r i) (v.Z i b)
      (y i b + F.way.long i (v.w (probe b)) + F.way.short i (v.p i b))
  support (b x) : x ∈ F.way.exterior F.side → v.delta F z band f b x ≠ 0 →
    ∃ i l, F.way.On F.side i l x ∧ F.way.Out F.side i l (x 0)
  lane (b x i l) : x ∈ F.way.exterior F.side → i ∈ F.fund →
    F.way.On F.side i l x → F.way.Out F.side i l (x 0) →
    v.delta F z band f b x = F.taper i (x 0)^2 • F.way.emission i (v.Z i b) x
  chamber (b i) : i ∈ F.fund → ∀ ξ, Polar.punct (15 * Way.L) ξ →
    let x := F.way.chart i ξ
    Shard.act F.P (v.w (probe b) + v.p i b) x =
      f (probe b) x + F.way.emission i (v.Z i b) x

structure Reply (Ω : Scale) (F : Hy Form) (z : Hy ℂ) (band : Hy Band) (f : Hy CF)
    (y : Hy Script) (goal : Hy ℂ) (v : Hy Voice) : Prop where
  law : Ev (Law F z band f y goal v)
  size : ‖v.q‖ ≲[Ω.sub] 1
  wave : Twined Ω F.d z v.w
  error : Vanishing Ω F.d z v.E
  pole (i : Hy UnitID) (b : Bool) :
    Ev (i ∈ F.fund) → Way.Pole F.way i Ω.sub (v.p i b)
  emits (i : Hy UnitID) (b : Bool) :
    Ev (i ∈ F.fund) → Emits Ω.sub (F.r i) (F.r i) (v.Z i b)

/-- Solvability for all allowed external forcing, offsets, and observation
target. Optionally unbordered (`band` blank). When bordered we report as
`defect` the column coefficient for the unit observation test; this is used
to certify a spectral jump. No uniqueness is claimed. -/
structure Good (Ω : Scale) (F : Hy Form) (z : Hy ℂ) (band : Hy Band)
    (defect : Hy ℂ) : Prop where
  guardBand : Ev (band.Guard F)
  column : Tame Ω.sub band.column
  sense : Tame Ω.sub band.sense
  rolled : Twined Ω F.d z (roll F.d z band.column)
  quiet : Ev (F.Quiet (roll F.d z band.column))
  inactive : Ev (band.active = false → defect = 0)
  voice (f : Hy CF) (y : Hy Script) (goal : Hy ℂ) :
    Twined Ω F.d z f → Balanced Ω F y →
    ‖goal‖ ≲[Ω.sub] 1 → Ev (band.active = false → goal = 0) →
    ∃ v : Hy Voice, Reply Ω F z band f y goal v ∧
      Ev (f = 0 → y = 0 → goal = 1 → v.q = defect)

section
variable {Ω : Scale} {F : Hy Form} {y y' : Hy Script}

lemma Balanced.zero : Balanced Ω F 0 :=
  fun _ _ _ => ⟨.of_forall contDiff_const, fun _ => .zero⟩

lemma Balanced.add (hy : Balanced Ω F y) (hy' : Balanced Ω F y') :
    Balanced Ω F (y + y') := by
  intro i hi b
  have h := hy i hi b
  have h' := hy' i hi b
  exact ⟨(h.cd.and h'.cd).mono fun h => h.1.add h.2, fun x => (h.jets x).add (h'.jets x)⟩

variable {z goal goal' : Hy ℂ} {band band' : Hy Band} {f f' : Hy CF} {v : Hy Voice}

lemma Reply.congr_input (h : Reply Ω F z band f y goal v)
    (hb : Ev (band = band')) (hf : Ev (f = f'))
    (hy : Ev (y = y')) (hg : Ev (goal = goal')) :
    Reply Ω F z band' f' y' goal' v := by
  refine ⟨?_, h.size, h.wave, h.error, h.pole, h.emits⟩
  filter_upwards [hb, hf, hy, hg, h.law] with i eb ef ey eg hi
  rw [← eb, ← ef, ← ey, ← eg]
  exact hi

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay
