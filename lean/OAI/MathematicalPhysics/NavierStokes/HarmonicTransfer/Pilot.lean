module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Protocol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Sails
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AirFieldsOfIncidentPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Scroll
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The long-flight interfaces

For any launch and incident branch satisfying the protocol, solve with
rigid-analytic dependence on those inputs (here in the sense of disc
families). The total potential on each side retains the old one by a
slow time change, plus the incident potential and dynamic jumps.

Also, boarding: assemble the long flight indexed by the notes
of the two-way solver, using supplied launch data and information
about incidents.

Scrolls: we play the solution record. For archiving we keep
the vacuum accounting and other properties on play.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Recording vacuum corrections (here and in subsequent stages)

Paper II A14–17. At a terminal stage we convert the jump solver's diagnostic
to physical coordinates on the rail (as distinct from packet coordinates).
This `Addendum` to the scroll gives a decomposition of the total vacuum Air:

* older Air (retimed and possibly scaled);
* change in incident vacuum (from such retiming and scaling);
* Air of jumps (potential and normal flux) in the current stage.

The same decomposition will then give an *exterior* representative. At a
handoff, both jumps vanish, and the stage glues with the last one.
-/

namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField FiberEquations ThroughLayer
open EmissionCurve.Shoal (sheet)
open scoped FastPack

variable [Scale]

abbrev Addendum (b : Tile Face) := TrigonometricField b × TrigonometricField b

/-- Zero throughout a time slice (e.g. in an overlap). -/
def Addendum.Blank {b : Tile Face} (d : Addendum b) (t : 𝓡) : Prop :=
  ∀ x a, d.1 ((t, x), a) = 0 ∧ d.2 ((t, x), a) = 0

variable [EmissionCurve] {τ ξ α : Tile 𝓡}
variable {b b' : Tile Face} [CellCap b] [CellCap b']

/-- Exterior vacuum addition in this stage. -/
abbrev Addendum.current (d : Addendum (sheet τ ξ α)) (t : 𝓡)
    (x : AsymptoticVector3) : 𝓡 × AsymptoticVector3 :=
  EmissionCurve.Shoal.water cre d (t, x)

/-- Decomposition of total Air in this stage. -/
def Scroll.Play (p : Scroll b) (d : Addendum (sheet τ ξ α))
    (older : Scroll b') (retime fac : 𝓡 → 𝓡) (change : 𝓡 → AsymptoticVector3 → 𝓡) : Prop :=
  ∀ i, ∀ t ∈ τ.dom, ∀ x a h, ‖h‖ < Column.reach →
    p.readAir i ((t, x), a) h =
    fac t • older.readAir i ((retime t, x), a) h +
      Incident.sample change t x a h +
      (EmissionCurve.solve i d).via (fun f => f (((t, x), a), h))

end HarmonicTransfer.ChamberSolution

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField FiberEquations
open scoped FastPack FastFlight

-- Additivity in the mixture.
theorem via_add {A B F : Type} [Add A] [Add B] [FunLike F A B] [AddHomClass F A B]
    (f : F) (x y : Air A) : (x + y).via f = x.via f + y.via f :=
  Prod.ext (map_add f ..) (Prod.ext (map_add f ..) (Prod.ext (map_add f ..) (map_add f ..)))

variable [Scale] [Params] [FarApart]

abbrev Data := Launch × Air Sky

namespace FastFlight

fast_pair 𝓡 Data

end FastFlight

variable [EmissionCurve]

def Change.shore (c : Change) (b : Side) : Air Sky :=
  EmissionCurve.solvePkt b c.edge

abbrev redux (p : Memory.TZ × 𝓡) := ((zeta p.1.1, p.1.2), p.2)

/-- Vacuum = retimed launch vacuum + incident + field of dynamic jumps. -/
def Song.Mix (l : Launch) (a : Air Sky) (s : Song) : Prop :=
  ∀ b, ∀ p ∈ win.slab.sky.dom,
    (s.air b).via (Packet.ev p) =
      (l.air b).via (Packet.ev (redux p)) +
      a.via (Packet.ev p) +
      (s.change.shore b).via (Packet.ev p)

section
variable [EmissionCurve.Props] [Layout] [LayoutBounds]

def port : Set Data := {d | d.1.Good ∧ Incoming d.2}

/-- Given launch and incident, solve with this vacuum accounting,
rigid-analytically in the inputs. -/
class Pilot : Prop where
  flies : ∃ f : Data → Song, RigOn f port ∧
    ∀ d ∈ port, (f d).Good d.1 ∧ (f d).Mix d.1 d.2

end

/-! ## Boarding -/

open ThroughLayer

/-- Vacuum accounting for the long-flight solution records,
extra information for the archive. -/
class Route.Melody [Capacity] [Route] : Prop where
  mix : ∀ n ∈ noteSet, (orbit n).Mix (launch n) n.slow.longAir

export Route.Melody (mix)

variable [EmissionCurve.Props]

private theorem high {f : Sky} {a b}
    (hf : star f = f) (hp : f.ZPeriodic EmissionCurve.per) (hang : f.Angular)
    (h : Incident.FlightJet (scalePowerNorm a) f) (hab : a ≤ b) :
    High f (fun _ => scalePowerNorm b) where
  real := hf
  periodic := hp
  pays {x} hx' := Packet.Pays.box hx' fun i => by
    split
    · refine ((h i x hx').mono_set (fun v hv =>
        ⟨(mem_dir hx'.1).mp hv.1, (show ‖v.2‖ < Column.reach from hv.2).le⟩)).mono ?_
      unfold scalePowerNorm
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hab (by norm_num [Ex.N])
    · rename_i hi
      have : i ≠ Label.ofAngle (Label.m i) := fun e => hi (by rw [e]; rfl)
      rw [hang i this]
      exact (JetBound.const _).mono norm_zero.le

omit [EmissionCurve] [EmissionCurve.Props] in
private theorem hush {f : Sky}
    (h : ∀ i p, p ∈ win.slab.sky.dom → p.1.1 ≤ overlap → f i p = 0) :
    column.Over overlapPatch f 0 := by
  intro x hx y hy
  rw [map_zero]
  exact Pack.ext fun i => h i (x, y) ⟨hx.1, hy⟩ hx.2.le

variable [Incident.LongLaw]

private theorem incoming {d} {y : Match.Slow d} (hy : y.OK) : Incoming y.longAir := by
  have h := Incident.LongLaw.flight hy
  have hr : star y.longAir = y.longAir := h.real
  exact {
    vacuum := h.vacuum
    old := ⟨hush h.blank.φ, hush h.blank.v.r, hush h.blank.v.z, hush h.blank.v.a⟩
    size := {
      φ := high (congrArg Air.φ hr) h.periodic.φ h.angular.φ h.pot (by norm_num)
      r := high (congrArg (·.v.r) hr) h.periodic.v.r h.angular.v.r h.vel.r (by norm_num)
      z := high (congrArg (·.v.z) hr) h.periodic.v.z h.angular.v.z h.vel.z (by norm_num)
      ang := high (congrArg (·.v.a) hr) h.periodic.v.a h.angular.v.a h.vel.a (by norm_num)
    }
  }

variable [Capacity] [Layout] [LayoutBounds] [Pilot]

theorem Pilot.board (l : Note → Launch)
    (hr : RigOn l noteSet) (hl : ∀ n ∈ noteSet, (l n).Good) :
    ∃ _ : Route, ∃ _ : Route.Law, ∃ _ : Route.Melody, launch = l := by
  obtain ⟨f, rig, ok⟩ := Pilot.flies
  let d (n : Note) : Data := (l n, n.slow.longAir)
  have good {n : Note} (hn : n ∈ noteSet) : n.slow.OK := (show n.OK from hn).call.request.slow
  have valid : Set.MapsTo d noteSet port :=
    fun _ hn => ⟨hl _ hn, incoming (good hn)⟩
  have rig_d : RigOn d noteSet := hr.prodMk
    (Incident.LongLaw.disc.comp (f := Note.slow) RigOn.id.fst.fst.fst @good)
  let r : Route := ⟨l, f ∘ d⟩
  have law : Route.Law := {
    launch_good := hl
    orbit_good := fun n hn => (ok (d n) (valid hn)).1
    rig_launch := hr
    rig_orbit := rig.comp rig_d valid
  }
  exact ⟨r, law, ⟨fun n hn => (ok (d n) (valid hn)).2⟩, rfl⟩

end HarmonicTransfer.CylinderEvolution

/-!
## Playing just the physical angle

Unlike the fat-profile plays, no dummy phase. Convenient for the Rail.
-/

namespace HarmonicTransfer.Tile
open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  (b : Tile X)

def hear : Deck (b.prod zTile) b where
  base := .fst ..
  θ := .snd ..
  ψ := 0
  dom _ h := h.1
  cap _ h := h.1
  θ_cap _ h := le_trans (show _ ≤ ‖K‖⁻¹ from h.2) (by tfast)
  ψ_cap v _ := by simp

abbrev hearSky := b.hear.prod FiberEquations.Column.heightTile

variable [CellCap b]

abbrev hearCap : CellCap (b.prod zTile) where
  radius := CellCap.radius b
  radius_pos := CellCap.radius_pos
  radius_le := CellCap.radius_le

attribute [local instance] hearCap

abbrev hearQ : Deck (b.prod zTile).qSlab b.qSlab :=
  (b.hear.prod yBand.tile).prod b.qBand.tile

open ContinuousLinearMap in
def hearV : b.Vol →L[𝓒] (b.prod zTile).FVol :=
  pi fun k => (pi fun i => b.hearQ.play.comp (proj i)).comp (proj k)

end HarmonicTransfer.Tile

/-!
## Playing the long-flight solution
-/

namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField FiberEquations ChamberSolution ThroughLayer
open scoped FastPack FastFlight FastScroll

variable [Scale] [Params] [FarApart]

abbrev stage : Tile Face := win.slab.prod zTile

@[reducible] instance stepCap : CellCap stage := win.slab.hearCap

theorem floor_long :
    {p | ‖p‖ ≤ scalePowerNorm (-1000)} ⊆ stage.qSlab.cap := by
  have h : scalePowerNorm (-1000) ≤ ‖K‖⁻¹ := by tfast
  refine (norm_floor le_rfl).trans (floor_in (fun _ hv => le_trans hv h)
    (fun _ hv => le_trans hv h) ?_)
  tfast

def printScroll (t : Tale) (weight : Fleet) (air : Weather) : Scroll stage :=
  (t.via win.slab.hear.play win.slab.hearV, win.slab.hearV weight,
    fun i => (air i).via win.slab.hearSky.play)

def Launch.scroll (l : Launch) :=
  printScroll l.story l.weight l.air

def Song.scroll (l : Launch) (s : Song) :=
  printScroll s.story l.weight s.air

section

variable [Capacity] [Route]

def enter (n : Note) : Scroll stage := (launch n).scroll
def scroll (n : Note) : Scroll stage := (orbit n).scroll (launch n)

end

/-!
## Archiving the long-flight solution

Paper II A14–16. Fields and equations needed in assembling stages into
a physical solution; includes the jumps of the exterior vacuum addition.
-/

variable [EmissionCurve]

def Song.addendum (s : Song) : Addendum stage :=
  (win.slab.hear.play s.change.j, win.slab.hear.play s.change.flux)

def overlapTimes := win.tile.dom ∩ Set.Iio overlap

variable [Capacity] [Route]

def addendum (n : Note) := (orbit n).addendum

variable [Skyline]

structure Voyage (n : Note) : Prop where
  sound : (scroll n).Sound n.stress
  slim : (scroll n).Slim
  ferries : (scroll n).Ferries win.tile.dom
  play : (scroll n).Play (addendum n) (enter n) zeta (fun _ => 1) n.slow.veil
  blank : ∀ t ∈ overlapTimes, (addendum n).Blank t
  seam : SameStory (nodes overlapTimes) (scroll n).story (enter n).story
  budget : ∀ t ∈ win.tile.dom, ∃ l F g,
    EmissionCurve.Shoal.Budget (addendum n) l F g t (EmissionCurve.Shoal.rad (stretch t))
      (stretch t) (‖K‖⁻¹) (‖t‖ ^ (-1.88 : ℝ))

class Route.Palimpsest : Prop where
  rig_scroll : RigOn scroll noteSet
  rig_addendum : RigOn addendum noteSet
  voyage : ∀ n ∈ noteSet, Voyage n

export Route.Palimpsest (rig_scroll rig_addendum voyage)

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
