module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Contract

/-!
# Reserve placements and receipts

For F D7,D9,D10. A batch gives one launch per part, provided with all
keys at once. Often one leg is marked and we keep the other launches
fixed. A coherent transaction specifies one key per part coherently;
we can then read responses on the batch restricted to such a
transaction. (On a cutting stage such readings may require a change
of grade.)

Here is the basic launch vocabulary. We give ray shape tests separately
from grade, size, reality, and (for JO) a hollow-tag test.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {m : Menu} {b : Book}

abbrev sun (t : Target m) (h : Bool) : Ask m :=
  (Node.root (.cut t)).ask h

abbrev moon (d : Date m) (p : Pixel m) : Ask m :=
  (Node.root (.star d p)).ask ()

/-- Placement for a cohort. -/
abbrev Batch (a : Atlas b) := Part → Kick a

variable {a : Atlas b}

def leg (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) (i : Part) : Stem a :=
  (c, h.hit i, (h.hit i).cap x)

namespace Batch

section
variable (F : Batch a)

def Cut : Prop :=
  ∀ {i k}, F i k ≠ 0 → (∃ t h, k.r = (sun t h).hit i) ∧
    (k.x (0, .head) = 1 ∨ k.x (0, .head) = -1) ∧ k.x (0, .knot) ≠ 0

def Night (d : Date b.page) : Prop :=
  ∀ {i k}, F i k ≠ 0 → (∃ p, k.r = (moon d p).hit i) ∧
    (k.x (d, .head) = 1 ∨ k.x (d, .head) = -1)

def strike (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) (i : Part) : Spark :=
  F i (leg c h x i)

/-- Hollow-tag test for star placements. At the badge leg, the
dependence on *that one* tag is just an annihilating factor on an
interpolation rail. The other legs are independent on this rail. -/
def Hollow (d : Date b.page) : Prop :=
  ∀ c p x t,
    let s := F.strike c (moon d p)
    let ix : Index b.page := (d, .foil t)
    let f i y := s (Function.update x ix y) i
    let j := dims.badge t
    CartInt x → s x j ≠ 0 → ∃ (r : Rail) (a : K → KC),
      r.wage = 0 ∧ x ix ∈ r.set ∧ LiftsOn a {y | IntK y} ∧
      (∃ q : ℝ, Price q a) ∧
      (∀ n : ℕ, (∫ᶻ y : K, a y * (y : KC)^n ∂gridZ) = 0) ∧
      (∀ y, a y ≠ 0 ↔ y ∈ r.set) ∧
      (∀ y ∈ r.set, IntK y) ∧
      (∀ y, IntK y → f j y = a y • s x j) ∧
      (∀ y ∈ r.set, ∀ i ≠ j, f i y = s x i)

def Self : Prop :=
  ∀ i, (F i).Pair (F i)

def focus (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) : Batch a :=
  fun i => Pi.single (leg c h x i) (F i (leg c h x i))

end

def Good (j : Jar b) (F : Batch j.a) (e : Age) : Prop :=
  ∀ i, (e.showing j).Contract (F i)

variable (o : Office b) (F : Batch o.a)

def sunPack : Sample b.page Part :=
  ⟨.wall, fun i => o.seed (F i)⟩

/-- All players on a wall stage. -/
def fac : Output (Fin (G.dim b.page)) := (F.sunPack o).grit o.rig Finset.univ

def HP (u : Packet b.page) (j : ℕ) (i : Part) : Packet b.page :=
  primary o.rig j u (o.seed (F i))

def moonPack (j : ℕ) : Sample b.page Part :=
  ⟨.mac none, F.HP o 0 j⟩

end Batch

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
