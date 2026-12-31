module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry

/-! # The effective iteration

Specifications for the AdS activation step.

At a fixed stage, we activate the current catalyst, group by group.
As yet unactivated waves carry a quadratic debt. So do the waves of
the *next* catalyst: anticipating even one stage further would be
unnecessary at these tolerances, but this degree of lookahead matters.
We have to match these debts at both ends of the stage.

* Input: initial (effective) residual ready after changing just a
  soft metric field (`Day.Ignites`).
* Synthesis capability: can cancel soft errors with cubic responses
  to one group (`Day.CubeCapability`).
* Output: an admissible command giving high precision after including
  the next-catalyst debt, as well as some control at first order
  (`Day.EndReport`). Ready to peel.

In particular, the input to this iteration and its entire construction
are within one zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section

open ZoomCalc Respond Profile Bell
open scoped FastAdd

variable [Zoom]

/-! ## Debt, debt averages, waves -/

namespace Metre

/-- Quadratic contribution in an oriented wave (the real wave is twice
its real part). The conjugate-paired second variation; real part
removes no content when the second variation is symmetric. -/
def debt (F : Cmd K → Report K) (W : Cmd K) (v : Cmd KC) : Report K :=
  Tint.re (var2 F W v (Tint.bar v))

/-- Soft errors. Einstein and optical parts, in that order. -/
abbrev Smog (F : Type) := (KV 4 → Sq 4 F) × (TS K → F)

section

variable {F : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]

/-- Errors at angle zero-frequency. -/
def smog (R : Report F) : Smog F :=
  (average R.E, average R.O)

/-- Average out visitor dependence (both visitor angles). -/
def blur (R : Report F) : Report F :=
  (fun θ x => Profile.proj visitors (fun φ => R.1 φ x) θ,
   fun θ x => Profile.proj visitors (fun φ => R.2.1 φ x) θ,
   fun θ x => Profile.proj visitors (fun φ => R.2.2 φ x) θ)

end

def wallCmd {F : Type} [Zero F] (μ : Ang → KV 4 → Potential F) : Cmd F :=
  (μ, 0)

/-- Output precision on the indicated aperture. -/
structure ClearOn (d : Day) (e : K) (p : ℝ) (f : Smog K) : Prop where
  E : ∀ x ∈ d.booth.Ice e, Price p (f.1 x)
  O : ∀ z ∈ d.booth.Reel e, Price p (f.2 z)

end Metre

open Metre

namespace Day
variable (d : Day)

def chordCmd (m : WSlot K) (j : Fin 3) : Cmd KC :=
  wallCmd (d.chordNote m j)

def guestCmd (l : Label K) : Cmd KC :=
  wallCmd (d.guestNote l)

abbrev nowGrid := d.now.slots d.booth.beats
abbrev guestGrid := d.soon.labels d.booth.beats

/-- Full response (at top dictionary). -/
abbrev topAct := d.act (.top false) 0
abbrev guestAct (l) := d.act (.top true) l

/-! ## Ignition -/

/-- Soft errors from quadratic responses at zero. -/
def firstDebt : Smog K :=
  ∫ᴮ m, ∑ j, smog (debt d.topAct 0 (d.chordCmd m j)) ∂d.nowGrid

structure Spark (β : KV 4 → Sq 4 K) : Prop where
  regular : Fringe (Mesh.wall (pace 0) (d.booth.Ice d.ret)).pad (1.7 * d.k) β
  tile : TilesOn d.booth.trueSpace (d.booth.Ice d.ret) β
  symm : ∀ x ∈ d.booth.Ice d.ret, (β x).IsSymm
  foam : ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam 1 → β x = 0
  E : ∀ x ∈ d.booth.Sea d.ret,
    Price (3 * d.k) (WAction.B omega (d.g + β) x + d.firstDebt.1 x)
  O : ∀ z ∈ d.booth.Reel d.ret,
    Price (3 * d.k) (d.booth.kl (d.g + β) d.seed.a d.seed.hi z + d.firstDebt.2 z)

def Ignites : Prop :=
  ∃ β, d.Spark β

/-! ## Synthesis capability -/

/-- Last retreat used by activation. -/
def coda : K := d.e + d.slide / 2

/-- Soft source that synthesis commits to cancel. -/
structure Flue (i : ℕ) (e h : K) (f : Smog K) : Prop where
  E : Fringe (Mesh.wall (pace i) (d.booth.Ice e)).pad (3 * fee d.k i) f.1
  O : Fringe (Mesh.disc (pace i) (d.booth.Reel e)).pad (3 * fee d.k i) f.2
  Es : TilesOn d.booth.trueSpace (d.booth.Ice e) f.1
  Os : TilesOn d.booth.trueOpt (d.booth.Reel e) f.2
  symm : ∀ x ∈ d.booth.Ice e, (f.1 x).IsSymm
  foam : ∀ x ∈ d.booth.Ice e, x ∈ Foam h → f.1 x = 0
  drain : ∀ x ∈ d.booth.Sea e, Price (3 * fee d.k i + 0.60 * d.k) (resDiv omega d.g f.1 x)
  lofty : Lofted (d.booth.Reel e) f.2

/-- Soft effect of an oriented triple. -/
def cubeChord (W : Cmd K) (m : WSlot K) : Smog KC :=
  smog (var3 d.topAct W (d.chordCmd m 0) (d.chordCmd m 1) (d.chordCmd m 2))

/-- Cubic contribution from a group of waves, phase factor z in each slot. -/
def cubeSong (i : ℕ) (z : WSlot K → KC) : Smog K :=
  (2 : K) • Tint.re (∫ᴮ m,
    if m.index = i then z m • d.cubeChord 0 m else 0 ∂d.nowGrid)

structure Tune (z : WSlot K → KC) : Prop where
  lifts : LiftsOn z d.nowGrid.set
  unit : ∀ m ∈ d.nowGrid.set, (z m).normSq = 1

end Day

namespace Respond.Cmd
variable {F : Type} [Zero F]

/-- Through-foam condition on an input. -/
def Foamy (d : Day) (h : K) (W : Cmd F) : Prop :=
  ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam h → W.β x = 0

structure Poetic [SMul K F] (d : Day) (h : K) (W : Cmd F) : Prop where
  tiled : W.Tiled d
  dummy : Tiles d.booth.optPer W.q
  lofty : W.Lofty d
  foamy : W.Foamy d h

end Respond.Cmd

namespace Day
variable (d : Day)

/-- A controlled soft command. -/
structure Hum (r p : ℝ) (W : Cmd K) : Prop where
  invariant (θ) : W.μ θ = W.μ 0
  μ : Fringe (Mesh.wall r Yard).pad p (W.μ 0)
  β : Fringe (Mesh.wall r (d.booth.Ice d.ret)).pad p W.β
  symm : ∀ x ∈ d.booth.Ice d.ret, (W.β x).IsSymm
  a : Fringe (Mesh.disc r (d.booth.Reel d.ret)).pad p W.a
  q : Fringe (Mesh.disc r Set.univ).pad p W.q

structure Verse (i : ℕ) (e' h' : K) (f : Smog K) (z : WSlot K → KC) (c : Cmd K) : Prop where
  tune : d.Tune z
  hum : d.Hum (pace (i+1)) (3 * fee d.k i - 0.05 * d.k) c
  poem : c.Poetic d h'
  clears : ClearOn d e' (3 * fee d.k i + 0.20 * d.k)
    (f + (smog (d.topAct c) - smog (d.topAct 0)) + d.cubeSong i z)

/-- Ability to cancel soft sources with a combination of a soft
correction and the cubic response at zero. -/
def CubeCapability : Prop :=
  ∀ (i : ℕ), i < nAct → ∀ (e e' h h' : K),
    d.ret ≤ e → e < e' → e' ≤ d.coda → 1/2 ≤ h' → h' < h → h ≤ 1 →
    ExactPrice 0 (e' - e) → ExactPrice 0 (h - h') →
    ∀ f, d.Flue i e h f → ∃ z c, d.Verse i e' h' f z c

/-! ## Output with next-catalyst debt -/

def guestHead (W : Cmd K) (l : Label K) : Report KC :=
  var1 (d.guestAct l) W (d.guestCmd l)

def guestDebt (W : Cmd K) (l : Label K) : Report K :=
  blur (debt (d.guestAct l) W (d.guestCmd l))

/-- Response plus debt due solely to the guest (next) catalyst. -/
def withGuests (W : Cmd K) : Report K :=
  d.topAct W + batch d.guestGrid (d.guestDebt W)

structure EndSheet (W : Cmd K) : Prop where
  allowed : Allowed d (.top false) 0 (0.79 * d.k) W
  poem : W.Poetic d (1/2)
  near : Price (0.78 * d.k) (d.topAct W - d.topAct 0)
  lofty : ∀ l ∈ d.guestGrid.set, (d.guestDebt W l).Lofty d
  E : ∀ θ, ∀ x ∈ d.booth.Ice d.coda,
    Price (3.10 * (HG*d.height)) ((d.withGuests W).E θ x)
  O : ∀ θ, ∀ z ∈ d.booth.Reel d.coda,
    Price (3.10 * (HG*d.height)) ((d.withGuests W).O θ z)
  head : ∀ l ∈ d.guestGrid.set, ∀ θ, ∀ x ∈ d.booth.Ice d.coda,
    Price (2.8 * (HG*d.height)) ((d.guestHead W l).E θ x)

def EndReport : Prop := ∃ W, d.EndSheet W

end Day

namespace Metre

class Theory : Prop where
  activate : ∀ [Zoom] {d : Day},
    d.Sound → 10^200 ≤ d.k → d.Ignites → d.CubeCapability → d.EndReport

end Metre

end

namespace Foundry

/-- The required synthesis capability, for the foundry model. -/
class Cubic [Request] [Design] [Block] [Foundry] : Prop where
  cubic : DayEstablished model (fun d => d.CubeCapability)

end Foundry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
