module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlPayloadChannel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlPayloadRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlStageFrame

/-!
# Exterior feedback exchange

Message rule in the dual games, for a pinned linear job of PRS III.E, IV.C.
The interior counterpart is `Visit`. Briefly:

* the exterior requests a macro solution for a given force and offers
  an initial incoming phase (computed as if the mean wave were zero);
* in exchange for any appropriate return, it can produce the final
  phases, accounting for the effect of the mean wave.

The exchange includes a postcondition on deliveries, to be used to
finish the exterior solve. A mediator between this exchange and the
interior receipt rules will ensure an actual solution, with emission
response matched to the final phases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Cyl Ultra EAlg Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Games Optic
open scoped Matrix FastInstances

/-- Live slots of the game. -/
abbrev Active (w : Theater) (j : Job) (k : HSlot UnitID) : Prop :=
  Ev ((Ask.reply j).cue.uses w.site k.idx)

/-- Request by the exterior: macro force, initial phase and border target,
agreeing with the through-force message of the interior. In the special
(unit border) case we allow only zero force and zero initial phase. -/
structure Request (w : Theater) (j : Job) (special : Prop)
    (T : ℝ) (f : Hy (Multi UnitID MeanFn))
    (p : Hy (Duo Fabric)) (init : Hy (Multi UnitID PhaseFn)) (v : Hy ℂ) : Prop where
  wide : Wide w (.reply j) p
  f_match (k) : Active w j k →
    Ev (Set.EqOn (w.site.way.liftR k.idx (p k.bit)) (f k.val)
      ((w.site.inlet k.idx).c.diamond T))
  tame (k) : Active w j k →
    TameOn w.scale.sub
      ((w.site.inlet k.idx).overlap T ∩ (w.site.inlet k.idx).lane .back 10)
      (init k.val)
  value : Ev (‖v‖ ≤ 1 ∧ (¬j.band.active → v = 0))
  test : special → Ev (p = 0 ∧ v = 1)
  test_phase : special → ∀ k, Active w j k → Ev (init k.val = 0)

/-- Emission densities of all echoed packets reconstructed from the
fundamental ones. Labels in zoom units. -/
def Repeats (s : Site) (side : Bool) (z : ℂ) (Z : Multi UnitID Density) : Prop :=
  ∀ i, s.home i → side = i.origin → ∀ (k : ℤ) (b : Bool),
    Z (i.shift (k * s.ticks), b) = rotate (z ^ k) (fun c => Z (i, c)) b

/-- Exterior radiation source, in Cartesian acceleration encoding.
Uses chamber proper-time phase, chamber flux, and density taken at
zoom label; the taper occurs squared. -/
structure Dust (s : Site) (side b : Bool) (Z : Multi UnitID Density)
    (d : Fabric) : Prop where
  support (x) : x ∈ s.exterior → d x ≠ 0 →
    ∃ y i l, x = putAt side y ∧
      s.way.On side i l y ∧ s.way.Out side i l (y 0) ∧ s.way.size i l < 10
  lane (y i l) : putAt side y ∈ s.exterior → s.way.size i l < 10 →
    s.way.On side i l y → s.way.Out side i l (y 0) →
    d (putAt side y) = s.mint.via side y *ᵥ
      ((Replay.veil (i.slot + s.wait i) (y 0) ^ 2 *
        s.way.flux side y * Z (i, b) (s.way.zoomLabel i l)) •
        Reduced.emit (s.mint.base side y) (s.way.k side y))

/-- Return to the exterior: mean wave, negligible tape, column
coefficient and emission densities. Solves macro equation with border. -/
structure Return (w : Theater) (j : Job) (special : Prop) (p : Hy (Duo Fabric)) (v : Hy ℂ)
    (u τ : Hy (Duo Fabric)) (q : Hy ℂ) (Z : Hy (Multi UnitID Density)) : Prop where
  wide : Wide w (.reply j) u
  tape : Tape w (.reply j) τ
  negl : Faint w (.reply j) τ
  size : ‖q‖ ≲[w.scale.sub] 1
  inactive : Ev (¬j.band.active → q = 0)
  test : special → Ev (q = j.defect)
  obs : Ev (∀ b, w.site.listen j.side j.band (u b) = (Replay.probe b * v).re)
  repeats : Ev (Repeats w.site j.side j.z Z)
  exterior : Ev (∀ b, Dust w.site j.side b Z
    (w.site.Lin (u b) 0 (τ b) - p b - w.site.post j.side j.z j.band q b))

/-- Phase change matches the reading of the returned wave. -/
def Pays (w : Theater) (j : Job) (init : Hy (Multi UnitID PhaseFn))
    (u : Hy (Duo Fabric)) (ψ : Hy (Multi UnitID PhaseFn)) : Prop :=
  ∀ k, Active w j k → Ev (∀ l, (w.site.inlet k.idx).size l < 4 →
    w.site.way.ζ k.idx * (ψ k.val - init k.val) ((w.site.inlet k.idx).seam .back l) =
    w.site.way.read k.idx (w.site.ch j.side (u k.bit)) (w.site.way.relabel k.idx l)
      (w.site.way.kick j.side k.idx) (w.site.way.seam k.idx .back))

/-- Delivery to the interior, including a pole that can stay opaque
to the exterior. -/
def delivery (s : Site) (u : Duo Fabric) (pole : Multi UnitID MeanFn)
    (Z : Multi UnitID Density) (ψ : Multi UnitID PhaseFn) : Multi UnitID Delivery :=
  fun k => ⟨s.way.liftU k.1 (u k.2), pole k, Z k, ψ k⟩

/-- Exterior offers an exchange: a request, and a promise achieving
the delivery postcondition upon return. -/
def exchange (w : Theater) (j : Job) (special : Prop) : Exchange UnitID :=
  fun T f post =>
    ∃ (p : Hy (Duo Fabric)) (init : Hy (Multi UnitID PhaseFn)) (v : Hy ℂ),
      Request w j special T f p init v ∧
      ∀ (u τ : Hy (Duo Fabric)) (q : Hy ℂ) (Z : Hy (Multi UnitID Density)),
        Return w j special p v u τ q Z →
        ∃ ψ : Hy (Multi UnitID PhaseFn), Pays w j init u ψ ∧
          ∀ pole : Hy (Multi UnitID MeanFn), post (delivery w.site u pole Z ψ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
