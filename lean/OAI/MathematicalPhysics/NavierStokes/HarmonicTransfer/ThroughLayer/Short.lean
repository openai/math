module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Note
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.SheetCirculation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Scroll
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# In and out of short histories

Rail I/O for the short-stage construction (Paper II A16): handoff from
the long flight, and the returned physical fields with rates and analytic
dependence. See also:

* `ShortMid`: in the middle one reads velocities etc. from the cylinder;
* `ShortWorld`: vacuum, seam with flight and regular jet.

The seed includes an overlap of the long flight with the focusing
solver; the returned fields run through focusing and emission. This
is I/O for auxiliary evolutions *without* the impulse on the rail.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField FiberEquations ChamberSolution
open scoped FastPack FastEnds

variable [Scale]

/-! ## Handoff from long flight -/

section
variable [Params] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

/-- String tension weight for the short stages. -/
def cord (σ : 𝓡) : Cord := stringFld qBand σ

theorem cord_scale (σ : 𝓡) : cord σ = σ • cord 1 := by
  funext b i
  exact stringFld_scale _ σ b i

theorem cord_apply (σ b i) {q} (hq : q ∈ qBand.dom) :
    cord σ b i q = (string σ b i q : 𝓒) :=
  stringFld_apply σ b i hq

theorem cord_valid [FarApart] {σ} (hσ : ‖σ‖ ≤ Slot.sigLoose) :
    (cord σ).Valid where
  real b i := stringFld_real _ σ b i
  small b i := (stringFld_norm _ σ b i).trans ((price_small hσ).trans (by tfast))
end

variable [Capacity]

/-- Incoming seed, packed as a function of all Note inputs. -/
class Seed where
  seed : Note → SeedPair

export Seed (seed)

namespace Seed
open Segment
variable [Params] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [EmissionCurve] [Seed]

/-- Seed fields: local laws, stringent far rates, and analytic dependence. -/
class Law : Prop where
  good : ∀ n ∈ noteSet, (seed n).Good (cord n.stress)
  rig : RigOn seed noteSet
  k : ∀ n ∈ noteSet, ∀ b i x, x ∈ pre.flimsy.qSlab.dom → Keep x.1.1.1.1 →
    0 < cre ((seed n).story.thread.k b i x)

export Law (good rig k)
end Seed

/-! ## Returned short histories -/

/-- Physical fields after through-field feedback.

Includes some redundant data: e.g., we carry the cord (the `wire`) so
one can use the scroll without elaborating its construction or hypotheses.
-/
class Short where
  book (s : Segment) : Request → s.Tale
  /-- Height at the two rims, with strong width. -/
  rim (s : Segment) : Request → Side → TrigonometricField s.skin
  wire : Request → Cord
  /-- Air on the collar, total. -/
  air (s : Segment) : Request → s.Atmosphere
  /-- Jump of change. -/
  jump (s : Segment) : Request → TrigonometricField s.skin × TrigonometricField s.skin

variable [Short]

namespace Short

abbrev scroll (s : Segment) (r : Request) : Scroll s.flimsy :=
  (book s r, s.weight (wire r), fun i => s.weakenAir (air s r i))

variable [Params] [EmissionCurve] [Skyline] [Layout]

/-- Additional properties at a request. -/
structure Good (r : Request) (s : Segment) : Prop where
  sound : (scroll s r).Sound r.stress
  slim : (scroll s r).Slim
  valid : (wire r).Valid
  height : ‖(book s r).film.h‖ ≤ Real.exp (-0.20)
  narrow (i) : ‖rim s r i‖ ≤ Real.exp (-0.20)
  height_eq (i) : s.weaken (rim s r i) = ((book s r).rim i).h
  wire_jet (b i q) (hq : q ∈ qBand.dom) :
    JetBound {d | ‖d‖ ≤ 1} (wire r b i) q (scalePowerNorm (-1))
  breeze (i) : ‖air s r i‖ ≤ scalePowerNorm 1
  wind (i) : ‖(air s r i).v‖ ≤ scalePowerNorm 0.001
  blank : ∀ x ∈ s.overlap, (jump s r).1 x = 0 ∧ (jump s r).2 x = 0
  ends : ∃ tale, s.EndBounds tale ∧ s.Seq (s.zone Ends) (book s r) tale

end Short

variable [Params] [EmissionCurve]

/-- Flow control through the short stage (for the full segment). -/
class ShortFerries : Prop where
  ferries {r : Request} (hr : r.OK) :
    (Short.scroll .full r).Ferries Segment.full.tile.dom

variable [Skyline] [Layout]
open Short

class ShortOK : Prop where
  good : ∀ r ∈ requestSet, ∀ s, Good r s
  atmosphere : ∀ r ∈ requestSet, AtmosphereOK (fun s => air s r)
  story (s) : RigOn (book s) requestSet
  rim (s) : RigOn (Short.rim s) requestSet
  wire : RigOn Short.wire requestSet
  air (s) : RigOn (Short.air s) requestSet
  jump (s) : RigOn (Short.jump s) requestSet

variable [ShortOK] {r : Request}

theorem Request.OK.good (hr : r.OK) (s) : Good r s := ShortOK.good _ hr s

theorem Request.OK.atmosphere (hr : r.OK) : AtmosphereOK (fun s => air s r) :=
  ShortOK.atmosphere _ hr

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
