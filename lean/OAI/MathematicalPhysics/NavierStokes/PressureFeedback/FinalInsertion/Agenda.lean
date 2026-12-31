module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.WaveStackInsertion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Room
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeHarmonicGrading
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Resort
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry

/-!
# Through both K runs

In dark mode (`true`) there will be no seed; we can test the
unseeded solve with auxiliary probe independence, used in recovering
better time rates early on. Charges in the pantry are flat in depth,
unlike in the earlier E solve.

API entry:
* `pantry`, `stock`, `root`.
* `Opened`: independent of gates, for scripts prior to aperture selection.
* `Tuned`: with gates.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params]

open DifferentialLayer SymbolAlgebra MovingDomain
open scoped Matrix Matrix.Norms.Elementwise

variable [InsertionBounds] [Room]

def pantry (dark : Bool) :=
  Room.world.pantry (desk dark).eraLedger (desk dark).stars InsertionBounds.base.pier
    (Room.world.Safe 18) (fun _ => 0) 0

/-- Flat stock with tame probe harmonics. -/
def stock (dark : Bool) := (pantry dark).stock

/-- Frozen solver anchor. The zero reflects choice of relative frame. -/
def root : DifferentialLayer.Defo Room.world.Sym :=
  (Room.world.writeM (fun p => MovingDomain.frame InsertionBounds.base.Y (p.1, p.2.1)), 0)

/-- Stage-independent anchor. -/
class Opened : Prop where
  climate (d) : (desk d).Climate
  arena (d) : Motor.Arena (desk d) (pantry d)
  dry : ∀ q ∈ Room.world.U ×ˢ Room.world.W,
    MovingDomain.curlY InsertionBounds.base.Y (MovingDomain.dot InsertionBounds.base.Y) q = 0
  root_eq : ∀ p ∈ Room.world.S, A.mat (Room.world.here p) root.1 =
    MovingDomain.frame InsertionBounds.base.Y (p.1, p.2.1)
  root_fee (d) : (stock d).F.B root (p.B 812)
  terms_ok : terms.OK

namespace Opened

variable [h : Opened]
include h

lemma patch (d) : (pantry d).Patch (desk d).eraLedger (desk d).stars :=
  (arena d).patch

lemma pantry_ok (d) : (pantry d).OK := (patch d).ok

lemma ok : Room.world.OK :=
  (patch true).theater.world

end Opened

variable [Stage] [Gates]

/-- Pitch guarantees through both solves. -/
class Tuned : Prop where
  heading (d) : (flag d).Heading (pantry d)
  wide (d) : (flag d).Wide (pantry d) InsertionBounds.base.pier
  both (d) : Motor.Matches (desk d) (score d) (pantry d)
  cost (d i) : (score d).Cost i (p.B 805) (target i.castSucc)
  cell (d i) {r} : p.B 805 ≤ r →
    CellLaw (stock d) ((score d).cell i) r (target i.castSucc)
  setup (d) : Setup (score d).stack (stock d) terms
  root_loc (d) : DifferentialLayer.DPred ((score d).stack.pref 0) root

lemma Tuned.ok [Tuned] (d) : (score d).OK := (Tuned.both d).score

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
