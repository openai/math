module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster

/-!
# Requirements of bus and sender programs

The whole plant is run on *any* certified program extending the
particular subprogram. Thus the contracts can use the actual supply
and run estimates on larger domains. Test inputs are in LF coordinates
(without the conversion to a full field).

Cell residues are low fields computed in place (`Run.residue`, real).
The tests here let us paste these to recover a prescribed emission
up to high precision (MachineSharp).

The other bus test (feedback law) uses a quieter LF input globally.
Locality will be used to deduce the law on the actual field.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Sizes in the sharp tests. Includes `PlantOK`. -/
structure PlantSharp (x : ℝ) (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) : Prop extends
    PlantOK x W f d where
  closing : Closing x
  sup : LFGood x (0.9*b) f
  band : lfView.Band root x (0.11*b) f
  paid : Cuts.Paid x (uBudget-10^7) d

/-- Bus programming contract for requested R (reply rule). Small residue
in bus zone; plant reply accurate in Bus price when LF quieter. -/
structure BusProgram (R : ℋ Bus.Reply) (w : ℋ Witness) : Prop where
  cert : Cert busLayout w

  residue {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts} :
    Stores W busLayout w → PlantSharp x W f d →
    ∀ c : ℋ Cell, Ev c.Ok → Ev (c.zone = .bus) →
    (Cell.view c).Low root (-6*theta) ((plantRun W f d).residue c)

  feedback {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts} :
    Stores W busLayout w → PlantSharp x W f d →
    lfView.Band root x (-(uBudget-10^6)) f →
    lfView.Band root 0 (-(uBudget-10^6)) (fun y => (f y).2) →
    Cuts.Paid x (uBudget+10^5) ((plantRun W f d).reply - returnTpl R d (Machine.readings f))

/-- Ideal emission from sender k's spots at their print interaction. -/
def cellTarget [Cur] (α : Album) (v : Fifth.Low) (k : Bool) (c : Cell) : ER.TenF :=
  if c = .print k c.ep
  then rasterAt (α.filter (fun spot => spot.loom.sender = k)) v c.ep
  else 0

/-- Sender programming contract for requested α (radiation). Residue
accuracy when f admits a smoother approximation l. -/
structure SenderProgram (α : ℋ Album) (w : ℋ Witness) : Prop where
  cert : Cert senderLayout w

  residue {x : ℝ} {W : ℋ Witness} {f l : ℋ LF} {d : ℋ Cuts} :
    Stores W senderLayout w → PlantSharp x W f d →
    LFGood z b l →
    lfView.Bd (-(0.45 * s * z)) (f - l) →
    ∀ (k : Bool) (c : ℋ Cell), Ev c.Ok → Ev (c.zone = .send k) →
    (Cell.view c).Low root (-6*theta)
      ((plantRun W f d).residue c - cellTarget α (l, d.lowDrive) k c)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
