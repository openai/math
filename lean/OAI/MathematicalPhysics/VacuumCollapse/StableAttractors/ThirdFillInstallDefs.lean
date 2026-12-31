module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Assembly -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs

/-!
# Tape data for the installed fields

We record one assembly for each propagation region, using
the interior (I) or exterior (X) album of cases. For both X regions
the tapes are identical, just read in the respective charts.
See `Equipment`, `Install` for properties and comparison.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open ER Cyl Ribbon

namespace Ep
open Fill.Dressing -- internal

/-- Master host used in the final exterior assembly. -/
def xLoom [Epoch] : ℋ Loom := /-impl-/
  wall.loom pilot

/-- Ribbon fields for this assembly. -/
def xFields [Epoch] : ℋ (Kit.Lens → Fields) := /-impl-/
  leaf pilot

end Ep

namespace Region
open Ep

@[expose] section

variable [Epoch]

section
variable [Cur]

def roster : Region → Album Kit.Lens
  | .interior => album
  | _ => xAlbum

def path : Region → Kit.Lens → Rail
  | .interior => rail
  | _ => xRail

def loom : Region → Loom
  | .interior => uLoomOn tuned
  | _ => xLoom

def fields : Region → Kit.Lens → Fields
  | .interior => uFieldsOn tuned
  | _ => xFields

/-- Tapes for this region. Same initial seeds (and incoming
prescriptions) throughout interior and both X regions. -/
def tapes (R : Region) (i : Kit.Lens) : Tube :=
  (R.path i).build R.loom (uSeedOn tuned i)

/-- Master wave assembly (phase origin fixed). -/
def played (R : Region) : TenF :=
  R.roster.waves R.tapes R.fields 0

end

def reed (R : Region) : Reed 0 where
  L _ := R.loom
  p := 0
  R := match R with
    | .interior => RI
    | _ => H.val ^ hostX
  pc := 1

def test (R : Region) (i : ℋ Kit.Lens) : Test (Fin 0) :=
  R.reed.test (R.path i)
end

@[expose] section

def master : Region → X 4 → X 4
  | .exterior => cross .outer
  | _ => id

def projects : Region → X 4 → Prop
  | .exterior, x => 0 < rad x ∧ rad x < 1.5
  | _, _ => True

/-- Read tensor from master chart; the zero extension will not
matter near tapes. -/
def bring : Region → TenF → TenF
  | .exterior, g => fun x =>
      if 0 < rad x ∧ rad x < 1.5 then pullTen (cross .outer) g x else 0
  | _, g => g

variable [Epoch] [Cur]

/-- Assembly pulled to the appropriate chart. -/
def playback (R : Region) : TenF :=
  R.bring R.played

/-- An assembled pocket covers this point. -/
def seen (R : Region) : Set (X 4) :=
  {x | R.projects x ∧ R.master x ∈ R.roster.zone R.tapes}

end
end Region

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
