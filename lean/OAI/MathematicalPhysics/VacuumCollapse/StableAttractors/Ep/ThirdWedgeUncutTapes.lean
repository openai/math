module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPick

-- internal

/-!
# Uncut ribbon prescriptions

Packages the chosen ribbon data from `Pick` (the coupling trial fulfilled at
a slow solution). Same knob-indexed families as `Fields`, `Drafts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER Ribbon

variable [Epoch]

/-- Host and pose data used to build the ribbons. -/
@[expose]
def uLoomOn : ℋ (Knob → Loom) :=
  fun k =>
    { G := (uDraftOn k).lab
      a := baseLoom.a
      pose := fun t => (uframeOn k t).1 }

/-- Corridor seed (from the planner). -/
def uSeedOn : ℋ (Knob → Kit.Lens → Seed) := /-impl-/
  fun k => Studio.seed k (Studio.draft k)

/-- Incoming ribbon prescription. -/
def uIncOn : ℋ (Knob → Kit.Lens → Incoming) := /-impl-/
  fun k => Studio.inc k (Studio.draft k)

/-- Ribbon fields. -/
def uFieldsOn : ℋ (Knob → Kit.Lens → Fields) := /-impl-/
  fun k => Studio.fields k (Studio.draft k)

@[expose] section

def uTubeOn : ℋ (Knob → Kit.Lens → Tube) :=
  fun k i => (rail i).build (uLoomOn k) (uSeedOn k i)

/-- Assembled wave addition, lab. -/
def uWavesOn : ℋ (Knob → TenF) :=
  fun k => album.waves (uTubeOn k) (uFieldsOn k) 0

/-- Assembled noise contribution to acceleration, lab. -/
def uNoiseOn : ℋ (Knob → TenF) :=
  fun k => album.noise (uTubeOn k) (uFieldsOn k)

/-- Assembled at fixed knob. -/
def uReel (k : ℋ Knob) : Reel 0 where
  p := 0
  R := RI
  L _ _ := uLoomOn k
  pc := 1
  seed i _ := uSeedOn k i
  inc i _ := uIncOn k i
  Q i _ := uFieldsOn k i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
