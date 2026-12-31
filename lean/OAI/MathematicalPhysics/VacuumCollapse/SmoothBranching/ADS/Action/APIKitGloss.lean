module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStageCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Two-sided principal symbols for the wave reduction

The rough operators displayed together with completions smooth
across the wall. Principal symbols are those of `KitSym` evaluated
at the split solder. Compare ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM

/-! ### Symbol notation -/

variable {I J : Type}

def emptySym (a : ASym I J) : FSym I J :=
  fun p => a p.2 1

def splitSym [StagePt] (a : ASym I J) (b : Bool) : FSym I J :=
  fun p => a p.2 (splitSolder b p)

def subSym [StagePt] (a : ASym I J) (b : Bool) : FSym I J :=
  splitSym a b - emptySym a

/-- A `Sewn` operator with symbols specified on its completions. -/
structure Glazed [HPeriod] [Fintype I] [Fintype J]
    (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane)
    (k : ℕ) (X : Hy (COp I J)) (Y : Hy (Bool → COp I J))
    (a : Hy (Bool → FSym I J)) : Prop extends Sewn b A m i j k X Y where
  principal (s : Bool) : Principal b A m (Y s) (a s)

/-! ### Completion data -/

class GlossPt where
  sideK : Bool → COp Ix.State Ix.State
  sideU : Bool → COp WaveIx Ix.State
  sideV : Bool → COp WaveIx Ix.State
  sideE : Bool → COp Ix.State Ix.State
  sideB : Bool → COp WaveIx WaveIx
  sideWide : Bool → COp WaveIx WaveIx

export GlossPt (sideK sideU sideV sideE sideB sideWide)

def sidePi [Period] [GlossPt] (s : Bool) := opD - sideWide s + sideB s

class Gloss where
  pt [UIdx] : GlossPt

attribute [instance_reducible, instance] Gloss.pt

/-! ### Symbol properties -/

variable [Request] [Design] [Scene] [Stage]

class KitGloss [KitSym] [Kit] [Gloss] : Prop where
  k : Glazed .base 1 0 .T .T 2 opK sideK (splitSym symK)
  u : Glazed .base 1 0.5 .F .T 2 injectU sideU (splitSym symU)
  v : Glazed .base 1 (-0.5) .F .T 2 injectV sideV (splitSym symV)
  e : Glazed .base 1 0 .T .T 2 regularE sideE (splitSym symE)
  pi : Glazed .base 1 1 .F .F 2 opPi sidePi (splitSym symPi)
  pi_sub : Glazed .base kitSize 1 .F .F 2 (opPi - opD) (fun s => sidePi s - opD) (subSym symPi)
  wide : Glazed .base kitSize 1 .F .F 2 wideShift sideWide (-subSym symPi)
  b : Sewn .base kitSize 0 .F .F 1 opB sideB

class VacGloss [KitSym] [RawKit] [Vac] : Prop where
  k : Principal .base 1 0 opEmpty (emptySym symK)
  u : Principal .base 1 0.5 freeU (emptySym symU)
  v : Principal .base 1 (-0.5) freeV (emptySym symV)
  e : Principal .base 1 0 freeE (emptySym symE)

class GlossChange [KitSym] [RawKit] [Vac] [Kit] [Gloss] : Prop where
  k : Glazed .base kitSize 0 .T .T 2 (opK - opEmpty) (fun s => sideK s - opEmpty) (subSym symK)
  u : Glazed .base kitSize 0.5 .F .T 2 (injectU - freeU) (fun s => sideU s - freeU) (subSym symU)
  v : Glazed .base kitSize (-0.5) .F .T 2 (injectV - freeV) (fun s => sideV s - freeV) (subSym symV)
  e : Glazed .base kitSize 0 .T .T 2 (regularE - freeE) (fun s => sideE s - freeE) (subSym symE)

class ExtractionGloss [KitSym] [RawKit] : Prop where
  phase : Principal .base 1 0 projectPhase (emptySym symPhase0)
  conn : Principal .base 1 (-1) projectConn (emptySym symConn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
