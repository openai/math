module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Regular action equation

Identification of the gradient in terms of the exterior residual,
localized using compact tiles. Compare ADS `xlocal`.

Inputs are perturbations (differences from the pump) on the
physical side. We work with smooth extensions and double
perturbations by reflection in forming action variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Micro Matrix CEFE MeasureTheory Set
open scoped ContDiff FastInstances FastInstances.Normed

/-- Perturbation fitted for insertion into the regular action. -/
structure Entry [Period] (u : ESU → Phase) : Prop where
  per : Per u
  smooth : Cm ESU ∞ u
  adm : ∀ p ∈ ESU.half, Admissible p (u p)
  wall : ∀ p : ESU, ESU.z p = 0 → Edge p (u p)

def entryData [Period] (u : ESU → Phase) : StateField :=
  Pack.cf Pack.state (doubleState (graph u))

def entryZ (u : ESU → Phase) :=
  Pack.enc Pack.phase ∘ doublePhase u

def entryHa [Primitive] (u : ESU → Phase) :=
  ha₁ (fun x => (doublePhase u x).a)

def entryR [Primitive] (u : ESU → Phase) (p : ESU) :=
  (doublePhase u p).c - hc₂ (doubledHigh u) p

section
variable [Period] [RawKit] [StagePt] [KitPt]

def entryForce (u : ESU → Phase) : StateField :=
  induced (entryZ u) (entryData u)

structure Assembled : Prop where
  background : Background pump
  k : opK = opEmpty + projectPhase† ⊚ (matrixOp baseMatrix ⊚ projectPhase)

structure OnPaper (u : ESU → Phase) : Prop where
  data_fits : Fits 1 (entryData u)
  force_fits : Fits 1 (entryForce u)
  phase : CRep (projectPhase (entryData u)) (entryZ u)
  data_wall : reflectState .wall (entryData u) = entryData u
  force_wall : reflectState .wall (entryForce u) = entryForce u
  data_bar : cbar (entryData u) = entryData u
  force_bar : cbar (entryForce u) = entryForce u
  var {w : StateField} (hw : Fits 1 w) : rawVar (entryForce u) (entryData u) w = 0

end

/-- Enlarged tile (input region for estimates allowing for memory). -/
def unroll [Period] (i : Pane) := Icc (mark i - 3) (mark i + 3)

class EulerAPI [Primitive] [RawKit] : Prop where
  onPaper [Period] [StagePt] [KitPt] (h : Assembled)
    {u} (hu : Entry u) : OnPaper u

  /-- For locally geometric phases in gauge, the action gradient
  is exactly the transfer of the residual difference. -/
  tile_eq [Period] [StagePt] [KitPt] (h : Assembled) (i : Pane)
    {u} (hu : Entry u)
    (hg : ∀ p ∈ iSlab (unroll i), (pump p + u p).Good p)
    (hA : ∀ p ∈ Slab (unroll i), ESU.z p ≠ 0 → entryHa u p = 0)
    (hR : ∀ p ∈ Slab (unroll i), ESU.z p ≠ 0 → entryR u p = 0)
    {r} (hp : Per r) (hm : MemLp r 2 cylVol)
    (hr : EqOn r (residual (pump + u) - residual pump) (iSlab (unroll i))) :
    tile i (entryForce u) = tile i (clipError r)

  /-- Quantitative variant for gauge and residual errors. -/
  tile_bound : ∃ C : ℝ, ∀ [Period] [StagePt] [KitPt],
    Assembled → ∀ (i : Pane) {u : ESU → Phase}, Entry u →
    (∀ p ∈ iSlab (unroll i), (pump p + u p).Good p) →
    ∀ {r : ESU → Res}, Per r → MemLp r 2 cylVol →
    wnorm 1 (tile i (entryForce u - clipError r)) ≤ C * (
      dNorm 2 (slabVol (unroll i)) (entryHa u) +
      dNorm 1 (slabVol (unroll i)) (entryR u) +
      lpNorm (residual (pump + u) - residual pump - r) 2 (iSlabVol (unroll i)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
