module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorSpecialDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ingredients for the engine estimate

The engine estimate combines nominal inversion with EHits (interior
two-hit estimate). We collect a few groups of lemmas used for it here,
to separate the main accounting argument from more local analysis and
from details of the feedback law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER Fourth.WTest

variable [Epoch]

abbrev Ω := workV 20

/-- Low on clear interior spots centered away from bends. -/
def Still (f : ℋ TenF) : Prop :=
  ∀ x : ℋ (X 4), ClearIn x → ¬ NearAny bendRadius x → Amp x f

/-- A peeled field (in the engine it results from a large amplification). -/
def Peel (v : ℋ TenF) : Prop :=
  ∀ i, Peeled bendRadius (fun y => v y i)

/-- Saving criterion from EHits: support in the peel/clear region,
and no dangerous entry signal. -/
structure NoLaunch (f : ℋ TenF) : Prop where
  loc : Located (fun x => Clear x ∨ NearBend 1.025 bendRadius x) f
  quiet : ∀ i, NoEntry 1.04 (fun y => f y i)

/-- Peel tests for crosses. The second input may itself be rapid and
not peeled, but satisfying a local wave equation on the needed spots. -/
structure Hits : Prop where
  peel {v : ℋ TenF} : Peel v → NoLaunch v
  mixed {v : ℋ TenF} {u : ℋ XState} :
    Ω.Cap 1 v → Peel v → engineV.Cap 1 u → Still (varF u.h u.M) →
      NoLaunch (crossF (State.field v) u)
  twice {v : ℋ TenF} :
    Ω.Cap 1 v → Peel v → NoLaunch (crossF (State.field v) (State.field v))

  primary {f : ℋ TenF} : Primary bendRadius f → Still f
  split {c : ℝ} {f : ℋ TenF} :
    Ω.Band root 0.053 c f → NoLaunch f →
      ∃ g : ℋ TenF, Ω.Band root 0.053 c g ∧
        EntrySave 1.025 g ∧ EntrySave 1.04 (f - g)

/-- Slot sources and injections. They are invisible down to high
powers in value, and quiet for the local interference calculation. -/
structure SlotFacts : Prop where
  zero (c : ℝ) : Slot 0 c 0
  add {c : ℝ} {f g : ℋ TenF} : Slot 0 c f → Slot 0 c g → Slot 0 c (f + g)
  smul {c : ℝ} {r : ℋ ℝ} {f : ℋ TenF} : Slot 0 c f → K.Bd 0 r → Slot 0 c (r • f)
  band {c : ℝ} {f : ℋ TenF} :
    Slot 0 c f → Ω.Band root eps0 (c + 0.01) f
  bd {c : ℝ} {f : ℋ TenF} :
    Slot 0 c f → Ω.Bd (c - 10 * b) f
  still {c : ℝ} {f : ℋ TenF} :
    Slot 0 c f → Still f
  shot {c : ℝ} {u : ℋ XState} :
    engineV.Band root 1 c u → Slot 0 (c + 1) (Ep.shot u)

/-- Nonlinear part of the acceleration along a state. -/
def nonlinear [Cur] (u : XState) : TenF :=
  law.F (gStar + u.h) - law.F gStar - varF u.h u.M

/-- Satisfaction of the scale equation in powers. -/
def Balanced (u : ℋ XState) : Prop :=
  engineV.scale.Tiny (u.M - scaleCoeff u.h)

/-- Taylor remainder estimates and cleanliness criterion, at the
strength used in the engine. -/
structure Feedback : Prop where
  remainder {x : ℝ} {u : ℋ XState} :
    eps0 ≤ x → x ≤ 0.05 →
    engineV.Band root x (-1.69 * b) u → Balanced u →
    Ω.Band root x (-4 * b)
      (nonlinear u - (2 : ℝ)⁻¹ • crossF u u)
  clean {u : ℋ XState} :
    engineV.Band root 0.05 (-(uBudget - 0.061)) u → Balanced u →
    Ω.Bd (-1.97 * b) (varF u.h u.M) →
    Clean ((K.val ^ (uBudget - 0.061)) • u.h)

/-- Combined inputs to the accounting argument. -/
class Box : Prop where
  inv : EngineInverse respond
  special : Special
  cross : CrossRules engineV 1
  slot : SlotFacts
  hits : Hits
  feedback : Feedback
  reg : Ω.Reg 0
  work : W20Inside
  radius : Ev (0 < bendRadius)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Engine
