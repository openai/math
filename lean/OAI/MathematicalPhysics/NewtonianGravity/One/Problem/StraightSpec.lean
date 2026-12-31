module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Screen
public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Reach

/-!
# Prediction and straight crossing: specifications

## Prediction of layout references

Once we know the discrete basic inputs and masses etc. (see `Seen`), we
can cheaply evaluate all layout references. This is *without* knowing
the value of the dither.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Filter
open NC (Late Cheap Free)

variable {P : Problem} {α : Type}

structure Readable (S : Late P.Outer α) (q : α → P.Query) : Prop where
  site : Free S fun i => (q i).site
  leg : Free S fun i => (q i).leg
  gain : Cheap S fun i => (q i).gain
  y : Cheap S fun i => (q i).y
  time : Cheap S fun i => (q i).time
  ω : Cheap S fun i => (q i).ω
  vel (s : Side) : Cheap S fun i => (q i).vel s
  ownTime (s : Side) : Cheap S fun i => (q i).ownTime s
  ownWind (s : Side) : Cheap S fun i => (q i).ownWind s

def Legible (P : Problem) : Prop :=
  ∀ ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄,
    Seen S q → Readable S q

/-!
## Straight transfers

* Zero-level across-leg map in coordinates, near any group reference:
  tame with exact action on the quotient and with Jacobian identity at center.
* Linear quotient transfer `q.M` for each leg, moderately invertible.
* Forward reachability of shape tangents in this linear system on a window
  of fixed length.
-/

set_option maxSynthPendingDepth 3

local notation "X" => Shape P.D.p P.D.d
local notation "G" => Gr P.D.d

/-- Exact straight transfer near a group reference. -/
structure Crosses (l : Filter α) (q : α → P.Query) (g : α → G) : Prop where
  tame (k : ℕ) : Tame k l (fun i => (q i).a) (fun i => (q i).crossCenter (g i))
    (fun i => (q i).cross)
  center : ∀ᶠ i in l, (q i).cross ((q i).crossCenter (g i)) = (g i, 0)
  det : ∀ᶠ i in l,
    (fderiv ℝ (fun z => (q i).cross (z, (g i).zeta * (q i).ω)) (g i, 0)).det = (q i).M.det
  quotient {x : α → (G × X) × ℝ} :
    Tiny l (fun i => (q i).a) (fun i => x i - (q i).crossCenter (g i)) →
    ∀ᶠ i in l, (q i).fiberProj ((q i).cross (x i), (x i).2) =
      (q i).fiberMove ((q i).fiberProj (x i))

variable (P)

/-- The linear transfer interface. -/
structure Straight : Prop where
  crosses {β : Type} {l : Filter β} {q : β → P.Query} {g : β → G} :
    Tendsto q l P.queries → (∀ᶠ i in l, g i ∈ Gr.box P.D.d) → Crosses l q g
  fiber (k : ℕ) : Tame k P.queries Query.a (fun _ => 0) Query.fiberMove
  zero : ∀ᶠ q in P.queries, q.fiberMove 0 = 0
  iso : ModIso P.queries Query.a Query.M
  reach : ∃ B : P.Query → ℝ,
    Moderate P.queries Query.a B ∧
    ∀ᶠ q in P.queries, 1 ≤ B q ∧ Link.Reach (B q) (2 * P.period) (fun i => (q.shift i).M)
  cheap {β : Type} {S : Late P.Outer β} {q : β → P.Query} :
    Seen S q → Cheap S (fun i => (q i).M)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
