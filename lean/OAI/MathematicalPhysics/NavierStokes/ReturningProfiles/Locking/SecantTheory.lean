module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Engine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tie
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Bond

/-!
# The row comparison

The port test here uses primary inputs: deviations to the port
about its chair (with the IV port norm), and controls tested on
effective consumption. The comparison can be entirely in terms
of row sequences tied across each edge *over complete slot lives*.
We let the sequences start at index zero, and don't impose ties to
earlier slots. We can get improved port discrepancies after a delay
depending on the scale index but **not** on the sequences or on
the discrepancy length `σ`.

We also earn the slot secants for physical use, with third film
(potentially probing at larger amplitude to help with tiny errors)
across the entire slot. These are available for all slots but
the very first (we can refresh regularity in the incoming packet
using the comparison on the previous row).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.Calendar StableCascade.Mesh ReturningProfiles
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS

variable [Scale] [Params] [Width] [Calendar]
variable [Engine] [Almanac] [Markers] [Cinema]

/-- High controls. -/
def Hot {i} (x : Row i) : Prop :=
  ∀ a ≤ maxAge, ∀ j, CtrlHigh i a j (x.2 a j)

/-- Regularity boost on a single packet delivery. -/
class Boostable (i : ℕ) : Prop where
  movie (x y : Row i) :
    ‖x.1‖ ≤ Mesh.outer i → ‖y.1‖ ≤ Mesh.outer i →
    Hot x → Hot y → y.1.b = (Engine.give x).b →
    ∃ P : Sec, ∀ a ≤ maxAge, P.Movie i a (fun _ => Engine.movie y)

structure RowTest (i : ℕ) (σ : ℝ) (x y : Row i) : Prop where
  port : ‖x.1 - y.1‖ ≤ σ * (Mesh.outer i / 4)
  ctrl (a) : a ≤ maxAge → ∀ j, CtrlStep i a j σ (x.2 a j) (y.2 a j)

structure LinkedRows (i : ℕ) (x : ℕ → Row i) : Prop where
  norm (b) : ‖(x b).1‖ ≤ Mesh.outer i / 100
  tie (b) : (Engine.slot i).Tie (x b) (x (b+1))
  hot (b) : Hot (x b)

/-- Improvement and secant transfer. -/
class Propagate (i : ℕ) : Prop where
  start {x y} : LinkedRows i x → LinkedRows i y →
    ∀ b, RowTest i 1 (x b) (y b)
  bond {x y σ} : LinkedRows i x → LinkedRows i y →
    σ ∈ Set.Ioc (0 : ℝ) 1 → (∀ b, RowTest i σ (x b) (y b)) →
    ∀ b, 1 ≤ b → MovieBond i σ (Engine.movie (x b)) (Engine.movie (y b))
  improve {x y σ} : LinkedRows i x → LinkedRows i y →
    σ ∈ Set.Ioc (0 : ℝ) 1 → (∀ b, RowTest i σ (x b) (y b)) →
    ∀ b, i + maxAge + 1 ≤ b →
      ‖(x b).1 - (y b).1‖ ≤ σ/2 * (Mesh.outer i / 4)

class Secants : Prop where
  good : Ev i, Boostable i ∧ Propagate i

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
