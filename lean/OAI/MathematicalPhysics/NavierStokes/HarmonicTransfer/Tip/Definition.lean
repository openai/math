module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField Set

variable [Scale]

/-!
## Local transverse cancellation

For use at the stretched turns of Paper II (label A5.6). We package two orders
of transverse cancellation by testing on **all transverse curves** rather
than storing successive local primitives in leaf charts. Besides simplifying
transfers, this lets us handle the flux cancellation (A5.9) directly in
three Cartesian coordinates.

Measurements here are in *local units*, e.g. radial scale and gap as
horizontal and vertical units respectively; normal and transversality are
taken in those units.

All bounds are nonnegative-real bounds on the sharp norm (not logarithms).
-/

section
open Metric
open scoped Topology

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Ordinary derivative bounds through a fixed finite order (on open `U`). -/
structure Short (k : ℕ) (U : Set X) (f : X → Y) (A : ℝ) : Prop where
  isOpen : IsOpen U
  reg : RegularOn f U
  nonneg : 0 ≤ A
  bound {x : X} (hx : x ∈ U) (vs : List X) (hk : vs.length ≤ k)
    (hv : ∀ v ∈ vs, ‖v‖ ≤ 1) : ‖cds univ vs f x‖ ≤ A

namespace Weak

/-- A transverse curve of length `h` (sharp scale) on the unit time-ball. -/
structure Curve (n : AsymptoticVector 3) (γ : 𝓡 → AsymptoticVector 3) (h : ℝ) : Prop where
  pos : 0 < h
  small : h < 1
  maps : MapsTo γ (closedBall 0 1) (ball 0 1)
  reg : RegularOn γ (closedBall 0 1)
  speed : Short 2 (closedBall 0 1) (dirDerivWithin univ 1 γ) h
  transverse {t : 𝓡} (ht : t ∈ closedBall 0 1) : h ≤ ‖n ⬝ᵥ dirDerivWithin univ 1 γ t‖

/-- Test weight in a line integral. -/
structure Test (k : ℕ) (ψ : 𝓡 → 𝓡) (B : ℝ) : Prop
    extends Short k (closedBall 0 1) ψ B where
  left : ∀ᶠ t in 𝓝 0, ψ t = 0
  right : ∀ᶠ t in 𝓝 1, ψ t = 0

end Weak

/-- Two orders of cancellation along curves transverse to `n` (think: unit normal).
Curve speed bounded below by scale `h` through the fixed normal component.
The higher derivatives need not scale as powers of `h`. -/
structure Weak (n : AsymptoticVector 3) (f : AsymptoticVector 3 → Y) (A : ℝ) : Prop where
  reg : RegularOn f (ball 0 1)
  nonneg : 0 ≤ A
  test {γ : 𝓡 → AsymptoticVector 3} {h B : ℝ} {ψ : 𝓡 → 𝓡} (hγ : Weak.Curve n γ h)
    (hψ : Weak.Test 2 ψ B) :
    ‖intervalIntegral 0 1 (fun t => ψ t • f (γ t))‖ ≤ B * A / h ^ 2

end

/-!
## Symmetric seam data

Data passed between steps of stretching a turn. Vorticity (2-form) here is
specified by its coefficient multiplying the angular generator, hence
transfers with the Jacobian of the backward map (an equivariant change
of frame). The rest is tagged data, transferring as true scalars.
-/

/-- Tagged data carried as scalars. -/
abbrev Tag := AsymptoticVector3 × AsymptoticVector3

/-- Stress weight. -/
abbrev Tag.a (t : Tag) : 𝓡 := t.1 0

/-- Angular marker. -/
abbrev Tag.g (t : Tag) : 𝓡 := t.1 1

/-- Outer buffer. -/
abbrev Tag.A (t : Tag) : 𝓡 := t.1 2

/-- Position marker. -/
abbrev Tag.X (t : Tag) : AsymptoticVector3 := t.2

def Tag.act (g : O2) : Tag →L[𝓡] Tag :=
  ContinuousLinearMap.prodMap (.id ..) g.act

/-- Vorticity coefficient and tagged data. -/
abbrev Payload := 𝓡 × Tag

def Payload.act (g : O2) : Payload →L[𝓡] Payload :=
  ContinuousLinearMap.prodMap (.id ..) (Tag.act g)

/-- Seam data (in a chosen frame). -/
abbrev Data := AsymptoticVector3 → Payload

namespace Data

abbrev b (d : Data) (x : AsymptoticVector3) : 𝓡 := (d x).1
abbrev tag (d : Data) (x : AsymptoticVector3) : Tag := (d x).2

/-- Coordinate change using backward label map `g`. -/
def reset (d : Data) (g : AsymptoticVector3 → AsymptoticVector3) : Data :=
  fun x => ((jacobianWithin univ g x).det * d.b (g x), d.tag (g x))

variable [Params]

/-- Support, symmetry, conormal (`A`) and weak (`B`, on vorticity) bounds. -/
structure Fits (s : Shape) (A B : ℝ) (d : Data) : Prop where
  nonneg : 0 ≤ A
  weak_nonneg : 0 ≤ B
  reg : Regular d
  support : ∀ x, d x ≠ 0 → s.mark x
  equiv : ∀ (g : O2) x, d (g.act x) = Payload.act g (d x)
  co : ∀ x, s.mark x → s.Co x d A
  weak : ∀ x, s.mark x → ¬ s.cap x →
    Weak ((s.patch x).n 0) (fun v => d.b (pos x v)) B

/-- Base disk: for nominal transmission. Tight weak constraint. -/
abbrev Base (s : Shape) := Fits s (pe 1) (de (-1.99))

/-- Disk allowed for step corrections. A looser weak constraint but smaller amplitude. -/
abbrev Err (s : Shape) := Fits s (de (-0.25)) (de (-1.82))

/-- Estimates common to the base and error disks. -/
abbrev Total (s : Shape) := Fits s (pe 1) (de (-1.82))

/-- Data in the sum of the disks. -/
def Splits (s : Shape) (d : Data) : Prop :=
  ∃ main, Base s main ∧ Err s (d - main)

/-- Near-identity backward label map, in length units. -/
structure Close (s : Shape) (g : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular g
  mark : ∀ x, s.mark (g x) → s.mark x
  equiv : ∀ (o : O2) x, g (o.act x) = o.act (g x)
  jet : ∀ x, s.mark x → ∀ v, ‖v‖ < 1 →
    JetBound {w | ‖w‖ ≤ te (-0.5)} (fun w => coord x (g (pos x w)) - w) v (de (-1.6))

end Data

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
