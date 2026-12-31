module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity


open OAI.Analysis.AsymptoticField AnalyticDisc
open SmoothRepresentative
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Motor

open Analysis.AsymptoticField MovingDomain Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3
local notation "Ten" => ST → AsymptoticMatrix3

/-! ## Relabeling -/

/-- Solve for a relabeling `Q` with displacement `F Q`, by Picard
iteration from identity. -/
def solveShift (F : Vec → Vec) : Vec :=
  Prod.snd + fun p => limUnder atTop fun n : ℕ => (fun q => F (Prod.snd + q))^[n] 0 p

def driftStep (a : 𝓡) (Z Q : Vec) (p : ST) : AsymptoticVector3 :=
  intervalIntegral a p.1 fun t => Z (MovingDomain.along Q (t, p.2))

/-- Flow driven by `Z`. Canonical, independent of domain and rates. -/
def drift (a : 𝓡) (Z : Vec) : Vec :=
  solveShift (driftStep a Z)

/-- Invert by correction for the forward displacement. -/
def backStep (Q P : Vec) : Vec :=
  -((Q - Prod.snd : Vec) ∘ MovingDomain.along P)

/-- Inverse flow. -/
def back (a : 𝓡) (Z : Vec) : Vec :=
  solveShift (backStep (drift a Z))

section Drift

variable (L : MovingDomain.Ledger AsymptoticVector3) (a : 𝓡)

/-- Hypotheses to flow through at most one jump of spatial widths. -/
structure Wind (Z : Vec) (r : ℝ) : Prop where
  epoch : ∃ t stars, Epoch L a t stars ∧ ∀ s ∈ stars, Lit s Z
  op : OpenRep L.dom
  short : ∀ t ∈ L.clock.dom, ‖t - a‖ ≤ 1
  small : MovingDomain.LineExtensionBound L (fun p => L.cap a (Z p)) r
  lt : r < 1

/-- Conditions to propagate an additional sky test (including one
extending beyond cap widths). -/
structure Above (s : Sky AsymptoticVector3) : Prop where
  dom : s.dom = (L.slice a).dom
  period : s.color.period ⊆ L.clock.dom
  launch : s.color.launch = a
  stable : s.Stable

/-- Launch-cap displacement. -/
def Near (Q : Vec) (r : ℝ) : Prop :=
  MovingDomain.LineExtensionBound L (fun p => L.cap a (Q p - p.2)) r

/-- Consequences of `Wind`. -/
structure Drifts (Z : Vec) (r : ℝ) : Prop where
  Q : MovingDomain.Travel L.dom (drift a Z)
  P : MovingDomain.Travel L.dom (back a Z)
  near : Near L a (drift a Z) r
  nearBack : Near L a (back a Z) r
  maps : MapsTo (MovingDomain.along (drift a Z)) L.dom L.dom
  mapsBack : MapsTo (MovingDomain.along (back a Z)) L.dom L.dom
  leftInv : ∀ p ∈ L.dom, back a Z (MovingDomain.along (drift a Z) p) = p.2
  rightInv : ∀ p ∈ L.dom, drift a Z (MovingDomain.along (back a Z) p) = p.2
  dot : EqOn (MovingDomain.dot (drift a Z)) (Z ∘ MovingDomain.along (drift a Z)) L.dom
  start : ∀ x ∈ MovingDomain.fibre L.dom a, drift a Z (a, x) = x
  lit {s} : Above L a s → Lit s Z → Lit s (drift a Z) ∧ Lit s (back a Z)
  /-- Stronger componentwise prices. -/
  finer {M : AsymptoticVector3 → AsymptoticVector3} {b : ℝ} :
    IsLinearMap 𝓡 M → MovingDomain.LineExtensionBound L (M ∘ Z) b →
    MovingDomain.LineExtensionBound L (fun p => M (drift a Z p - p.2)) b ∧
      MovingDomain.LineExtensionBound L (fun p => M (back a Z p - p.2)) b
  /-- Congruence; in particular, restriction. -/
  congr {Z'} : EqOn Z' Z L.dom →
    EqOn (drift a Z') (drift a Z) L.dom ∧ EqOn (back a Z') (back a Z) L.dom

end Drift

/-! ## Change of velocity -/

def wind (Y v : Vec) (p : ST) : AsymptoticVector3 :=
  (MovingDomain.frame Y p)⁻¹ *ᵥ v p

/-- New motion with Eulerian velocity change `v`. -/
def sail (a : 𝓡) (Y v : Vec) : Vec :=
  Y ∘ MovingDomain.along (drift a (wind Y v))

/-- Nonlinear charge for the velocity change. -/
def vortex (Y v : Vec) (p : ST) : AsymptoticVector3 :=
  v p ⨯₃ MovingDomain.curlY Y v p

section

variable (a : 𝓡) (Y v : Vec)

/-- Preserve the vorticity support marker. -/
structure Holds (K : Set ST) : Prop where
  there : MapsTo (MovingDomain.along (drift a (wind Y v))) K K
  here : MapsTo (MovingDomain.along (back a (wind Y v))) K K

/-- Formulas and dynamic equivalence. Incidents `H h` as physical fields
(no regularity assumptions; only their composites matter). `K ⊆ S`
enters via Current. -/
structure Sails (S : Set ST) : Prop where
  dot : EqOn (MovingDomain.dot (sail a Y v))
    ((MovingDomain.dot Y + v) ∘ MovingDomain.along (drift a (wind Y v))) S
  move : (∀ p ∈ S, MovingDomain.divY Y v p = 0) → MovingDomain.Move S (sail a Y v)
  start : EqOn (MovingDomain.freeze (sail a Y v) a) (MovingDomain.freeze Y a) (MovingDomain.fibre S a)
  image : MovingDomain.along (sail a Y v) '' S = MovingDomain.along Y '' S
  relabel : MovingDomain.Move S (sail a Y v) → MovingDomain.Move S (drift a (wind Y v))
  /-- Exterior Biot–Savart adds exactly. -/
  glow {K H h} : MovingDomain.Current S K Y (MovingDomain.dot Y) H → MovingDomain.Current S K Y v h →
    MovingDomain.glow S (sail a Y v) (MovingDomain.dot (sail a Y v)) =
      MovingDomain.glow S Y (MovingDomain.dot Y) + MovingDomain.glow S Y v
  /-- Equation and launch, both directions, for arbitrary forcing. -/
  iff {K H h m n f} :
    Holds a Y v K → MovingDomain.Euler S K Y (H ∘ MovingDomain.along Y) 0 →
      MovingDomain.Starts S Y (MovingDomain.dot Y) a m →
    RegularOn f S →
    ((MovingDomain.Delta S K Y v (h ∘ MovingDomain.along Y)
      (vortex Y v + f ∘ MovingDomain.along (back a (wind Y v))) ∧
      MovingDomain.Starts S Y v a n) ↔
    (MovingDomain.Euler S K (sail a Y v) ((H + h) ∘ MovingDomain.along (sail a Y v)) f ∧
      MovingDomain.Starts S (sail a Y v) (MovingDomain.dot (sail a Y v)) a (m + n)))
  /-- To interpret the stress charge. -/
  sdiv {σ : Ten} : RegularOn σ S →
    EqOn (MovingDomain.sdivY Y (σ ∘ MovingDomain.along (back a (wind Y v))))
      (MovingDomain.sdivY (sail a Y v) σ ∘ MovingDomain.along (back a (wind Y v))) S

end

/-! ## Analytic families -/

/-- Pointwise disc analyticity on a set. -/
def Pulse {I E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (S : Set I) (f : 𝓡 → I → E) : Prop :=
  ∀ i ∈ S, Disc (fun z => f z i)

/-- Pointwise derivative on the disc at zero. -/
def change {I E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : 𝓡 → I → E) (x : I) : E :=
  deriv (fun z => f z x) 0

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
