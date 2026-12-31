module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic

/-!
# Visiting a winding

Vocabulary for reading off a configuration in tail evaluation.

* `Visit`: depth, angles, clock at a point of the winding schedule.
  The angles are inherited from the spot address, possibly twisted.
* `Backdrop`: the one-step physical motion, in workspace units.
  `Visit.Sighting` records the angles of a visit relative to an address;
  `Backdrop.sight` gives the physical configuration itself up to rigid
  positioning of the whole pair of rooms, using the fold at that address.
* `Mask`: suppress certain levels in memory when doing synthetic evaluation.
* `Hole`: missing range of levels of varying length, to compare synthetic runs.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField

abbrev Mask := Hyper (ℕ → Bool)

/-- Coil motion parameters for a fixed instant. -/
structure Visit [Scale] where
  /-- Number of already completed descents. -/
  depth : Hyper ℕ
  /-- Absolute phase offset at each level (ancestors and current). -/
  angle : Hyper ℕ → 𝓡
  /-- Time within the current descent. -/
  time : 𝓡

/-- The empty mask suppresses nothing. -/
def Mask.clear : Mask := Hyper.std fun _ => false

def _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Hyper.hides
    (μ : Mask) (i : Hyper ℕ) : Prop :=
  μ i = Hyper.std true

namespace Visit

variable [Scale]

/-- Near-internal dependence (including jointly NI angles). -/
structure Family {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀]
    (v : ι → Visit) (S : Set ι) : Prop where
  depth : NearlyInternalOn (fun x => (v x).depth) S
  angle : NearlyInternalOn (fun (x, t) => (v x).angle t) (S ×ˢ Set.univ)
  time : NearlyInternalOn (fun x => (v x).time) S

@[simps] def turn (v : Visit) (δ : Hyper ℕ → 𝓡) : Visit :=
  { v with angle := fun i => v.angle i + δ i }

/-- Interchangeable in computing scenes. -/
structure Same (μ : Mask) (v w : Visit) : Prop where
  depth : v.depth = w.depth
  time : v.time = w.time
  angle : ∀ t ≤ v.depth, (t = v.depth ∨ ¬ (Asymptotic.Hyper.hides μ) t) →
    v.angle t - w.angle t ∈ cInt

end Visit

/-! ### Physical interpretation -/

section

open Asymptotic.Wind Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- One-step placement of each room at each time. -/
structure Backdrop where
  ψ : Bool → 𝓡 → AsymptoticVector3 → AsymptoticVector3
  width : ℝ

namespace Backdrop
variable (b : Backdrop)

/-- Placement is analytic (on discs, through time as well, with time width
normalized ≤ 1); and, on the strip modulo the vertical period, injective
and volume-preserving. -/
structure Good : Prop where
  pos : 0 < b.width
  le : b.width ≤ 1
  periodic (i t) : Repeats (b.ψ i t)
  ni (i) : NearlyInternal (Function.uncurry (b.ψ i))
  disc (i) : DiscMap 𝓡 univ {v | ‖v.1‖ ≤ b.width ∧ ‖v.2‖ ≤ 1}
    (Function.uncurry (b.ψ i)) 1
  inj ⦃i j t p q⦄ : p ∈ strip 1 → q ∈ strip 1 → b.ψ i t p = b.ψ j t q →
    i = j ∧ Same p q
  det (i t) ⦃p⦄ : p ∈ strip 1 → (jacobianWithin univ (b.ψ i t) p).det = 1

/-- Physical configuration, up to a rigid motion. Here `θ` is the phase of
the current step, and `l` holds the ancestor phases. -/
def Y (s : Single) (base : 𝓡) (l : Hyper (List Ang)) (θ t : 𝓡)
    (i : Bool) (p : AsymptoticVector3) :=
  (base * s.size l.length) • b.ψ i t (shift θ (s.fold l p))

end Backdrop

/-- Visit angles at an address, allowing a common root twist `δ`. -/
structure Visit.Sighting (v : Visit) (s : Single) (l : Hyper (List Ang))
    (θ δ : 𝓡) : Prop where
  depth : v.depth = l.length
  ancestors ⦃t⦄ : t < l.length →
    v.angle t - (Asymptotic.Hyper.colAng (l.get t) + s.len t * δ) ∈ cInt
  here : v.angle l.length - (θ + s.len l.length * δ) ∈ cInt

/-- Backdrop configuration with a root twist. -/
def Backdrop.sight (b : Backdrop) (s : Single) (base : 𝓡)
    (l : Hyper (List Ang)) (θ δ t : 𝓡) (i : Bool) (p : AsymptoticVector3) :=
  b.Y s base l θ t i (shift δ p)

end

/-! ### Skipping levels -/

/-- A varying gap in winding levels; we view it as inserted into a
gap-free run used as a template. -/
structure Hole (I : Type) where
  /-- First deep level, before expansion. -/
  s : Hyper ℕ
  pos : 0 < s
  gap : I → Hyper ℕ

namespace Hole

variable {I : Type} (h : Hole I)

def stop (i : I) := h.s + h.gap i

/-- Level after insertion (levels are lower endpoints of winding steps). -/
def ins (i : I) (t : Hyper ℕ) : Hyper ℕ :=
  ⌜if ↧t < ↧(h.s) then ↧t else ↧t + ↧(h.gap i)⌝

/-- Coherence of a family of masks (inserting the omitted range at s).
Only need suppression in the hole for events deep enough to have the hole
in their ancestry; this convention includes the useful all-shallow case.
Here `a` is the depth before insertion. -/
structure Masked (mask : I → Hyper (ℕ → Bool)) (a : Hyper ℕ) : Prop where
  gap : h.s ≤ a → ∀ (i : I) (t : Hyper ℕ), h.s ≤ t → t < h.stop i → mask i t = Hyper.std true
  ins (i j : I) (t : Hyper ℕ) : mask i (h.ins i t) = mask j (h.ins j t)

variable [Scale] {I₀ : ℕ → Type} [Model I I₀]

/-- Controlled deepening, with uniform sharp decay across the gap. -/
structure Valid (m : Hyper ℕ) : Prop where
  ni : NearlyInternal h.gap
  height : ∃ b : Hyper ℕ, (m.ipow b).Poly ∧ ∀ i, h.stop i ≤ b
  large : ∃ r : ℝ, 1 < r ∧ ∀ i, r ≤ ‖(m.ipow (h.gap i)).colNat‖

end Hole

end VorticityPreparation.LaunchDepth

/-! ### Tests: twisting a chunk of the memory -/

namespace VorticityPreparation.Asymptotic.Wind

open Classical in
/-- Phase shift at one level propagated to a range of deeper levels. -/
def Single.ripple [Scale] (s : Single) (l r : Hyper ℕ) (θ : 𝓡) (t : Hyper ℕ) : 𝓡 :=
  if l ≤ t ∧ t < r then s.len (t - l) * θ else 0

end VorticityPreparation.Asymptotic.Wind

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind

/-- Independent twists on the two sides of a gap. -/
def Hole.offset [Scale] {I : Type} (h : Hole I) (s : Single) (cap : Hyper ℕ)
    (i : I) (θ φ : 𝓡) (t : Hyper ℕ) : 𝓡 :=
  s.ripple 0 h.s θ t + s.ripple (h.stop i) cap φ t

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
