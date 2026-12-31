module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlay

/-!
# Equilibrium lattice solver contract

Reflecting proof; see `ADS`. `Vapor` supplies the
maps. Here is what we need of a solver. Key features:

* Strict site order, gaps on the spacing scale (including next to
  the light site).
* **Adjusted** site potentials uniformly bounded.
* Locality at zero forcing.
* Tiny forcings. Can be very nonuniform.
* Interior slowness propagated locally, without requiring slowness
  outside the window.

`VaporLaw` is an interface; see also `Vapor.Output`, `Vapor.Bounded`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Site distance, on the cycle. -/
def Site.steps (i j : Site) : K :=
  let a := |(i : K) - j|
  min a (Loom.N + 1 - a)

/-- Reflection about the primary. -/
def Site.flip (i : Site) : Site :=
  if i = 0 then i else Site.pick (Loom.N + 1 - i)

/-- Positions, with crude metric bounds. -/
structure Dial (q : Site → K) : Prop where
  lifts : Lifts q
  zero : q 0 = 0
  range (i : Site) : q i ∈ Set.Ico 0 K.pi
  inc : StrictMono q
  sin (i j : Site) :
    |K.sin (q i - q j)| ∈ Set.Icc (i.steps j / Loom.N / 20) (20 * (i.steps j / Loom.N))

namespace Vapor

abbrev light : K := K.real p₀

/-- Locality radius and accuracy. -/
abbrev radius : K := mon (-(0.22 * Jj))
abbrev saving : ℝ := 0.05 * Jj

/-- Allowed masses. -/
structure Weights (σ : Site → K) : Prop where
  lifts : Lifts σ
  ordinary (i : Site) : i ≠ 0 → |σ i - 1| ≤ light
  primary : |σ 0 - light| ≤ light / 2

/-- Allowed input; force on ordinary sites specified in units of
`gasSize`. Component zero of `f` does not specify any force. -/
structure Input (σ f : Site → K) : Prop where
  weights : Weights σ
  lifts : Lifts f
  price : Price 0 f

theorem Weights.input {σ : Site → K} (h : Weights σ) : Input σ 0 :=
  ⟨h, ⟨fun _ => 0, fun _ _ _ _ => .zero⟩, .zero⟩

variable [Vapor]

/-- Potential benchmark on an array of constant ordinary mass. -/
def flat (u : K) : K :=
  pot (fun i => if i = 0 then light else u) 0 (Site.pick (Loom.N / 2))

structure Output (σ f : Site → K) : Prop where
  dial : Dial (q σ f)
  gap_lifts : Lifts (gap σ f)
  pot_lifts : Lifts (pot σ f)
  gap_bound (i : Site) : gap σ f i ∈ Set.Icc (1/4) 2
  total : mass (gap σ f) = mass σ
  position (i : Site) :
    q σ f i = spacing σ * ∫ᶻ j, (if j < i then gap σ f j else 0) ∂siteZ
  force (i : Site) : i ≠ 0 →
    (∫ᶻ j, (let t := q σ f i - q σ f j; σ j * spacing σ * (K.cos t / K.sin t)) ∂siteZ)
    = gasSize * f i
  potential (i : Site) : pot σ f i =
    -(∫ᶻ j, σ j * K.log (2 * K.sin (q σ f i - q σ f j)) ∂siteZ)
    - σ i * K.log (2 * spacing σ) + adjust σ
  calm :
    Price (0.4 * Ar) (gap σ f - gap σ 0) ∧
    Price (0.4 * Ar) (pot σ f - pot σ 0) ∧
    Price (0.4 * Ar) (q σ f - q σ 0)

structure Bounded (C : K) : Prop where
  bound {σ f} : Input σ f → ∀ i, |pot σ f i| ≤ C
  lip {σ τ h} : Weights σ → Weights τ → (∀ j, |σ j - τ j| ≤ h) →
    ∀ i, |gap σ 0 i - gap τ 0 i| ≤ C*h ∧ |pot σ 0 i - pot τ 0 i| ≤ C*h

def Joint {P R : Type} [Reps P R] (U : Set P) (x : P → Site → K) : Prop :=
  LiftsOn (fun z : P × Site => x z.1 z.2) {z | z.1 ∈ U}

end Vapor

open Vapor

class VaporLaw [Vapor] : Prop where
  output {σ f} : Input σ f → Output σ f
  bounded : ∃ C : ℝ, 0 < C ∧ Bounded (K.real C)
  flip {σ} : Weights σ → ∀ i : Site,
    pot (σ ∘ Site.flip) 0 i = pot σ 0 i.flip ∧
    (i ≠ 0 → q (σ ∘ Site.flip) 0 i = K.pi - q σ 0 i.flip)
  locality {σ τ} {p} {i : Site} : Weights σ → Weights τ → Price p (σ - τ) →
    (∀ j, i.steps j ≤ radius → σ j = τ j) →
    Price (p + saving) (gap σ 0 i - gap τ 0 i) ∧ Price (p + saving) (pot σ 0 i - pot τ 0 i)
  interior {σ u} {i : Site} : Weights σ → radius < i.steps 0 →
    (∀ j, i.steps j ≤ radius → σ j = u) →
    Price saving (gap σ 0 i - u) ∧ Price saving (pot σ 0 i - Vapor.flat u)
  lifts {P R : Type} [Reps P R] {U : Set P} {σ f} :
    (∀ p ∈ U, Input (σ p) (f p)) → Joint U σ → Joint U f →
    Joint U (fun p => q (σ p) (f p)) ∧ Joint U (fun p => gap (σ p) (f p)) ∧
    Joint U (fun p => pot (σ p) (f p))
  arc {σ f : K → Site → K} :
    (∀ t, High 0 t → Input (σ t) (f t)) → Arc σ → Arc f →
    Arc (fun t => q (σ t) (f t)) ∧ Arc (fun t => gap (σ t) (f t)) ∧
    Arc (fun t => pot (σ t) (f t))
  plays {σ f p} {i : Site} : Input σ f →
    0.25 * Jj ≤ p → p ≤ 0.5 * Jj → mon (-p) ≤ i.steps 0 →
    PlaysAt p i σ → PlaysAt p i f →
    PlaysAt p i (gap σ f) ∧ PlaysAt p i (pot σ f)

/-! ## Variations at zero forcing -/

variable [Vapor]

namespace Vapor

/-- Masses within tighter bounds. -/
structure Margins (σ : Site → K) : Prop where
  lifts : Lifts σ
  ordinary (i : Site) : i ≠ 0 → |σ i - 1| ≤ light / 2
  primary : |σ 0 - light| ≤ light / 4

def dpot (σ : Site → K) : (Site → K) → Site → K :=
  difZ (fun ρ => pot ρ 0) σ

def dgap (σ : Site → K) : (Site → K) → Site → K :=
  difZ (fun ρ => gap ρ 0) σ

structure Tangent (p : ℝ) (y : Site → K) : Prop where
  lifts : Lifts y
  price : Price p y

structure Variation (σ y : Site → K) (p : ℝ) : Prop where
  pot_deriv : HasDifZ (fun ρ => pot ρ 0) σ y (dpot σ y)
  gap_deriv : HasDifZ (fun ρ => gap ρ 0) σ y (dgap σ y)
  pot_bound : Tangent p (dpot σ y)
  gap_bound : Tangent p (dgap σ y)
  pot_add {r z} : Tangent r z → dpot σ (y + z) = dpot σ y + dpot σ z
  pot_smul (a : K) : dpot σ (a • y) = a • dpot σ y
  locality {i : Site} : (∀ j, i.steps j ≤ radius → y j = 0) →
    Price (p + saving) (dpot σ y i) ∧ Price (p + saving) (dgap σ y i)
  interior {i : Site} {r u a} : radius < i.steps 0 → |u - 1| ≤ light / 2 →
    0 < r → r ≤ saving →
    (∀ j, i.steps j ≤ radius → Price r (σ j - u) ∧ Price (p + r) (y j - a)) →
    Price (p + r) (dpot σ y i - a * difZ flat u 1)

end Vapor

class VaporAD : Prop where
  variation {σ p y} : Margins σ → Tangent p y → Variation σ y p
  lifts {P R : Type} [Reps P R] {U : Set P} {σ y p} :
    (∀ z ∈ U, Margins (σ z)) → (∀ z ∈ U, Tangent p (y z)) → Joint U σ → Joint U y →
    Joint U (fun z => dpot (σ z) (y z))
  plays {σ y p r} {i : Site} : Margins σ → Tangent p y →
    0.25 * Jj ≤ r → r ≤ 0.5 * Jj → mon (-r) ≤ i.steps 0 →
    PlaysAt r i σ → PlaysAt r i y → PlaysAt r i (dpot σ y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
