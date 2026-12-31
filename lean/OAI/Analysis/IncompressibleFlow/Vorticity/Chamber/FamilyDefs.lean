module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.IncompressibleFlow.Vorticity.History

/-! # Varying the chamber with speed

Two complementary formulations:

* `Knobs`: actual dependence on inputs of the mild problem,
  in a finite-regularity normed space, for openness and smoothness;
* `Load`: the first two variation equations themselves,
  for classical solutions smooth in space.

To bridge the two we use `Paths.Fields` (actual Taylor coefficients,
arbitrarily many spatial derivatives).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Vorticity.Chamber
open scoped FastNormed FastVector

local notation "Flow" => ℝ → R3 → R3

/-! ## Smooth dependence and openness

`IncompressibleFlow.Vorticity.Chamber.Knobs` puts all four inputs (initial condition, viscosity, speed,
ambient) in normed spaces. Histories are bounded measurable (AE strongly
measurable), with actual sup norm. Fields are periodic BUC with k derivatives.

`IncompressibleFlow.Vorticity.Chamber.Families`: on the set with positive viscosity and regular solution
through the interval, an open set, this gives smooth dependence in BUC,
uniform on the interval. A qualitative result; used for probes and
variations (including those of viscosity), and for the experimental
theorems in Paper III.
-/

section

variable (𝕜 : Type) [RCLike 𝕜]

abbrev InitField (k : ℕ) (L : ℝ) : Type :=
  perBUC 𝕜 k L 3 (V 3 𝕜)

/-- Initial field, diffusivity, speed, ambient. -/
abbrev Knobs (k : ℕ) (L : ℝ) :=
  InitField 𝕜 k L × MeasHist 𝕜 × MeasHist 𝕜 × MeasHist (InitField 𝕜 k L)

variable {𝕜} {L : ℝ} {k : ℕ}

namespace Knobs

variable (a b : ℝ) (q : Knobs 𝕜 k L)

abbrev init : R3 → V 3 𝕜 := ⇑q.1.val

abbrev ν : ℝ → 𝕜 := q.2.1

abbrev σ : ℝ → 𝕜 := q.2.2.1

abbrev ambient : ℝ → R3 → V 3 𝕜 := fun t => ⇑(q.2.2.2 t).val

/-- Regular, viscosity uniformly in the right half-plane. -/
structure Works : Prop where
  regular : MildSpeedRegular k L q.ν q.σ q.ambient 0 a q.init b
  lower : ∃ c > 0, ∀ t ∈ Icc a b, c ≤ RCLike.re (q.ν t)

def run (t : ℝ) : R3 → V 3 𝕜 := chamberSpeed L q.ν q.σ q.ambient 0 a q.init t

open Classical in
/-- Path in BUC. Used when the equation has regular solution. -/
def motion : C(Icc a b, BUC k R3 (V 3 𝕜)) :=
  if h : ContinuousOn (fun t => toBUC k (run a q t)) (Icc a b) then ⟨_, h.domRestrict⟩ else 0

/-- Represents the given data on this interval. -/
structure Represents (a b : ℝ) (q : Knobs 𝕜 k L)
    (v s : ℝ → 𝕜) (H : ℝ → R3 → V 3 𝕜) (f : R3 → V 3 𝕜) : Prop where
  initial : q.init = f
  diffusivity : EqOn q.ν v (Icc a b)
  speed : EqOn q.σ s (Icc a b)
  field : EqOn q.ambient H (Icc a b)

end Knobs

open Knobs

/-- Qualitative smooth dependence of the chamber. -/
class Families : Prop where
  smooth {k L a b} (hk : 2 ≤ k) (hL : 0 < L) (hab : a ≤ b)
      {q : Knobs ℝ k L} (w : Works a b q) :
    ContDiffAt ℝ ∞ (motion a b) q ∧ ∀ᶠ q' in 𝓝 q, Works a b q'

end

/-! ## Variation equations

For Paper IV use the real unforced chamber with smooth space dependence.
Take the viscosity in `Load` to **already include** any speed factor.
We consider paths of loads of degree at most two (with initial data of the
same kind). Second coefficient, not second derivative.

* `Sol`: smooth solution and standard load hypotheses
* `Linearized`: plus one coefficient
* `Quadratic`: also the second

For example the `vel₂` formula follows by convolving speed and vorticity
coefficients; `force₂` has all the terms from taking the second coefficient
of the chamber PDE other than the operator applied to that unknown coefficient.
-/

section

local notation "Triple" => (ℝ → ℝ) × (ℝ → ℝ) × (Flow)

/-- Diffusivity, speed (on self-induction), ambient velocity. -/
def Load := Triple

namespace Load

instance : AddCommGroup Load := inferInstanceAs (AddCommGroup Triple)

instance : Module ℝ Load := inferInstanceAs (Module ℝ Triple)

def ν (A : Load) := A.1
def σ (A : Load) := A.2.1
def H (A : Load) := A.2.2

def mk (ν σ : ℝ → ℝ) (H : Flow) : Load := (ν, σ, H)

variable (u v : ℝ → ℝ) (f : Flow) (A B : Load) (c : ℝ)

@[simp] theorem ν_mk : (mk u v f).ν = u := rfl
@[simp] theorem ν_zero : (0 : Load).ν = 0 := rfl
@[simp] theorem ν_add : (A + B).ν = A.ν + B.ν := rfl
@[simp] theorem ν_neg : (-A).ν = -A.ν := rfl
@[simp] theorem ν_sub : (A - B).ν = A.ν - B.ν := rfl
@[simp] theorem ν_smul : (c • A).ν = c • A.ν := rfl

@[simp] theorem σ_mk : (mk u v f).σ = v := rfl
@[simp] theorem σ_zero : (0 : Load).σ = 0 := rfl
@[simp] theorem σ_add : (A + B).σ = A.σ + B.σ := rfl
@[simp] theorem σ_neg : (-A).σ = -A.σ := rfl
@[simp] theorem σ_sub : (A - B).σ = A.σ - B.σ := rfl
@[simp] theorem σ_smul : (c • A).σ = c • A.σ := rfl

@[simp] theorem H_mk : (mk u v f).H = f := rfl
@[simp] theorem H_zero : (0 : Load).H = 0 := rfl
@[simp] theorem H_add : (A + B).H = A.H + B.H := rfl
@[simp] theorem H_neg : (-A).H = -A.H := rfl
@[simp] theorem H_sub : (A - B).H = A.H - B.H := rfl
@[simp] theorem H_smul : (c • A).H = c • A.H := rfl

@[ext]
theorem ext {A B : Load} (hn : A.ν = B.ν) (hs : A.σ = B.σ) (hH : A.H = B.H) :
    A = B := Prod.ext hn (Prod.ext hs hH)

/-- Regular inputs; does not imply strict parabolicity. -/
structure Reg (A : Load) (L : ℝ) (I : Set ℝ) : Prop where
  nu : BRCOn A.ν I
  speed : BRCOn A.σ I
  ambient : CxRPer ∞ L A.H I

def run (A : Load) (L : ℝ) := chamberSpeed L A.ν A.σ A.H 0

end Load

/-- Self-induced part (to be multiplied by the speed). -/
def RHS.selfField (L : ℝ) (w : Flow) : Flow := fun t => biotSavart L (w t)

def vel (L : ℝ) (A : Load) (w : Flow) : Flow :=
  inducedSpeed L A.σ A.H w

def vel₁ (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow) : Flow :=
  fun t => vel L A₁ w t + A.σ t • biotSavart L (w₁ t)

def vel₂ (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow)
    (A₂ : Load) (w₂ : Flow) : Flow :=
  fun t => vel₁ L A w A₂ w₂ t + A₁.σ t • biotSavart L (w₁ t)

def force₁ (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow) : Flow :=
  fun t => A₁.ν t • coordLaplacian (w t) -
    lieTwo (vel₁ L A w A₁ w₁ t) (w t)

def force₂ (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow)
    (A₂ : Load) (w₂ : Flow) : Flow :=
  fun t => (A₁.ν t • coordLaplacian (w₁ t) - lieTwo (vel₁ L A w A₁ w₁ t) (w₁ t)) +
    (A₂.ν t • coordLaplacian (w t) - lieTwo (vel₂ L A w A₁ w₁ A₂ w₂ t) (w t))

/-- Classical smooth solution and regular data, strictly parabolic. -/
structure Sol (L : ℝ) (A : Load) (w : Flow) (I : Set ℝ) : Prop where
  pos : 0 < L
  reg : A.Reg L I
  visc : Visc A.ν I
  cx : CxPer ∞ L w I
  eqn : VorticityEquation A.ν (vel L A w) 0 w I

structure Linearized (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow)
    (I : Set ℝ) : Prop extends Sol L A w I where
  reg₁ : A₁.Reg L I
  cx₁ : CxPer ∞ L w₁ I
  eqn₁ : VorticityEquation A.ν (vel L A w) (force₁ L A w A₁ w₁) w₁ I

structure Quadratic (L : ℝ) (A : Load) (w : Flow) (A₁ : Load) (w₁ : Flow)
    (A₂ : Load) (w₂ : Flow) (I : Set ℝ) : Prop extends Linearized L A w A₁ w₁ I where
  reg₂ : A₂.Reg L I
  cx₂ : CxPer ∞ L w₂ I
  eqn₂ : VorticityEquation A.ν (vel L A w) (force₂ L A w A₁ w₁ A₂ w₂) w₂ I

variable {L : ℝ} {A A₁ A₂ : Load} {w w₁ w₂ : Flow} {I J : Set ℝ}

theorem Load.Reg.mono (h : A.Reg L I) (hs : J ⊆ I) : A.Reg L J :=
  ⟨h.nu.mono hs, h.speed.mono hs, h.ambient.mono hs⟩

theorem Sol.mono (h : Sol L A w I) (hs : J ⊆ I) : Sol L A w J :=
  ⟨h.pos, h.reg.mono hs, h.visc.mono hs, h.cx.mono hs, h.eqn.mono hs⟩

theorem Linearized.mono (h : Linearized L A w A₁ w₁ I) (hs : J ⊆ I) :
    Linearized L A w A₁ w₁ J :=
  ⟨h.toSol.mono hs, h.reg₁.mono hs, h.cx₁.mono hs, h.eqn₁.mono hs⟩

theorem Quadratic.mono (h : Quadratic L A w A₁ w₁ A₂ w₂ I) (hs : J ⊆ I) :
    Quadratic L A w A₁ w₁ A₂ w₂ J :=
  ⟨h.toLinearized.mono hs, h.reg₂.mono hs, h.cx₂.mono hs, h.eqn₂.mono hs⟩

end

/-! ## Coefficients -/

namespace Paths

section
variable {X : Type} [AddCommGroup X] [Module ℝ X]

def arc (s : ℝ) (x y c : X) (z : ℝ) := x + (z-s) • y + (z-s)^2 • c

def tangent (s : ℝ) (y c : X) (z : ℝ) := y + (2*(z-s)) • c

@[simp] lemma arc_self (s : ℝ) (x y c : X) : arc s x y c s = x := by simp [arc]
@[simp] lemma tangent_self (s : ℝ) (y c : X) : tangent s y c s = y := by simp [tangent]

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First and second coefficients in a real parameter. -/
structure Coeff (S : Set ℝ) (f f₁ f₂ : ℝ → E) : Prop where
  der : ∀ z ∈ S, HasDerivAt f (f₁ z) z
  der₂ : ∀ z ∈ S, HasDerivAt f₁ ((2 : ℝ) • f₂ z) z

/-- Three fields that lift to a jet of order two in each BUC solution-history space. -/
def Fields (I S : Set ℝ) (f f₁ f₂ : ℝ → Flow) : Prop :=
  ∀ k : ℕ, ∃ u u₁ u₂ : ℝ → MeasHist (BUC k R3 R3), Coeff S u u₁ u₂ ∧
    ∀ z ∈ S, ∀ t ∈ I, f z t = ⇑(u z t) ∧ f₁ z t = ⇑(u₁ z t) ∧ f₂ z t = ⇑(u₂ z t)

end Paths
end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
