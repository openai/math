module

public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.Analysis.AsymptoticField.Flow.Definition


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField MovingDomain Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Field terminology -/

section

/-- Time-space fields taking values in `X`. -/
abbrev Sheet3 (X : Type) := 𝓡 → AsymptoticVector3 → X

abbrev Field3 := Sheet3 AsymptoticVector3

/-- Joint regularity on an open time set through `I` (all space). -/
def Smooth (I : Set 𝓡) {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] (f : Sheet3 X) : Prop :=
  ∃ O, IsOpen O ∧ I ⊆ O ∧ RegularOn (uncurry f) (O ×ˢ univ)

/-- Support in a fixed closed ball throughout `I`. -/
def Home (I : Set 𝓡) (R : ℝ) {X : Type} [Zero X] (f : Sheet3 X) : Prop :=
  ∀ ⦃t⦄, t ∈ I → ∀ ⦃x⦄, R < ‖x‖ → f t x = 0

/-- Support in some fixed ball throughout an open set containing `I`. -/
def CompactThrough (I : Set 𝓡) {X : Type} [Zero X] (f : Sheet3 X) : Prop :=
  ∃ O, IsOpen O ∧ I ⊆ O ∧ ∃ R, Home O R f

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Uniform size bound. -/
def Small (I : Set 𝓡) (f : Sheet3 X) (A : ℝ) : Prop :=
  ∀ ⦃t⦄, t ∈ I → ∀ x, ‖f t x‖ ≤ A

/-- Spatial jet rate on each slice (no uniform price across time). -/
def Band (I : Set 𝓡) (R : ℝ) (f : Sheet3 X) : Prop :=
  ∀ ⦃t⦄, t ∈ I → ∃ A, ∀ x, JetBound {v | ‖v‖ ≤ R⁻¹} (f t) x A

def dt (f : Sheet3 X) : Sheet3 X :=
  fun t x => deriv (f · x) t

/-- Chart for one temporal disk; width may be signed or zero. -/
structure Strip where
  center : 𝓡
  width : 𝓡

def Strip.tick (F : Strip) (s : 𝓡) : 𝓡 := F.center + F.width * s

/-- Real diameter (image). -/
def Strip.I (F : Strip) : Set 𝓡 := F.tick '' slit

/-- Spatially pointwise Fare (holomorphic extension) price. -/
def Priced (F : Strip) (f : Sheet3 X) (A : ℝ) : Prop :=
  ∀ x, Fare (fun s => f (F.tick s) x) A

/-- A rank at most one, nilpotent matrix of Euclidean operator norm
at most one up to a quantity smaller than every standard positive real. -/
def Shear (M : AsymptoticMatrix3) : Prop :=
  ∃ a b : AsymptoticVector3, M = Matrix.vecMulVec a b ∧ a ⬝ᵥ b = 0 ∧
    ∀ c : ℝ, 1 < c → clen a * clen b ≤ fixed c

end

/-! ## Hypotheses -/

/-- Prices, tolerance and geometry parameters. -/
structure Window extends Strip where
  /-- Radius for support and ambient jet rates. -/
  r : 𝓡
  r_pos : 0 < r
  r_big : 1 < ‖r‖
  /-- Time scale for the shear. -/
  C : 𝓡
  C_pos : 0 < C
  width_le : |width| ≤ C
  C_small : ‖C‖ ≤ (‖r‖ ^ 10000000)⁻¹
  /-- Price (at least reciprocal time scale). -/
  P : ℝ
  P_big : ‖C‖⁻¹ ≤ P
  /-- Comparison allowance. -/
  E : ℝ
  E_pos : 0 < E
  E_small : E ≤ (P ^ 10000000)⁻¹
  ν : 𝓡
  ν_pos : 0 < ν
  ν_small : ‖ν‖ ≤ E ^ 2

def Window.R (w : Window) : ℝ := ‖w.r‖

/-- The diameter extended to the past. -/
def Window.J (w : Window) : Set 𝓡 :=
  Icc (w.center - w.C * w.r ^ 4) w.center ∪ w.I

/-- Along each trajectory on each closed subinterval, `C ∇u` is uniformly close to
one fixed shear. -/
def NilGeometry (I : Set 𝓡) (C : 𝓡) (u : Field3) (A : ℝ) : Prop :=
  ∀ ⦃a b⦄, uIcc a b ⊆ I → ∀ ⦃y⦄, CTraj u y (uIcc a b) →
    ∃ M, Shear M ∧ ∀ t ∈ uIcc a b, ‖C • jacobianWithin univ (u t) (y t) - M‖ ≤ A

/-- Ambient velocity `H`, local vorticity `ω` and their variations `h`, `η`. -/
structure Stage where
  H : Field3
  ω : Field3
  h : Field3
  η : Field3

def selfVel (f : Field3) : Field3 := fun t => NearlyInternal.cBs (f t)

/-- Total velocity. -/
def Stage.u (z : Stage) : Field3 := z.H + selfVel z.ω

/-- Velocity variation. -/
def Stage.v (z : Stage) : Field3 := z.h + selfVel z.η

/-- Solenoidal on each slice. -/
def Sol (I : Set 𝓡) (f : Field3) : Prop :=
  ∀ ⦃t⦄, t ∈ I → cdiv univ (f t) = 0

/-- Real evolution hypotheses. -/
structure Evolves (I : Set 𝓡) (R : ℝ) (ν : 𝓡) (z : Stage) : Prop where
  H : Smooth I z.H
  ω : Smooth I z.ω
  h : Smooth I z.h
  η : Smooth I z.η
  H_home : Home I R z.H
  ω_home : Home I R z.ω
  h_home : Home I R z.h
  η_home : Home I R z.η
  ω_compact : CompactThrough I z.ω
  η_compact : CompactThrough I z.η
  H_sol : Sol I z.H
  ω_sol : Sol I z.ω
  h_sol : Sol I z.h
  η_sol : Sol I z.η
  eqn : ∀ ⦃t⦄, t ∈ I → dt z.ω t =
    ccurl univ (fun x => z.u t x ⨯₃ z.ω t x) +
      ν • clap univ (z.ω t)
  tangent : ∀ ⦃t⦄, t ∈ I → dt z.η t =
    ccurl univ (fun x => z.u t x ⨯₃ z.η t x + z.v t x ⨯₃ z.ω t x) +
      ν • clap univ (z.η t)

/-- Shear, sizes and rates (nominal). -/
structure Prepared (w : Window) (z : Stage) : Prop extends Evolves w.J w.R 0 z where
  shear : NilGeometry w.J w.C z.u (w.R ^ 1000000)⁻¹
  u_size : Small w.J z.u w.R
  H_size : Small w.J z.H w.R
  h_size : Small w.J z.h w.P
  η_size : Small w.J z.η w.P
  H_price : Priced w.toStrip z.H w.R
  h_price : Priced w.toStrip z.h w.P
  H_band : Band w.J w.R z.H
  h_band : Band w.J w.R z.h
  ω_band : Band w.J w.P z.ω
  η_band : Band w.J w.P z.η

/-- Real comparison and ambient Fare comparison (actual against nominal). -/
structure Matches (w : Window) (z b : Stage) : Prop extends Evolves w.J w.R w.ν z where
  H_error : Small w.J (z.H - b.H) w.E
  h_error : Small w.J (z.h - b.h) w.E
  H_price : Priced w.toStrip (z.H - b.H) w.E
  h_price : Priced w.toStrip (z.h - b.h) w.E
  H_band : Band w.J w.R z.H
  h_band : Band w.J w.R z.h
  ω_error : Small w.J (z.ω - b.ω) w.E
  η_error : Small w.I (selfVel z.η - selfVel b.η) w.E

/-- Test for a vorticity reading; spatial jet rate `R`, disk price through slope `P`. -/
structure Test (F : Strip) (R P : ℝ) (ψ : Field3) : Prop where
  smooth : Smooth F.I ψ
  band : Band F.I R ψ
  price : Priced F ψ P
  slope_band : Band F.I R (dt ψ)
  slope_price : Priced F (dt ψ) P

/-! ## Conclusion terms -/

def reading (ψ ω : Field3) (t : 𝓡) : 𝓡 :=
  spaceIntegral (fun x => ψ t x ⬝ᵥ ω t x)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Disk prices for an output, through slope in trial time (before composing with the chart). -/
structure Ticket (F : Strip) (f : 𝓡 → X) (A : ℝ) : Prop where
  diff : ∀ t ∈ F.I, DifferentiableAt 𝓡 f t
  fare : Fare (fun s => f (F.tick s)) A
  slope : Fare (fun s => deriv f (F.tick s)) A

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
