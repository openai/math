module

public import OAI.NumberTheory.Langlands.StepFunctions
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local
public import OAI.NumberTheory.Langlands.Digit.Period
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Witt.Frame

/-!
# Lattices defined by frames

Frames are rational Witt matrices in the bracket-adic completion.
We compare lattices by testing the transition matrix for integrality to
some depth. Depths here are in natural-log units. Order is by inclusion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Matrix

variable (p : ℕ) [Fact p.Prime]

abbrev FrameC := Witt.Frame p (Tilt p (Cp p))

/-- A frame. -/
abbrev Fr (ι : Type) [Fintype ι] [DecidableEq ι] := GL ι (FrameC p)

namespace Fr

open Digit LatticeModifications.Period

local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Closed bracket ideal of the frame ring, depth in natural-log units. -/
def ideal (d : ℝ) : Ideal R := Witt.Frame.ideal _ _ (d / logP p)

variable {p}

/-- Integral through depth d. -/
def IsInt (d : ℝ) (x : R) : Prop :=
  ∃ a : A, x - algebraMap A R a ∈ ideal p d

variable {ι κ : Type}

/-- Entrywise integral through depth d. -/
def IntM (d : ℝ) (x : Matrix ι κ R) : Prop :=
  ∀ i j, IsInt d (x i j)

variable [Fintype ι] [DecidableEq ι]

/-- Inclusion of lattices through depth d. -/
def SubAt (d : ℝ) (x y : Fr p ι) : Prop :=
  IntM d (y⁻¹ * x).val

/-- Sublattice comparison pointwise to variable depth. -/
def SubTo (T : ℝ) (M N : ℝ → Fr p ι) : Prop :=
  ∀ u ∈ slit p, SubAt (T * Real.exp (-u)) (M u) (N u)

/-- A rational frame. -/
def rat : GL ι ℚ_[p] →* Fr p ι :=
  GeneralLinearGroup.map (algebraMap _ _)

/-- A step family on the log-frequency interval with rational bounds,
through all depths needed up to temperature T. -/
structure Bounds (g b : GL ι ℚ_[p]) (M : ℝ → Fr p ι) (T : ℝ) : Prop where
  step : StepOn M (slit p)
  le : lat b ≤ lat g
  lower : SubTo T (fun _ => rat b) M
  upper : SubTo T M (fun _ => rat g)

end Fr

end OAI.NumberTheory.Langlands
