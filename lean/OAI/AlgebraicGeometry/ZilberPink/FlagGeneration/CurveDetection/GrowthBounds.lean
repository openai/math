module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima

/-!
# Growth bounds for coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open GrowthBounds Coefficients

variable {X : Type} {g : Growth X}

def budget (g : Growth X) (m : ℕ) (x : X) : ThermalInput :=
  ⟨m,g.base x,g.two x⟩

lemma bound_paid {f : X → ℂ} (h : g.Bound f) :
    BoundExists fun t => ∀ m x, WithinBound (budget g m x) (f x) t := by
  obtain ⟨k,h⟩ := h
  refine ⟨GrowthTerm.const k, fun m x => ?_⟩
  change ‖f x‖ ≤ g.base x ^ (GrowthTerm.const k).eval m
  rw [GrowthTerm.eval]
  exact h x

lemma mat_paid {n k : Type} [Finite n] [Finite k]
    {f : X → Matrix n k ℂ} (h : g.Mat f) :
    BoundExists fun t => ∀ m x, WithinBound (budget g m x) (f x) t := by
  start_ticket
  intro m x
  apply WithinBound.mat
  intro i j
  exact WithinBound.gather (fun p : n × k => (bound_paid (h p.1 p.2)).bill)
    (i,j) ((bound_paid (h i j)).pay m x)

lemma pair_paid {n : Type} [DecidableEq n] [Fintype n]
    {f : X → GL n ℂ} (h : g.Pair f) :
    BoundExists fun t => ∀ m x, WithinBound (budget g m x) (f x) t := by
  start_ticket
  intro m x
  exact WithinBound.unit ((mat_paid h.1).pay m x) ((mat_paid h.2).pay m x)
