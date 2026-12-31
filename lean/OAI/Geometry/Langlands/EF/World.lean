module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The world of spectral wire lengths

A small abstract interface. In the application these are distances
from modular spectral geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

open NumberTheory.Langlands

/-- A world of labeled distances, closed under relabeling (pullback), limits
and scaling; configurations can be enlarged to CAT(0) spaces in the world. -/
structure World where
  Has {V : Type} : (V → V → ℝ) → Prop
  pull : ∀ {V V'} {d : V → V → ℝ}, Has d → ∀ f : V' → V, Has (fun i j => d (f i) (f j))
  smul : ∀ {V} {d : V → V → ℝ}, Has d → ∀ {r : ℝ}, 0 ≤ r → Has (fun i j => r * d i j)
  closed : ∀ (V : Type), IsClosed {d : V → V → ℝ | Has d}
  realize : ∀ {V} {d : V → V → ℝ}, Has d →
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT0 X), Has (dist (α := X)) ∧
      ∃ f : V → X, ∀ i j, d i j = dist (f i) (f j)

namespace World.Has

variable {W : World} {V : Type} {d : V → V → ℝ}

theorem self (h : W.Has d) (i : V) : d i i = 0 := by
  obtain ⟨_, _, _, _, _, e⟩ := W.realize h
  rw [e, dist_self]

theorem nonneg (h : W.Has d) (i j : V) : 0 ≤ d i j := by
  obtain ⟨_, _, _, _, _, e⟩ := W.realize h
  rw [e]
  exact dist_nonneg

theorem comm (h : W.Has d) (i j : V) : d i j = d j i := by
  obtain ⟨_, _, _, _, _, e⟩ := W.realize h
  rw [e, e, dist_comm]

theorem triangle (h : W.Has d) (i j k : V) : d i k ≤ d i j + d j k := by
  obtain ⟨_, _, _, _, _, e⟩ := W.realize h
  simp only [e]
  exact dist_triangle ..

end World.Has

abbrev Flat (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- There's no (k+1)-flat. -/
def World.RankLE (W : World) (k : ℕ) : Prop := ¬ W.Has (dist (α := Flat (k+1)))

/-- Signed coordinate axis. False for positive, true for negative. -/
abbrev Axis (k : ℕ) := Fin k × Bool

variable {k : ℕ}

def axisOpp (a : Axis k) : Axis k := (a.1, !a.2)

def axisVec (a : Axis k) : Flat k :=
  PiLp.single 2 a.1 (if a.2 then -1 else 1)

theorem axisVec_apply (a : Axis k) (i : Fin k) :
    axisVec a i = if i = a.1 then if a.2 then -1 else 1 else 0 := by
  exact PiLp.single_apply ..

theorem axisVec_axisOpp (a : Axis k) : axisVec (axisOpp a) = -axisVec a := by
  ext i
  simp [axisVec_apply, axisOpp]; split_ifs <;> simp_all

theorem norm_axisVec (a : Axis k) : ‖axisVec a‖ = 1 := by
  unfold axisVec
  split <;> simp

end OAI.Geometry.Langlands.EF
