module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Slot rigidity setup
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

/-- Profile of transitions old → new. -/
abbrev Profile (E : Type) := Multiset (E × E)

variable {E : Type}

def turn (m : Profile E) : Profile E := m.map Prod.swap
def stroke (a b : E) : Profile E := {(a,b)}
def exchange (a b : E) : Profile E := stroke a b + stroke b a

@[simp] theorem turn_stroke (a b : E) : turn (stroke a b) = stroke b a := by
  simp [turn, stroke]

@[simp] theorem turn_turn (m : Profile E) : turn (turn m) = m := by
  simp [turn]

@[simp] theorem turn_add (m t : Profile E) : turn (m+t) = turn m + turn t := by
  simp [turn]

@[simp] theorem turn_exchange (a b : E) : turn (exchange a b) = exchange a b := by
  rw [exchange, turn_add, turn_stroke, turn_stroke, add_comm]

variable [NormedAddCommGroup E]

def mass (f : E → ℝ) (m : Profile E) : ℝ :=
  (m.map (fun p => f (p.2 - p.1))).sum

@[simp] theorem mass_stroke (f : E → ℝ) (a b : E) : mass f (stroke a b) = f (b - a) := by
  simp [mass, stroke]

@[simp] theorem mass_add (f : E → ℝ) (m t : Profile E) :
    mass f (m+t) = mass f m + mass f t := by
  simp [mass]

@[simp] theorem mass_zero (f : E → ℝ) : mass f 0 = 0 := by simp [mass]

abbrev energy (m : Profile E) : ℝ := mass (fun v => ‖v‖^2) m

theorem mass_nonneg {f : E → ℝ} (hf : ∀ v, 0 ≤ f v) (m : Profile E) : 0 ≤ mass f m := by
  induction m using Multiset.induction with
  | empty => simp
  | cons p t ih =>
    simp only [mass, Multiset.map_cons, Multiset.sum_cons]
    exact add_nonneg (hf _) ih

theorem energy_nonneg (m : Profile E) : 0 ≤ energy m := mass_nonneg (fun _ => sq_nonneg _) m

@[simp] theorem energy_diagonal {α : Type} (f : α → E) (m : Multiset α) :
    energy (m.map (fun i => (f i, f i))) = 0 := by
  simp [energy, mass]

variable [NormedSpace ℝ E]

/-- A slot-palette displacement geometry. -/
structure Lens (f : E → ℝ) where
  d : Profile E → ℝ
  C : ℝ
  enn : 0 ≤ C
  lip (m) : d m ≤ C * √(energy m)
  nn (m) : 0 ≤ d m
  -- Adding unchanged slots has no effect.
  idle (m t : Profile E) : energy t = 0 → d (m + t) = d m
  -- Finite clouds with these distances are CAT-realizable.
  cloud {ι : Type} [Finite ι] (m : Multiset (ι → E)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT0 X) (_ : CompleteSpace X) (p : ι → X),
      ∀ i j, dist (p i) (p j) = d (m.map (fun z => (z i, z j)))
  -- Square length rate on swaps, up to factor 2
  swap (a b : E) (n : ℕ) :
    d ((4^n : ℕ) • exchange a b) ^ 2 = 4^n * (2 * f (b - a))
  scale (t : ℝ) (x : E) : 0 < t → f (t • x) = t^2 * f x

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
