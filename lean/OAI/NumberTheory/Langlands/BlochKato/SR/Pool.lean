module

public import OAI.NumberTheory.Langlands.BlochKato.SR.HalfDist
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Local pools

Paper 9 SR §41. A local solar/Busemann setup, recording the inequalities
we need. One of these per phase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

structure Pool (X : Type) where
  space : Type
  [metric : MetricSpace space]
  [cat : CAT0 space]
  [zero : Zero space]
  /-- Solar point at age g. -/
  S : ℝ → X → space
  /-- Busemann interaction (lattice point first). -/
  J : space → X → ℝ

attribute [instance] Pool.metric Pool.cat Pool.zero

variable {X : Type}

instance : CoeSort (Pool X) Type := ⟨Pool.space⟩

namespace Pool

variable (P : Pool X)

/-- Distance from solar prescription, normalized. -/
def η (g : ℝ) (m : P) (x : X) : ℝ :=
  dist m (P.S g x) / g

/-- Local squared-distance defect at a midpoint, normalized. -/
def defect (g : ℝ) (m n : P) : ℝ :=
  ((halfDist m 0 + halfDist n 0) / 2 -
    halfDist m n / 4 - halfDist (interp m n (1/2)) 0) / g ^ 2

variable [MetricSpace X] [Zero X]

/-- Discrepancy from solar prescription. -/
def Γ (g : ℝ) (m : P) (x : X) : ℝ :=
  halfDist m 0 / g ^ 2 + halfDist x 0 - P.J m x / g

/-- Local laws; only use S with nonnegative ages. -/
structure Law : Prop where
  zero_left (x) : P.J 0 x = 0
  zero_right (m) : P.J m 0 = 0
  speed {g} (hg : 0 ≤ g) (x) : dist (P.S g x) 0 = g * dist x 0
  lip {g} (hg : 0 ≤ g) (x y) : dist (P.S g x) (P.S g y) ≤ g * dist x y
  mixed (m n : P) (x y) :
    P.J m x - P.J n x - (P.J m y - P.J n y) ≤ dist m n * dist x y
  mid (m n : P) (x) :
    (P.J m x + P.J n x) / 2 ≤ P.J (interp m n (1/2)) x
  lower {g} (hg : 0 < g) (m x) : P.η g m x ^ 2 / 2 ≤ P.Γ g m x
  upper {g} (hg : 0 < g) (x y) : P.Γ g (P.S g x) y ≤ halfDist x y

end Pool
end OAI.NumberTheory.Langlands.BlochKato.SR
