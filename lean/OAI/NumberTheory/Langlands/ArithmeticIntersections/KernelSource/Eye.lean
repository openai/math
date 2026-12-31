module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs

/-!
# Maximum certified observation

A way of seeing integral subobjects, even non-saturated,
by tape sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable (k : KernelSource R G) (F : Filter (Profile G)) (w : ℝ)

/-- The greatest observation (or an unspecified default). -/
def eye {X : R.C} (S : Sb X) : Sb ((k.T w).obj ⊗ₒ X) :=
  Classical.epsilon (IsGreatest {U | k.Obs F w S U})

/-- Generic cut of the greatest observation. -/
def retina (A : R.Bundle) (S : Sb A.obj) : ((k.T w).tensor A).Cut :=
  ((k.T w).tensor A).fiber (k.eye F w S)

/-- Precision is sharp at this width. -/
def Perfect {X : R.C} (S : Sb X) : Prop :=
  R.rk (k.eye F w S).obj = k.mult * R.capacity w S.obj

/-- Prerequisites for seeing cuts with the eye. -/
structure EyeLaws : Prop where
  tape : (k.T w).Neutral
  mult_pos : 0 < k.mult
  greatest {X : R.C} (hx : NeutralObj X) (S : Sb X) :
    IsGreatest {U | k.Obs F w S U} (k.eye F w S)
  bound {X : R.C} (hx : NeutralObj X) (S : Sb X) :
    R.rk (k.eye F w S).obj ≤ k.mult * R.capacity w S.obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
