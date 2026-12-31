module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Decoding negative lines
-/

@[expose]
public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}


variable (k : KernelSource R G) (F : Filter (Profile G))

structure Beacon (w : ℝ) (u : R.UnitForm) (q : (k.T w).Cut) : Prop where
  nonpos : u ≤ 0
  clear : (k.T w).Clear q
  rank : k.mult * (w + u.deg) ≤ rk q
  obs {A : R.Bundle} (ha : A.Neutral) :
    k.Obs F w (A.dark u) ((tRight A.obj).sub ((k.T w).sat q))

structure Decodes (u : R.UnitForm) : Prop where
  nonpos : u ≤ 0
  eventually : ∀ᶠ w in atTop, ∃ q, k.Beacon F w u q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
