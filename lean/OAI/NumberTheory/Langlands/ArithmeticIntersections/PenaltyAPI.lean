module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Evaluation estimate by the penalty method

The main inequalities through an API. For convenience assume good kernel
source; only certain slope and rank laws, not full section laws, are needed
to establish this. See also `KernelSource.Obs.ObsBasic` (unconditional closure properties).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Filter
open scoped Ac

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

/-- Criterion for observed torsion modifications. The shrunken
observation U' satisfies the constraint for a slightly larger modification
S' *on the nose*; both shrinkage and enlargement vanish. Both U' and S'
may depend on ε and f. -/
def NearCage (k : KernelSource R G) (l : Filter (Profile G)) (w : ℝ)
    {X : R.C} (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ f in l, ∃ S' U',
    S ≤ S' ∧ R.rk S.obj = R.rk S'.obj ∧ R.deg S'.obj - R.deg S.obj ≤ ε ∧
    U' ≤ U ∧ NeutralObj U'.obj ∧ R.rk U.obj - R.rk U'.obj ≤ ε ∧
    U' ≤ k.cage w f S'

structure PenaltyLaws (k : KernelSource R G) (l : Filter (Profile G)) (w : ℝ) : Prop where
  /-- Fundamental capacity bound. -/
  bound [l.NeBot] {X : R.C} {S : Sb X} {U : Sb ((k.T w).obj ⊗ₒ X)}
    (h : k.Obs l w S U) :
    R.rk U.obj ≤ k.mult * R.capacity w S.obj
  /-- For torsion approximations. -/
  near {X : R.C} {S : Sb X} {U : Sb ((k.T w).obj ⊗ₒ X)}
    (hx : NeutralObj X) (hu : NeutralObj U.obj) (h : k.NearCage l w S U) :
    k.Obs l w S U
  /-- For saturations. Assume negligible leakage in generic rank. -/
  sat {A : R.Bundle} (ha : A.Neutral) {S : A.Cut} (hs : A.Rational S)
    {U : ((k.T w).tensor A).Cut} (hu : ((k.T w).tensor A).Clear U)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ f in l, gap U ((k.ker w f).boxPlus S) ≤ f.mass * ε) :
    k.Obs l w (A.sat S) (((k.T w).tensor A).sat U)

end KernelSource

class PenaltyAPI : Prop where
  penalty
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {R : Arith} [R.Ambient]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k : KernelSource R G} (hk : k.Good s m)
    {w : ℝ} (hw : 0 < w) {l : Filter (Profile G)} (hl : l ≤ k.focusing w 1) :
    k.PenaltyLaws l w

namespace KernelSource.Good

export PenaltyAPI (penalty)

end KernelSource.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections
