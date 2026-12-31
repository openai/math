module

public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs

/-!
# Simultaneous Satake equations: existence API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open SatakeEq

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Satake roots of the norm twist. Unitary representation plus twist is how we
parametrize general cusp representations. Only used at spherical places. -/
def twistRoots {F : Type} [Field F] [NumberField F] {n : ℕ}
    (π : UCusp F n) (s : ℂ) (v : FinPlace F) : Multiset ℂ :=
  (π.satake v).map ((v.q : ℂ) ^ (-s) * ·)

/-- Simultaneous Satake solution normalized to 1 and with *all* integer powers:
statement of Theorem 1.1.3 for `K`. -/
class HasSolutions : Prop where
  unitary {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (π : UCusp F n) :
    HasSolution (motionPlacements K ι) π.satake n
  general {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {n : ℕ} [NeZero n] (π : UCusp F n) (s : ℂ) :
    HasSolution (motionPlacements K ι) (twistRoots π s) n

end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open SatakeEq

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Existence in rank one (Example ex:character). -/
def RankOne : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    (π : UCusp F 1), HasSolution (motionPlacements K ι) π.satake 1

/-- Existence in rank at least two for a centered π. -/
def HigherRank : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ π : UCusp F n, π.Centered →
    HasSolution (motionPlacements K ι) π.satake n

/-- Reduction of the Satake data by a (phase) twist of a unitary cusp representation. -/
def Centering : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
    (π : UCusp F n), ∃ (π' : UCusp F n) (s : ℂ),
      π'.Centered ∧ π.satake =ᶠ[Filter.cofinite] twistRoots π' s

end OAI.NumberTheory.Langlands.ArithmeticShtukas
