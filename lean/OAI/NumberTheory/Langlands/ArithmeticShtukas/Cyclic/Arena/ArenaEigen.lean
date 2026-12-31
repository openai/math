module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track

/-!
# The raw Hecke computation suffices

A geometric loop calculation (`TracksEigen`) implies the cyclic
Satake conclusion in a compatible operator system.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]
  {θ : Equiv.Perm E} [CorrMatrix p k n E]

universe u

namespace Arena

variable (S : Arena.{u} p k n E θ)

/-- Required geometric calculation, cf. cyc:heckeeq. -/
def TracksEigen (Φ : S.space []) (s : D n E ℂ) : Prop :=
  ∀ σ r A (t : Track r (cycleSet θ σ) true A),
    ∃ (α : Corr p k [] (dual A ++ A)) (β : Corr p k (relabel θ A ++ dual A) []),
    Realizes α (cup A) ∧ Realizes β (t.cap t.next) ∧
    tate p (wordDim A) • S.act β (S.rotate (dual A) A (S.act α Φ)) =
      exteriorTrace θ σ r s • Φ

/-- cyc:main conclusion at a vacuum and Satake parameter. -/
def Generates (Φ : S.middle.space []) (s : D n E ℂ) : Prop :=
  ∀ c : ComplexOps S.middle, S.Compatible c →
    ∀ O : Coordinate n E, Nonempty (States c.cycles Φ (O.point θ s))

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
