module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rational
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Retrace

/-!
# Duality check for cyclic Satake

Supplement clarifying the realized intertwiners for cyc:main.
For a track—e.g., any one downward step by Track.single—the
coevaluation and evaluation correspondences are the two reversal
incidences with multiplicity one (cyc:tensor). Indeed for one step,
the path with given endpoints has no other data. Hence the retrace
with those endpoints is the literal reversal. Likewise for tracks:
steps on distinct colors. Presenting relative cycles in one direction
and using transposition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open AG LatticeModifications Step

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)]
  [ChainOrientation p k n E] [CorrMatrix p k n E]

/-- Incidence, in creating direction, of arbitrary path followed by some retrace. -/
def Retraces {A B : Word n E} (α : Corr p k [] (A ++ B)) : Prop :=
  ∃ u : Retrace p k A B, BProper u.lobe.pairIn ∧
    Corr.rel α = (chain.orient p k A).post u.lobe.pairIn u.lobe.pairIn_src

def HasReversals : Prop :=
  ∀ {r P} {A : Word n E} (t : Track r P true A),
    Intertwines (qmap ℂ (cup A)) ∧
    Intertwines (qmap ℂ (t.cap t)) ∧
    (∃ α, Retraces p k n E α ∧ Realizes α (cup A)) ∧
    (∃ β, Retraces p k n E β ∧ Realizes (Corr.transpose β) (t.cap t))


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
