module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Face
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws


/-!
# Single-tape input for thin fusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

abbrev test (P : PrimePlaces R) : Sample P Unit :=
  (PrimeMotion.trivial P Unit Set.univ).sample

open Classical in
def tag (A : Tape P L) : A.Label Unit :=
  ⟨fun _ _ s => if () ∈ s then ⊤ else ⊥⟩

abbrev wall (A B : Tape P L) (D X : Box L) (u v : ℝ) : (sheet A B X u v).Cut :=
  slotJet (tag A) (test P) X u (B.T v) (B.evG D v).ker

/-- One-tape hypotheses. -/
structure Pad [Ambient R] (A : Tape P L) : Prop extends Ready A where
  setup : Setup (tag A) (test P)
  spec : SpecializationLaws (tag A) (test P)
  slot : SlotTheorem (tag A) (test P)
  sections : (jetSource (tag A)).SectionLaws (test P)

class PadAPI : Prop where
  pad {R : Arith} [Ambient R] {P : PrimePlaces R} {L}
    {A : Tape P L} : Ready A → Pad A

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
