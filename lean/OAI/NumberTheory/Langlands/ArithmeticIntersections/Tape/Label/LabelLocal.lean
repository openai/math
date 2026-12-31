module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-!
# Local compatibility of labels and actual kernels

Paper 1, `transfer:label`, `transfer:actual`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} (l : t.Label G)

/-- Specialized label cut. -/
abbrev spCell (p : Nat.Primes) (B : Box L) (w a b : ℝ) (s : Set G) :=
  P.sp p a b (t.S B w) (l.cell B w s)

variable [Group G] [MeasurableSpace G]

/-- Directness of specialized label splittings at `p`, and compatibility
of crossings with the returns `h` (up to evaluated length zero). -/
structure LocalAt (p : Nat.Primes) (h : P.Eval p → G) : Prop where
  disjoint (B w) {a b s} : a ≤ b → MeasurableSet s →
    l.spCell p B w a b s ⊓ l.spCell p B w a b sᶜ = ⊥
  cross {j B C} (w) {a b s} (e : P.Eval p) :
    Cross p j B C a b → MeasurableSet s →
      let X := (t.cross p B C w a b).push (l.spCell p B w a b ((· * h e ^ j) ⁻¹' s))
      let Y := l.spCell p C w a b s
      e.len (X ⊔ Y).obj = e.len Y.obj

variable [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Slot kernel on a reduction. -/
abbrev spSlotK (p : Nat.Primes) (B : Box L) (w a b : ℝ) (f : Profile G) :=
  P.sp p a b (t.S B w) (l.slotK B w f)

/-- Specialization of the generic interpolation kernel. -/
abbrev spKernel (p : Nat.Primes) (w a b : ℝ) (f : Profile G) :=
  P.sp p a b (t.T w) (l.kernel w f)

/-- Kernel on a reduction, imposing the slot conditions after reduction. -/
def actual (p : Nat.Primes) (w a b : ℝ) (f : Profile G) :
    Sb (P.reduce p a b (t.T w).obj) :=
  greatest (fun X ↦ ∀ B, X ≤ ((P.reduce p a b).map (t.ev B w)).pull (l.spSlotK p B w a b f))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
