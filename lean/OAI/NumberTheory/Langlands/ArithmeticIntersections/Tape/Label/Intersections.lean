module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Paper 1: intersections

Statement types for `transfer:interpolation` (including dual formulation)
and `transfer:local`. Arithmetic lengths are the raw ones, i.e. multiplicity
times normalized lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open Profile TimeGroup Arith Set _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The integrand in B, using distribution μ of h. -/
def billDensity (p : Nat.Primes) (μ : Measure G) (f : Profile G)
    (j : ℕ+) (z : TimeGroup G) :=
  scale z * f z * ∫ h, f (z * (Multiplicative.ofAdd (logPrime p), h) ^ j.val) ∂μ

/-- B conditional on a return law. -/
def bill (p) (μ) (f : Profile G) :=
  logPrime p * ∑' j, ∫ z, billDensity p μ f j z ∂kappa G

/-- Haar volume of c intersected with d translated back by h^j. -/
def matchVolume (c d : Set G) (j : ℕ+) (h : G) :=
  (haarProb G).real (c ∩ (fun g => g * h ^ j.val) ⁻¹' d)

variable (l : t.Label G) (m : PrimeMotion P G) (r : Reversal R S)

/-- Opposite cut to the kernel. -/
def X (w : ℝ) (f : Profile G) : (r.bundle (t.T w)).Cut :=
  r.cut (l.kernel w f)

/-- Dual specialized cut at p with reflected place. -/
def spX {p} {v : S.Place} (reflected : r.Reflects (P.place p) v) (w a b : ℝ) (f : Profile G) :=
  (reflected.spec (P.spec p)).sp a b (r.bundle (t.T w)) (l.X r w f)

structure Interpolation : Prop where
  rank {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    rk (l.kernel w f) = t.mult * max (w-f.mass) 0
  generic {S : Arith} (r : Reversal R S) {w : ℝ} (f g : Profile G) (fit : (f ⊔ g).mass ≤ w) :
    l.X r w f ⊓ l.X r w g = l.X r w (f ⊓ g)

/-- Bound on both thickness and absolute time (only where nonzero). -/
def InBox (M : ℝ) (f : Profile G) :=
  ∀ z : TimeGroup G, f z ≠ 0 → f z ≤ M ∧ |z.1.toAdd| ≤ M

/-- Four-bill identity through all sufficiently wide widths and long windows.
Thresholds can be chosen depending only on p and a common bound. -/
def Intersections : Prop :=
  ∀ (p : Nat.Primes) (M : ℝ),
    ∃ w₀ > 0, ∃ d₀ > 0, ∀ w, w₀ ≤ w → ∀ a b, d₀ ≤ b-a →
      ∀ {R S : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
        {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
        [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : PrimeMotion P G},
      l.Phase m → p ∈ m.retained →
        ∀ f g : Profile G, InBox M f → InBox M g →
        ∀ (r : Reversal R S) (v : S.Place) (reflected : r.Reflects (P.place p) v),
          let sp := l.spX r reflected w a b
          let B := bill p (m.law p)
          sp (f ⊓ g) ≤ sp f ⊓ sp g ∧
            rk (sp f ⊓ sp g) - rk (sp (f ⊓ g)) =
              t.mult * (B (f ⊔ g) - B f - B g + B (f ⊓ g))

/-! ## Same conclusions in primal coordinates -/

structure PrimalInterpolation : Prop where
  rank {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    rk (l.kernel w f) = t.mult * max (w-f.mass) 0
  generic {w : ℝ} (f g : Profile G) (fit : (f ⊔ g).mass ≤ w) :
    l.kernel w f ⊔ l.kernel w g = l.kernel w (f ⊓ g)

/-- Four-bill identity, primal (specialize the kernels themselves;
the corresponding dual window is at the negated thresholds). -/
def PrimalIntersections : Prop :=
  ∀ (p : Nat.Primes) (M : ℝ),
    ∃ w₀ > 0, ∃ d₀ > 0, ∀ w, w₀ ≤ w → ∀ a b, d₀ ≤ b-a →
      ∀ {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
        {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
        [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : PrimeMotion P G},
      l.Phase m → p ∈ m.retained →
        ∀ f g : Profile G, InBox M f → InBox M g →
          let K := l.spKernel p w a b
          let B := bill p (m.law p)
          K f ⊔ K g ≤ K (f ⊓ g) ∧
            rk (K (f ⊓ g)) - rk (K f ⊔ K g) =
              t.mult * (B (f ⊔ g) - B f - B g + B (f ⊓ g))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
