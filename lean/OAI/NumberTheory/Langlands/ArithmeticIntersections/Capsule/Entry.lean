module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Direct entry criterion for phase systems

This optional entry point is especially for
readers checking hypotheses of the introduction results. In particular:

* Use the direct finite-test conditions of `Common` (e.g., you can put
  your own evaluation spaces in).
* You can use `kernel` (also to check `Separation`) without reading its
  definition: `Prescription` pins it down by the elementary rectangular
  conditions themselves plus the rank continuity estimate.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Arith Filter _root_.MeasureTheory Set TimeGroup
open scoped Ac Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]


/-- Calibration by rectangular strips, together with the degree
convention for the cost. -/
def Prescription (l : t.Label G) : Prop :=
  ∀ w : ℝ, 0 ≤ w →
    let K := l.kernel w
    (∀ (B : Box L) (s : Set G) (hs : MeasurableSet s),
      K (B.bar hs) = (t.evG B w).pull (l.cell B w sᶜ)) ∧
    (∀ f g, K (f ⊔ g) = K f ⊓ K g) ∧
    (∀ f g, R.rank (K f ⊔ K g).obj - R.rank (K f ⊓ K g).obj ≤
      t.mult * ∫ z, |f z - g z| ∂kappa G) ∧
    ∀ f, (t.T w).d (K f) = -((t.mult : EReal) * l.source.height w f)

/-- A.e. version using ξ as a limit of costs; doesn't assume regularity. -/
def Separation (l : t.Label G) : Prop :=
  ∀ C U : Set G, IsCompact C → IsOpen U → C ⊆ U →
    ∃ δ > 0, ∀ x, 0 < x → x ≤ δ →
      ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
        ∀ B : Box L, B.band.len = x →
          ∃ (f : Profile G) (ξ : ℝ),
            LowerSemicontinuous f.toFun ∧
            B.interiorBar C ≤ᵐ[kappa G] f.toFun ∧
            f.toFun ≤ᵐ[kappa G] B.interiorBar U ∧
            Tendsto (fun w => -(t.T w).d (l.kernel w f) * ((t.mult⁻¹ : ℝ) : EReal) -
              (↑(w * f.moment) : EReal)) atTop (𝓝 (ξ : EReal)) ∧
            ξ ≤ B.band.lower * B.age * c B.age

/-- Local directness and crossing law with external evaluations. -/
structure Returns (l : t.Label G) (p : Nat.Primes) (D : Lens (P.place p)) (h : D.Ω → G) :
    Prop where
  valid : D.Valid
  continuous : Continuous h
  direct (B w) {a b s} : a ≤ b → MeasurableSet s →
    l.spCell p B w a b s ⊓ l.spCell p B w a b sᶜ = ⊥
  crossing {j B C} (w) {a b s} (e : D.Ω) :
    Cross p j B C a b → MeasurableSet s →
      let X := (t.cross p B C w a b).push (l.spCell p B w a b ((· * h e ^ j) ⁻¹' s))
      let Y := l.spCell p C w a b s
      D.len e (X ⊔ Y).obj = D.len e Y.obj

/-- Criterion for raw arithmetic data. The phase system it supplies uses
our chosen evaluation spaces. The last lines identify it back on yours. -/
def Criterion [Coherent R] (l : t.Label G) : Prop :=
  Tilts R → t.Valid → l.Valid →
    Ambient R ∧
    Prescription l ∧
    (t.Full → Separation l →
      ∀ (D : (p : Nat.Primes) → Lens (P.place p))
        (h : (p : Nat.Primes) → (D p).Ω → G)
        (s : Set Nat.Primes),
        s ⊆ t.uses → IsSparse sᶜ →
        (∀ p ∈ s, Returns l p (D p) (h p)) →
        HorizonLaw (s.indicator (fun p => ((D p).law.map (h p)))) →
        ∃ m : PrimeMotion P G, l.Phase m ∧ m.retained = s ∧
          ∀ p ∈ s,
            m.law p = (D p).law.map (h p) ∧
            ∃ g : (D p).Ω → P.Eval p, Continuous g ∧ Function.Surjective g ∧
              MeasurePreserving g (D p).law (P.law p) ∧
              (∀ e, (g e).len = (D p).len e) ∧ (m.h p) ∘ g = h p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
