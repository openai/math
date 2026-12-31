module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Intensity
public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.Profile.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

/-!
# The contact ideal

Origin: Paper 2 `fc:O9:ideal`. We construct this **before** individual
window evaluations or points. Functions are always
real-valued representatives (congruence a.e. follows on the positive
integrable cone).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Nonnegative continuous compactly supported test off the puncture. -/
structure Profile.ContactTest (b : Profile G) : Prop where
  continuous : Continuous b
  off : 1 ∉ tsupport b

namespace ArithmeticIntersections.PrimeMotion

open Profile Arith
open scoped ENNReal

variable {R : Arith} {P : PrimePlaces R} [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (m : PrimeMotion P G)

structure TracksIdeals (I : (TimeGroup G → ℝ) → R.Ideal)
    {L : ℝ} {t : Tape P L} (l : t.Label G) : Prop where
  erode {w : ℝ} {A B b : Profile G} :
    l.RegularLsc A → l.RegularLsc B → A.mass < w →
    b.ContactTest → B.Covers (grow A.shadow b.shadow) →
    l.mark w A B ≤ (I b).act _
  cap {w : ℝ} {H A B b : Profile G} :
    l.BraidOK w H A B → b.ContactTest → b.Covers (upper A B) →
    (I b).act _ ≤ (l.slots.braid w H A B).range
/-- Ideals have prescribed mass, are additive, track all phase tapes with the same
motions, and respect weighted inversion. -/
structure IsContactIdeal (I : (TimeGroup G → ℝ) → R.Ideal) : Prop
    extends IdealLaw m.intensity I where
  tracks {L : ℝ} {t : Tape P L} (l : t.Label G) :
    l.Speaks m → TracksIdeals I l
  check (b : Profile G) :
    b.ContactTest → I b.adjoint = I b

/-- Contact ideal map (for Lie levels). -/
def contactIdeal : (TimeGroup G → ℝ) → R.Ideal :=
  Classical.epsilon m.IsContactIdeal

/-- Depth of a contact ideal seen in an evaluation. -/
def contactDepth {v : R.Place} (e : v.Eval) (b : TimeGroup G → ℝ) : ℝ≥0∞ :=
  e.loss (m.contactIdeal b).quot

def FiniteDepth (v : R.Place) : Prop :=
  ∀ (e : v.Eval) (b : Profile G), b.ContactTest → m.contactDepth e b < ∞

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands
