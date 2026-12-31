module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandRate
public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs
public import OAI.NumberTheory.Langlands.Place.Weight

/-!
# Paper 1, height of the short interval — specification

Compare realization:ordinarydata and (price:band, price:formula). We use log-frequency interval (x,y] and
branch color g = σ⁻¹, and specify predicates **directly**, as indicators
in the entropy geometry of the ordinary factorial alphabet. The digit
test says: the reducer of the generic predicate *emits* to the lattice
of the digit congruence along the centered digit map, i.e. it sits in
the kernel of the map to the model quotient.

In fact we require equality of that kernel and surjectivity (at **all**
primes). We express this by the universal property of the kernel —
emission is tested on every predicate in a local window — and equality
of the two colengths. This avoids committing to any particular chosen
representation category for the local predicate intervals. The duration
is tested at the origin; an interval with any other start uses exactly
the same test (simultaneous temperature translation).

For uniqueness we test against finite-height predicates of the same
codimension satisfying just **containment** along *any one* place
and arbitrarily large durations (precision allowed to depend).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open EN OrdFrame

abbrev Views (F : GField) :=
  ∀ (p : Nat.Primes), AbovePrime F p → (F →+* Cp p)

/-- Family of embeddings inducing the respective places. -/
def Views.OK {F : GField} (ι : Views F) : Prop :=
  ∀ p v x, ‖ι p v x‖ = v.1.toPlace.abv x

/-- Predicate in the indicated interval. -/
def InSegment {K : LabelKit} {G : Geo K} (A : ALab K) (H : ℝ) (y : State G A.lab) : Prop :=
  Caps A y 0 H ∧ Emits A y y

/-- Generic predicate (cut). -/
def IsCut {K : LabelKit} {G : Geo K} (A : ALab K) (x : State G A.lab) : Prop :=
  InSegment A 1 x ∧ lon x = dist x 0 ^ 2

variable {o : OrdFrame} {F : GField}

/-- Use the digit model (same rate as the world). -/
abbrev Cameras (W : World o.kit (FinPlace F)) :=
  ∀ (p : Nat.Primes) (v : AbovePrime F p), Meters.OrdinaryModel o p (W.loc v.1)

namespace Band

variable (ι : Views F) {W : World o.kit (FinPlace F)} (M : Cameras W)
  (b : Bin F) (m : o.Axes) (w : o.Width)

/-- Any digit precision beyond the cutoff indicated in the box definition. -/
def Precision (p : Nat.Primes) (H : ℝ) (U : o.Width) : Prop :=
  U.Pure p ∧ b.precision p H < U.w

/-- Cost in the short-interval theorem. -/
def price : ℝ :=
  m.ρ * b.ω * (w.w + b.h * Price.bandRate F b.ℓ)

/-- Reduction at duration H, in depth interval [0,H]. -/
abbrev reduce (W : World o.kit (FinPlace F)) {A}
    (x : State W.gen A) (v : FinPlace F) (H : ℝ) :=
  W.sun v (dilate H x)

section
variable (p : Nat.Primes) (v : AbovePrime F p) (H : ℝ) (U : o.Width)

/-- The congruence kernel on the digit label. -/
def digit : State (W.loc v.1) (vecLab F m U).lab :=
  (M p v).read (vecRep F m U) (slot (ι p v) m U b.profile H)

/-- Congruence on the tape label. -/
def Congruent (y : State (W.loc v.1) (vecLab F m w).lab) : Prop :=
  Emit _ (readMap F m w U) y (digit ι M b m p v H U)

/-- The full kernel is the reduction. -/
structure FullKernel (x : State W.gen (vecLab F m w).lab) : Prop where
  precise : Precise U (slotIdeal (ι p v) b.profile 0 H)
  valid : (o.digit p (vecRep F m U)).valid (slot (ι p v) m U b.profile H)
  sub : InSegment (vecLab F m U) H (digit ι M b m p v H U)
  size : lon (digit ι M b m p v H U) = H * (m.ρ * b.μ)
  segment : InSegment (vecLab F m w) H (reduce W x v.1 H)
  length : lon (reduce W x v.1 H) = H * (m.ρ * b.μ)
  kernel {y} : InSegment (vecLab F m w) H y →
    (Congruent ι M b m w p v H U y ↔ Emits (vecLab F m w) y (reduce W x v.1 H))

end

/-- Candidate with the codimension and (weak) containment test. -/
structure Candidate (y : State W.gen (vecLab F m w).lab) : Prop where
  cut : IsCut (vecLab F m w) y
  codim : lon y = m.ρ * b.μ
  finite : W.height y < ⊤
  passes : ∃ p v, ∀ T : ℝ, ∃ H > T, ∃ U, Precision b p H U ∧
    Congruent ι M b m w p v H U (reduce W y v.1 H)

/-- The cutting predicate of the theorem. -/
structure Solution (x : State W.gen (vecLab F m w).lab)
    : Prop extends Candidate ι M b m w x where
  cost : W.height x = price b m w
  bound : W.height x ≤ ↑(m.ρ * b.ω *
    (w.w + b.h * (Real.log (NumberField.rootDiscr F) / 2 + 100 * Real.log (2 / b.ℓ))))
  congruences (p v H) : 0 < H → ∀ U, Precision b p H U → FullKernel ι M b m w p v H U x
  unique (y) : Candidate ι M b m w y → y = x

/-- Interval specification inside an ordinary entropy geometry. -/
structure Intervals : Prop where
  rate (A) : W.gen.rate A = o.labScale.rate A
  weight (v) : W.wt v = v.toPlace.weight
  model (p v) : (M p v).Valid 1
  precisions (b : Bin F) (p H) : ∃ U : o.Width, Precision b p H U
  interval (b : Bin F) (m : o.Axes) (w : o.Width) :
    b.h * Real.log 2 < w.w → ∃ x, Solution ι M b m w x

end Band
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
