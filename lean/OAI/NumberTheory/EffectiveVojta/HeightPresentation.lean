module

public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Heights from generating sections

Evaluate sections in a basis of the pullback fibre. The absolute logarithmic
projective height is independent of the basis. A presentation of a line
bundle gives its height as a difference of two such heights.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

/-- A line bundle equipped with a finite list of generating global sections.
At each point at least one germ spans, equivalently the germs jointly span
(since the stalk is rank one free over a local ring). -/
structure Generator (Y : Scheme.{0}) where
  L : Y.Modules
  line : IsLine L
  n : ℕ
  s : Fin n → Γ(L, ⊤)
  gen (y : Y) : ∃ i, Generates L (s i) y trivial

variable {Y : Scheme.{0}}

/-- Presentation of a line bundle as a difference pos - neg of generated
ones (additive notation). -/
structure Presentation (L : Y.Modules) where
  pos : Generator Y
  neg : Generator Y
  presents : Nonempty (tensor L neg.L ≅ pos.L)

section
variable (G : Generator Y) {R : Type} [CommRing R] (y : Y.pt R)

/-- Values of the generating sections in a fibre basis. -/
def Generator.values (e : FixedRank.Fibre G.L y.hom ≃ₗ[R] R) : Fin G.n → R :=
  fun i => e (FixedRank.value (G.s i) y.hom le_rfl)

/-- The allowed lists of coordinates. -/
def Generator.valueLists : Set (List R) :=
  {vs | ∃ e, vs = List.ofFn (G.values y e)}

end

variable {F : Type} [Field F] [CharZero F]

/-- Absolute logarithmic projective height of a list of algebraic numbers,
independent of field. See `Transcendence.Arith.AlgHeight`. Use only for
algebraic fields. -/
def coordHeight (vs : List F) : ℝ :=
  OAI.NumberTheory.Transcendence.Arith.projectiveHeight vs.get

/-- Absolute logarithmic projective height, using a choice of coordinates.
For algebraic fields only. -/
def Generator.height (G : Generator Y) (y : Y.pt F) : ℝ :=
  coordHeight (Classical.epsilon (· ∈ G.valueLists y))

/-- Presented height, for algebraic fields. -/
def Presentation.height {L : Y.Modules} (P : Presentation L) (y : Y.pt F) : ℝ :=
  P.pos.height y - P.neg.height y

end OAI.NumberTheory.EffectiveVojta
