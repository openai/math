module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.Vertical

/-! # Paper 2, vertical input on rational symmetric widths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

/-- Rational symmetric widths. -/
def realWidths {d : Type} : Set (Width d) :=
  {W | ∀ i j, (W.val i j).im = 0}

variable [Division]
variable {I : Type} {U : UFrame I} {S : Arith} {d : Type} [Fintype d]

/-- Recovery: UI + comparison at each width; recovered graph at each
arrow. Only on the indicated widths (other entries in the raw input
diagram can be junk). -/
def LandsOn {R : I → Arith} (p : Passage U R S) (D : Set (Width d))
    (X : ∀ i, RelDiagram d (R i)) (A : Diagram d S.B) : Prop :=
  ∃ b : ∀ W ∈ D, Bridge p (fun i => X i W) (A W),
    ∀ {W V} (h : W ∈ D) (k : V ∈ D) (f : Division.Arrow W V),
      (b W h).Lifts (b V k) (fun i => (X i).rel f) (A.map f)

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G}
variable (X : Raise I m false d) (p : Passage U (fun _ => R) S) (s : Scalar S)

open Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

/-- Landing as elliptic family in ambient bundles, semistable of rank
one and slope prescribed by the translated score (at each symmetric width). -/
structure Blooms (z : I → TimeGroup G) (t : TimeGroup G) (A : Diagram d S.B) : Prop where
  lands : LandsOn p realWidths (X.moved z) A
  horizontal : s.Horizontal A
  firm {W} : W ∈ realWidths → Bundle.Firm (R := S) (A W) (t.scale * X.r W)

/-- Input validity. Here only need the unit germ; see reference condition. -/
structure Seed : Prop where
  zero : X.r 0 = 0
  unit : ∃ A, Blooms X p s (fun _ => 1) 1 A

abbrev asVector (x : d → GaussRat) := GaussRat.toComplex ∘ x

/-- Horizontal reference with prescribed continuous pairing. We allow
any reference family in the limit (no presentation condition). -/
structure Reference (x : d → GaussRat) (v : s.H) (a : TimeGroup G → ℝ) : Prop where
  family : ∃ B : Diagram Unit S.B, s.Horizontal B ∧ s.vec B 1 = v
  continuous : Continuous a
  pair {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t))
      (compact : IsCompact (closure (Set.range z))) :
    ∃ A, Blooms X p s z t A ∧ ⟪s.vec A (asVector x), v⟫_ℝ = a t

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
