module

public import OAI.NumberTheory.EffectiveVojta.Problem
public import Mathlib.Computability.Partrec

/-!
# Uniform computation of exceptional equations and height bounds

In both specifications a single partial-recursive solver works for every
geometric realization of its input. Membership in the result implies
termination. `Problem.Solved` uses the specified heights, contact data
and field of definition. Theorem A bundles both specifications with
existence of encodings and the geometric and arithmetic normalizations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

-- The standard Primcodable instance on Input is large (nested products/lists).
set_option synthInstance.maxSize 1000

/-- The algorithm computing the exceptional set **and** constant. -/
def UniformSolver : Prop :=
  ∃ f : Input →. Cut × ℤ, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      ∃ e C, (e, C) ∈ f u ∧ 0 < C ∧ P.Solved α e C

/-- The algorithm with **arbitrary** integer constant as an extra input, for
positive dimension. -/
def PrescribedConstantSolver : Prop :=
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C

open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open HomogContact (Primitive PrimitiveScale)

/-- Some accompanying setup, encoding coverage and well-definedness. -/
structure Foundations : Prop where
  /-- Includes geometric HasNormalCrossings criterion and canonical line. -/
  variety {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ sp K) [IsProper π] [IsIntegral X] :
    OAI.NumberTheory.Vojta.FixedRank.VarietyFacts π
  patches {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ sp K) [IsProper π] (U : X.affineOpens) :
    ∃ p : Patch π, p.U = U.1
  /-- Encodings available. -/
  coverage (P : Problem) :
    ∃ α u, P.Encoded α u
  equation (P : Problem) (α : P.K) (q : Patch P.π) (p : Poly)
      {F : Type} [Field F] [Algebra P.K F] (x : Pt P.π F) :
    supp x.val ∈ P.exception α q p ↔
      (supp x.val ∈ q.U → p.eval (algebraMap P.K F α) (q.coord ⟨x.val⟩) = 0)
  field (P : Problem) (x : AlgPt P.π) :
    Nonempty (FieldOfDefinition x) ∧ Subsingleton (FieldOfDefinition x)
  height {X : Scheme.{0}} (g : Generator X)
      {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (x : X.pt F) :
    (g.valueLists x).Nonempty ∧
    ∀ ys ∈ g.valueLists x, (∃ z ∈ ys, z ≠ 0) ∧ g.height x = coordHeight ys
  /-- Absolute logarithmic projective height, also obtained using the
  Mathlib formula in any containing number field. -/
  normalization {F : Type} [Field F] [NumberField F] (ys : List F)
      {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] (i : F →+* L) :
    coordHeight (ys.map i) = Height.logHeight ys.get / Module.finrank ℚ F
  finite (P : Problem) {F : Type} [Field F] [NumberField F]
      (x : P.X.pt F) (hx : x.support ∉ P.D.support) :
    Set.Finite {w | P.contact.hit x w}
  reduction (P : Problem) (m : ModelContact P.π P.D.support)
      {F : Type} [Field F] [NumberField F] (x : P.X.pt F) (w : FinPlace F)
      (hw : w.comap (P.π.pt x).toRingHom ∉ m.S) :
    ∃! y : m.Y.pt (dvr w), y.map (dvr w).subtype = m.j.pt x
  homogeneous (P : Problem) (m : HomogContact P.π P.D.support)
      {F : Type} [Field F] [NumberField F] (x : P.X.pt F) (w : FinPlace F)
      (hw : w.comap (P.π.pt x).toRingHom ∉ m.S) :
    let r := (P.π.pt x).toRingHom
    let v := w.valuation F
    (∃ u, m.embedding.Rep x u ∧ Primitive v u) ∧
    (∀ p ∈ m.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a) ∧
    (∀ u, m.embedding.Rep x u → Primitive v u →
      ∀ a : MvPolynomial (Fin m.embedding.n) P.K → F,
      (∀ p ∈ m.equations, p ≠ 0 → PrimitiveScale v r p (a p)) →
      (m.hit x w ↔ ∀ p ∈ m.equations, p ≠ 0 → v (a p * p.eval₂ r u) < 1))

/-- Effective truncated Vojta inequality. -/
structure EffectiveTruncatedHeightInequality : Prop where
  solve : UniformSolver
  prescribed : PrescribedConstantSolver
  foundations : Foundations

end OAI.NumberTheory.EffectiveVojta
