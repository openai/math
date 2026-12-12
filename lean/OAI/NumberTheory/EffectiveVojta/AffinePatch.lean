module

public import OAI.NumberTheory.EffectiveVojta.PolynomialCodes
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart

/-! # Finite equation formats: affine charts

The geometric `Patch` is an affine open with a coordinate tuple generating
its coordinate ring. This is just `AChart` with coordinates numbered. We use
the same stalk family (`Raw`) notation for sections; see
`Transcendence.Geo.Point.Identification` for the dictionary with Mathlib
sections (`Corr`, `corr_gen`). Regular stalk families on the patch are
exactly ordinary sections there (we don't care about values elsewhere).

* Input: arity and a list of polynomial equations for the patch. We need
  them correct only as equations for points over extension fields; e.g.
  ordinary defining equations always work.
* Output: specify the patch and one polynomial equation on it; include
  the rest (the entire complement of the patch). This equation format
  presents a closed set without requiring equations on any other patch.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X : Scheme.{0}} {R : Type} [CommRing R]

/-- Affine patch with coordinates. -/
structure Patch (π : X ⟶ Sp R) where
  U : X.Opens
  aff : IsAffineOpen U
  n : ℕ
  z : Fin n → X.Raw
  reg (i : Fin n) : X.RegOn U (z i)
  gen : AChart.Gen π z U

namespace Patch
variable {π : X ⟶ Sp R} (P : Patch π)

abbrev chart : AChart π where
  U := P.U
  aff := P.aff
  I := Fin P.n
  z := P.z
  reg := P.reg
  gen := P.gen

abbrev eval : MvPolynomial (Fin P.n) R →+* X.Raw := P.chart.eval

variable {A : Type} [CommRing A] [IsLocalRing A]

abbrev ev (x : X.pt A) : Fin P.n → A := P.chart.ev x

/-- Usual coordinates for points with support in the patch. -/
def coord (x : X.pt A) : List A := List.ofFn (P.ev x)

end Patch

variable {K : Type} [Field K] {π : X ⟶ Sp K}

/-- Input patch code: arity, equations. -/
abbrev EqPatch := ℕ × List Poly

/-- Solution predicate on coordinate tuples. -/
def EqPatch.Holds (q : EqPatch) {F : Type} [Field F] (β : F) (xs : List F) : Prop :=
  xs.length = q.1 ∧ ∀ p ∈ q.2, Poly.eval p β xs = 0

/-- Input patch equations: what it means that these work. -/
def EqPatch.Encodes (q : EqPatch) (α : K) (P : Patch π) : Prop :=
  q.1 = P.n ∧ ∀ {F : Type} [Field F] [Algebra K F] (xs : List F),
    q.Holds (algebraMap K F α) xs ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ P.U ∧ P.coord x = xs

/-- Complement of the output exceptional set (where the one output equation
is false, i.e. the specified polynomial doesn't vanish, in the patch). -/
def Patch.outside (P : Patch π) (α : K) (p : Poly) : X.Opens :=
  P.U ⊓ X.unitOpen (P.eval (p.val α P.n))

end OAI.NumberTheory.EffectiveVojta
