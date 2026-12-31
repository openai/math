module

public import OAI.NumberTheory.Langlands.WinDefs
public import Mathlib.Data.EReal.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Arithmetic systems of ranked cameras

Paper 7, Wave, "Arithmetic axioms" through "Integral maps".
We use the manuscript's equivalent formulation in terms of specializations of generic
subobjects with intersection defect (angle inequality); the height on flags is recovered
from indicator degrees by Lovász extension.

`R : AR n` for positive weights n on the measured places I. We allow non-neutral rows
(e.g. subquotients); degree bounded above, possibly minus infinity, finite total.
`R.Flat` says all rows are neutral, i.e. degrees ≤ 0 with total zero.
Shift structure separately in `AR.Stationary`.

The row/symbol category R.C need not contain all integral arrows. In fact the only
equivariance of degree we ask explicitly is for its isomorphisms. Additivity and
supermodularity then give integrality for the arrows. It can be enlarged to include
subquotients with finite degree endpoints and all integral arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Arithmetic system. -/
structure AR {I : Type} (n : I → ℝ) where
  n_pos : ∀ v, 0 < n v
  C : Ac.{0}
  G : Ac.{0}
  L : I → Ac.{0}
  [abelG : Abel G]
  [measuredG : Measured G]
  [completeG : LengthComplete G]
  [abelL (v : I) : Abel (L v)]
  [measuredL (v : I) : Measured (L v)]
  [completeL (v : I) : LengthComplete (L v)]
  gen : AF C G
  win : ∀ v, AF C (Win (L v))
  win_law : ∀ v X, Win.Law (win v X) (len G (gen X))
  sp : ∀ v {X}, Sb (gen X) → ∀ a b, Sb (win v X a b)
  sp_strict : ∀ v {X} (U : Sb (gen X)), Win.Strict (win v X) (sp v U) ((len G).sb U)
  sp_natural : ∀ v {X Y} (f : Mor X Y) {U : Sb (gen X)} {V : Sb (gen Y)},
    (gen.map f).push U ≤ V → ∀ a b, (((win v).map f).seg a b).push (sp v U a b) ≤ sp v V a b
  d : ∀ X, Sb (gen X) → EReal
  d_bdd : ∀ X, ∃ r : ℝ, ∀ U, d X U ≤ r
  d_usc : ∀ X U (r : ℝ), d X U < r → ∃ ε > 0, ∀ V, (len G).sbDist U V < ε → d X V < r
  d_bot : ∀ X, d X ⊥ = 0
  d_top_ne_bot : ∀ X, d X ⊤ ≠ ⊥
  d_bip : ∀ X Y (U : Sb (gen X)) V,
    d (bip X Y) ((gen.bipIso X Y).inv.push (U.prod V)) = d X U + d Y V
  d_iso : ∀ {X Y} (e : IsoA X Y) U, d Y ((gen.map e.hom).push U) = d X U
  angle : ∀ X U V (s : Finset I) (a b : I → ℝ),
    d X U + d X V + ((∑ v ∈ s, n v *
      ((len (L v)).sb (sp v U (a v) (b v) ⊓ sp v V (a v) (b v)) -
        (len (L v)).sb (sp v (U ⊓ V) (a v) (b v)))) : ℝ)
    ≤ d X (U ⊔ V) + d X (U ⊓ V)

namespace AR

attribute [instance] abelG measuredG completeG abelL measuredL completeL
attribute [simp] d_bot

variable {I : Type} {n : I → ℝ} (R : AR n)

/-- Neutrality of all rows. -/
structure Flat : Prop where
  d_nonpos : ∀ X U, R.d X U ≤ 0
  d_top : ∀ X, R.d X ⊤ = 0

/-- Real degree of row. -/
def deg (X : R.C) : ℝ := (R.d X ⊤).toReal

/-- Intersection defect. -/
def defect (v : I) {X} (U V : Sb (R.gen X)) (a b : ℝ) : ℝ :=
  (len (R.L v)).sb (R.sp v U a b ⊓ R.sp v V a b) -
    (len (R.L v)).sb (R.sp v (U ⊓ V) a b)

end AR

end OAI.NumberTheory.Langlands
