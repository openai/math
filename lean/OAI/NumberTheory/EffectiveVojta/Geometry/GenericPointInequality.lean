module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValuationSubrings
public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Height inequality at a generic point

Each local cost records one logarithmic term per place of the internal
number field. At a place above a fixed rational place, `trim` discards
bounded errors. At a moving place it leaves each term unchanged.

`FrameCost` compares local heights with a frame of the line bundle.
`ContactCost` bounds the contribution of places centered in the divisor.
The height and contact tests produce costs satisfying these conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X : Scheme.{0}}

/-- Nonnegative local cost covering each moving place centered in the boundary. -/
structure ContactCost (x : X.pt (M.ty F)) (D : Set X) (c : M.Cost F) : Prop where
  nonneg : 0 ≤ c
  step_le (v : M.Place F) (hv : v.Moving) (z : X.pt v.O)
      (hz : z.map (algebraMap v.O (M.ty F)) = x) (h : z.support ∈ D) :
    v.step ≤ c v

/-- Matches the log of a local frame, after trimming. -/
def FrameCost (x : X.pt (M.ty F)) (L : X.Line) (g : M.Cost F) : Prop :=
  ∀ (v : M.Place F) (z : X.pt v.O), z.map (algebraMap v.O (M.ty F)) = x →
    ∀ (u : X.Rawˣ), L.RegAt z.support u.val →
      v.trim (g v) = v.trim (M.logAbs (x.eval u) v)

/-- Height obtained by averaging local prices. -/
def AdelicPrice (x : X.pt (M.ty F)) (L : X.Line) (h : M.R) : Prop :=
  ∃ g : M.Cost F, M.mean g = h ∧ FrameCost x L g

/-- Sheaf version. -/
def Price (x : X.pt (M.ty F)) (L : X.Modules) (h : M.R) : Prop :=
  ∀ {A : X.Line}, Vojta.Comparison.Represents A L → AdelicPrice x A h

variable (M F)

/-- Bound for the log canonical height at a generic point of bounded degree. -/
def GenericPointInequality : Prop :=
  ∀ (_hdeg : ∃ n : ℕ, M.degree F ≤ n)
    {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [IsProper π] [Smooth π] [IsIntegral X]
    {D : X.IdealSheafData} (_hD : Vojta.HasNormalCrossings D)
    {A : X.Modules} (_hline : Vojta.IsLine A) (_hb : Vojta.Big π A)
    {x : X.pt (M.ty F)} (_hx : x.support = genericPoint X)
    {p q : M.R} (_hp : Price x (Vojta.FixedRank.logCanonicalBundle π D) p) (_hq : Price x A q)
    {c} (_hc : ContactCost x D.support c) {ε : ℚ} (_he : 0 < ε)
    {r : M.R} (_hr : Unlimited r ∨
      (0 < topologicalKrullDim X ∧ ∃ n : ℕ, -(n : M.R) ≤ r)),
    p ≤ M.mean c + M.disc F + ε * q + r

end OAI.NumberTheory.EffectiveVojta.Geometry
