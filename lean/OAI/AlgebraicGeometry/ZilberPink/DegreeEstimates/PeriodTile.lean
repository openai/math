module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition
public import OAI.AlgebraicGeometry.ZilberPink.Period.Pair
public import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile

/-!
# Tiles with period systems

Input, from the geometric bridge, to the period-based endpoint
argument and listing algorithm, for *Effective Zilber–Pink*.

We work with a criterion on period systems (`Qualification`)
on the base chart that lets us use the availability theory, also
on powers. For preparing the geometry toward meeting the criterion,
one can further separate what happens on a few basic cases
("atoms") from the closure under binary products (see `Pairs`).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence.Groups
open scoped _root_.Topology

/-- The property on atoms to be allowed for the family argument. -/
abbrev Qualification := {i : FI} → AffineSystem i → Prop

/-- Binary stability of the property. -/
def Pairs (Q : Qualification) : Prop :=
  ∀ {i j k : FI} (X : AffineSystem i) (Y : AffineSystem j) (e : k ≃ (i ⊕ j)),
    X.Good → Y.Good → Q X → Q Y → Q (X.pair (k := k) Y e)

abbrev keys (i : FI) (m : ℕ) : FI := .of (Fin m × i)

def unzip (i : FI) (m n : ℕ) : keys i (m + n) ≃ keys i m ⊕ keys i n :=
  (finSumFinEquiv.symm.prodCongr (.refl _)).trans (.sumProdDistrib _ _ _)

/-- AffineSystem on the powers (indexed starting at zero for power 1). -/
def reprise (i : FI) (X : AffineSystem (keys i 1)) :
    (n : ℕ) → AffineSystem (keys i (n+1))
  | 0 => X
  | n+1 => (reprise i X n).pair X (unzip i (n+1) 1)

structure Tuned (T : Tile) {r : ℕ} (X : AffineSystem (T.ipow r)) : Prop where
  base : X.base = T.base r
  rank (s : X.H.Mark) : mtRank (X.V.fiber s) = T.a {X.place s}
  cm (s : X.H.Mark) :
    T.special r {X.place s} ↔ IsMulCommutative (X.V.fiber s).mt
  germ (x : T.Pow r) (hx : T.special r {x}) (f : T.Pow r → ℂ) (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ y in 𝓝 x, T.special r {y} → f y = 0) :
    ∀ᶠ y in 𝓝[T.base r] x, f y = 0
  weightCondition : MumfordTate.WeightCondition X

def Ready (Q : Qualification) (T : Tile) : Prop :=
  ∃ X : AffineSystem (T.ipow 1), X.Good ∧ X.HasTate ∧ Q X ∧
    ∀ n, Tuned T (reprise T.I X n)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
