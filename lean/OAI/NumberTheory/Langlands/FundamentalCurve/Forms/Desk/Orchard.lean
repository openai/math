module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.GoodHeat.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

/-!
# Orchards in physical recovery

At any state we consider the physical probe on its ring. Assume the inverse
enlargement action can be the root of a measured grove. Assume further that
each grade of this grove is again realized as action via mapping the state to a
state, without disturbing row placements disjoint from some small support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open CategoryTheory Shadow Measured

variable {k : Type} [Field k] (X : Desk k) (S : X.B.State)

abbrev state := CommAlgCat.of k S.R

abbrev put : X.R ⟶ X.state S := CommAlgCat.ofHom S.incl

abbrev observe : X.state S →ₐ[k] X.D.R :=
  (Pi.evalAlgHom k _ X.a).comp S.values

@[implicit_reducible] def see : Probe (X.state S) where
  L := X.D.R
  act := X.observe S
  meter := X.meter

/-- A grade is physically represented if realized in a state after mapping, with
unchanged spectator column. -/
def Realizes (ρ : (X.see S).total →ₐ[k] X.D.R) : Prop :=
  ∃ (T : X.B.State) (f : X.state S ⟶ X.state T),
    (∀ x, X.observe T (f x) = ρ ((X.see S).inc x)) ∧
    ∃ p : X.B.Rows, X.row p ≫ X.put S ≫ f = X.row p ≫ X.put T

structure Orchard where
  H : Type
  grove : Grove (X.see S).total H
  ρ : H → (X.see S).total →ₐ[k] X.D.R
  root : H
  base : ρ root = (X.see S).eval
  rat (g) : X.meter.Rational (ρ g)
  size (g x) : grove.size g x = X.s.rank (ρ g x)
  ann (g x) : x ∈ grove.ann g ↔ ρ g x = 0
  full {g h} (r : grove.Reach g h) (x) : IsUnit (ρ g x) → IsUnit (ρ h x)
  heat : GoodHeat grove (fun g => (Reading.fixed (ρ g)).price X.meter)
  realize (g) : X.Realizes S (ρ g)

/-- Availability of orchards. -/
def Planted : Prop := ∀ S, Nonempty (X.Orchard S)
