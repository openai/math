module

public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.SbFactor

/-! The abstract localization on a generic all-width family used here. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}}

def i₀ (A : Diagram d G) (W : Width d) (u : d → GaussRat) : Mor (A W) (A (W + twice u)) :=
  A.map (Division.sqS W u)

def i₁ (A : Diagram d G) (W : Width d) (u : d → GaussRat) : Mor (A W) (A (W + twice u)) :=
  A.map (Division.sqT W u)

abbrev pinc (A : Diagram d G) (W : Width d) (u : d → GaussRat) :=
  bip.lift (i₀ A W u) (i₁ A W u)

abbrev pquo (A : Diagram d G) (W : Width d) (u : d → GaussRat) :=
  bip.desc (-i₁ A W u) (i₀ A W u)

variable [Abel G]

/-- Localization data for `A`. The sections trivializing a positive
width give isomorphisms on shifts. After inverting those one gets
more morphisms. Need only the properties below: a fraction description
and splittings of the square pencils. -/
structure Patch (A : Diagram d G) where
  short (W u) : ShortExactA (pinc A W u) (pquo A (W + twice u) u)
  has : {W V : Width d} → Mor (A W) (A V) → Prop
  sec {W V} (f : Division.Arrow W V) : has (A.map f)
  id (W) : has (aid (A W))
  neg {W V} {f : Mor (A W) (A V)} : has f → has (-f)
  seq {W V U} {f : Mor (A W) (A V)} {g : Mor (A V) (A U)} :
    has f → has g → has (f ≫ₐ g)
  frac {W V} {f : Mor (A W) (A V)} : has f →
    ∃ (U : Width d) (g : Division.Arrow W U) (h : Division.Arrow V U),
      (A.map h).IsIso ∧ f ≫ₐ A.map h = A.map g
  retract (W u) : ∃ f g, has f ∧ has g ∧ pinc A W u ≫ₐ bip.desc f g = aid _
  split (W u) : ∃ f g, has f ∧ has g ∧ bip.lift f g ≫ₐ pquo A W u = aid _

/-- A family of cuts invariant in the localized diagram.
Here is a definition independent of which localization is used. -/
structure Invariant (A : Diagram d G) (K : ∀ W, Sb (A W)) : Prop where
  sec {W V} (f : Division.Arrow W V) : (A.map f).Sends (K W) (K V)
  rev {W V} (f : Division.Arrow W V) (h : (A.map f).IsIso) :
    h.iso.inv.Sends (K V) (K W)

/-- Extendible at width W. -/
def InvAt (A : Diagram d G) (W) (K : Sb (A W)) : Prop :=
  ∃ L, Invariant A L ∧ L W = K

variable {A : Diagram d G}

/-- Stability under all localized morphisms in one presentation. -/
def Patch.Stable (r : Patch A) (K : ∀ W, Sb (A W)) : Prop :=
  ∀ ⦃W V⦄ ⦃f : Mor (A W) (A V)⦄, r.has f → f.Sends (K W) (K V)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
