module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar

/-!
# Year palette loops

A loop is our choice of a permanent pencil. We use it at two
faces and many layouts. This file is syntax and the existence
specification for horizontal transport of pairs of loops (one loop
at source, one at destination); see the other files here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Emission PIT Supply Probe Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V} {T : Theme I} {T' : Theme J}
    {σ : Type}

/-- Ruler independent of the choice even of which face we open on. -/
structure Looper (p : Port x T) (m : T.Records) (D : Daylot σ) where
  ruler : Ruler (p.bow m).M Idle (Line ℚ D.degree)

namespace Looper

variable {p : Port x T} {q : Port y T'} {m : T.Records} {n : T'.Records}
    {D : Daylot σ} {b : U.Branch V}
    (a : Looper p m D) (a' : Looper q n D)

@[instance_reducible]
def cup (f : Face) : Cup p m f (D.stencil f) D.degree :=
  ⟨a.ruler⟩

/-- Match of reels across a scope. This also transports all ticks.
See also `Zip`. -/
def Echo (c : Scope (p.bow m).rod b (q.bow n).rod) : Prop :=
  ∀ᶠ i in U.f, ∀ h, Emission.Match (c.foot i h).grade
    (a.ruler.reel.frame i ()) (fun j => a'.ruler.reel.frame j ())

/-- This loop is usable on face `f` for all the layouts in play,
and has the given width exactly (even before taking limits of year
widths). -/
structure Spans [Fintype σ] (f : Face) : Prop where
  good {L : Layout S} : L.Valid → Layout.R₀ ⊆ L.rolesTest → (a.cup f).Good L
  exact_year (t i) : (a.ruler.tag t).year i = (a.ruler.tag t).width

end Looper

/-- Issue a pair of loops at a face `f`, also spanning any
larger face where we have the year ages.
The one layout `L` here is the ordinary (big) layout, with minimum
tester roles. We allow different decks even for the different faces.
-/
class LooperLaw : Prop where
  issue {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V} {T : Theme I} {T' : Theme J}
    (p : Port x T) (q : Port y T') {m : T.Records} {n : T'.Records}
    {L : Layout S}
    (roles : L.rolesTest = Layout.R₀)
    {s : ℕ → ℕ} {f : Face}
    {σ : Type} [Fintype σ] {D : Daylot σ}
    (ok : D.Ok f s)
    {u : (p.years L).Buttons} {v : (q.years L).Buttons}
    {dx : Deck U} {dy : Deck V}
    (ax : (p.years L).Age U u s dx f m)
    (ay : (q.years L).Age V v s dy f n)
    {b : U.Branch V}
    {c : Calendar (p.years L) b (q.years L)}
    (st : c.Stable)
    (rp : ∀ᶠ i in U.f, (c.day i).Replicates (u i) v)
    (h : c.Match m n) :
    ∃ (a : Looper p m D) (a' : Looper q n D),
      (∀ ⦃F : Face⦄ ⦃d : Deck U⦄, f ⊆ F → (p.years L).Age U u s d F m → a.Spans F) ∧
      (∀ ⦃F : Face⦄ ⦃d : Deck V⦄, f ⊆ F → (q.years L).Age V v s d F n → a'.Spans F) ∧
      a.Echo a' (c.scope m n)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
