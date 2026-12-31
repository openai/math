module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch

/-!
# Common stock extensions

Part of the provenance specification.
Here: desks in one ambient palette, and two-stage comparisons.
Desk authenticity will be supplied separately.

"Desk": a deck of supplies with annual records;
can be used for various visible faces.
"Roll": predicate selecting approved desks.
A single-card desk ("pad") specified by
one face (names), tempo, card tag and annual records.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}

/-- Roll for a given palette, on a given frame.
Which stocks approved. -/
abbrev Roll (S : Theme I) (U : UFrame I) := Deck U → S.Records → Prop

/-- Approved single-card. -/
def Board (L : Roll S U) (i : S.Pad U) :=
  L {i.card} i.data

variable {K : Ac.{0}} [Tensor K]

/-- Basic part of desk contract; `Age` warrants the category
at direct mode and access to APIs. -/
def ValidRoll (L : Roll S U) (x : Years K S) (p : x.Buttons) (s : ℕ → ℕ)
    (F : Face) : Prop :=
  ∀ {d m}, L d m → d.Under F ∧
    ∀ {G : Face}, G.Nonempty → d.Covers G → x.Age U p s d G m

variable [Serre.Available.{0}] (D : Depot K) (x : Years K S)

open scoped Classical

variable (L : Roll S U) (G : Face)

/-- One link on the same visible face:
extend to common supplies with unit ratio,
then contract onto later card. -/
structure Link (i j : S.Pad U)
    (f : (D.hub x G i).C ⟶ (D.hub x G j).C) : Prop where
  src : Board L i
  dst : Board L j
  sub : i.pal ⊆ j.pal
  step : i.tempo.Step j.tempo
  fresh : i.name ≠ j.name
  visible : G.Nonempty
  inside : G ⊆ i.pal
  through : ∃ m, L {i.card, j.card} m ∧
    Theme.Records.Augment U G i.data G m 1 ∧
    Theme.Records.Augment U G j.data G m 1 ∧
    IsIso (D.incl U x G j.data m) ∧
    f ≫ D.incl U x G j.data m = D.incl U x G i.data m

/-- Across the track. Two links. By design of hybrid, if
the two tempos are equal, all tempos are equal. -/
def Via (i j : S.Pad U)
    (f : (D.hub x G i).C ⟶ (D.hub x G j).C) : Prop :=
  ∃ (viaHub : S.Pad U) (a : (D.hub x G i).C ⟶ (D.hub x G viaHub).C)
    (b : (D.hub x G viaHub).C ⟶ (D.hub x G j).C),
    viaHub.pal = i.pal ∧ viaHub.tempo = hybrid i.tempo j.tempo ∧
    Link D x L G i viaHub a ∧ Link D x L G viaHub j b ∧
    f = a ≫ b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
