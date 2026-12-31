module

public import OAI.NumberTheory.Langlands.DSeries.DSeriesDef
public import OAI.NumberTheory.Langlands.DG.Pi
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.DGCat.Reindex

/-!
# Bounded ultraproducts: input

See `UltraDef` for the quotient and price, and `UltraAPI` for properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG Filter

/-- Parameters defining a bounded ultraproduct. First take the full
subcategory (`pre`) of families satisfying `Bulk`, then Verdier localize
at those also satisfying `Neg`.

When multiple prices are wanted on the same ultraproduct, use the
same `K : BUP U C` and different series matching it. For a single
price one can e.g. just take `BUP.now U C P`.

`priced` defaults to True. Set it to False for a quotient not required
to be priceable. -/
structure BUP {I : Type} (U : UFrame I) (C : I → DGCat.{0}) where
  Bulk : (∀ i, (C i).Obj) → Prop
  Neg : (∀ i, (C i).Obj) → Prop
  priced : Prop := True

namespace BUP

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)

/-- The dg category before localization. -/
def pre : DGCat.{0} := (DGCat.pi C).reindex (Subtype.val (p := K.Bulk))

def inc : Strict K.pre (DGCat.pi C) := (DGCat.pi C).reindexι _

def eval (i : I) : Strict K.pre (C i) := (DGCat.piProj C i).comp K.inc

def kernel (X : K.pre.Obj) : Prop := K.Neg X.1

abbrev Series (U : UFrame I) (C : I → DGCat.{0}) [∀ i, Stable (C i)] :=
  DSeries U (fun i => (C i).triCat)

abbrev Prices (C : I → DGCat.{0}) [∀ i, Stable (C i)] :=
  ∀ i, Price (C i).triCat

abbrev series (U : UFrame I) {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : Prices C) :
    Series U C :=
  DSeries.now _ _ P

variable [∀ i, Stable (C i)]

/-- A match with a priceable ultraproduct. -/
structure Matches (s : Series U C) : Prop where
  priced : K.priced
  bulk ⦃X⦄ : K.Bulk X ↔ s.Bulk X
  neg ⦃X⦄ : K.Bulk X → (K.Neg X ↔ s.Neg X)

abbrev MatchesNow (P : Prices C) : Prop := K.Matches (series U P)

/-- Default setup for a bounded ultraproduct of a series. -/
def ofSeries (s : Series U C) : BUP U C where
  Bulk := s.Bulk
  Neg := s.Neg

lemma matches_ofSeries (s : Series U C) : (ofSeries s).Matches s :=
  ⟨True.intro, fun _ => .rfl, fun _ _ => .rfl⟩

variable (U C)

/-- Default setup for a bounded ultraproduct of ordinary prices. -/
def now (P : Prices C) : BUP U C := ofSeries (series U P)

lemma matches_now (P : Prices C) : (now U C P).MatchesNow P := matches_ofSeries _

/-- Larger setup, phase bounded but no mass bound. -/
def large (P : Prices C) : BUP U C where
  Bulk X := ∃ a b, ∀ᶠ i in U.f, (P i).Ioc a b (X i)
  Neg := (series U P).Neg
  priced := False

end BUP

end OAI.NumberTheory.Langlands
