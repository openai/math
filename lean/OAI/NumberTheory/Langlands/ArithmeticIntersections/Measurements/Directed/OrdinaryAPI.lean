module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.FinalAPI
public import OAI.NumberTheory.Langlands.OCRealization

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Arith

/-- All designated places for F. -/
abbrev placesOf (B : Base) (F : LField) : Set B.R.Place := Set.range (B.place F)

class OrdinaryPricesAPI : Prop where
  /-- Needed kit types are available (results do not require particular choices). -/
  equipment {B : Base} [Full B.R] (ho : B.Ordinary) (F : LField) :
    SlopeTensor B.R ∧ (placesOf B F).Pairwise Arith.Place.Coprime ∧
    Nonempty (∀ v : placesOf B F, v.val.Central)
  partialPrices {B : Base} [Full B.R] (ho : B.Ordinary)
      (sep : ∃ _ : LengthComplete B.R.N, Separating B.R.N)
      (F : LField) (W : Set B.R.Place) (h : W ⊆ placesOf B F)
      (N : Type) [Finite N] [Nontrivial N]
      [SlopeTensor B.R] [∀ v : W, v.val.Central] : HasPrices W N

theorem OrdinaryPricesAPI.prices [OrdinaryPricesAPI] {B : Base} [Full B.R] (ho : B.Ordinary)
      (sep : ∃ _ : LengthComplete B.R.N, Separating B.R.N)
      (F : LField) (N : Type) [Finite N] [Nontrivial N]
      [SlopeTensor B.R] [∀ v : placesOf B F, v.val.Central] :
    HasPrices (placesOf B F) N :=
  OrdinaryPricesAPI.partialPrices ho sep F _ (Set.Subset.refl _) N

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
