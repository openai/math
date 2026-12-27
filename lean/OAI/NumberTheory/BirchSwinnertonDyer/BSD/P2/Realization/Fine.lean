module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MasksCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector.SectorPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained

/-!
# Fine-sector laws

Suppression promises, valid once the sectors are fine enough.
By comparison to literal slots.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P3 Jets P4.Masks Filter

private lemma below {F : Level} {z : Place F} {v} {y : PlaceOver v}
    (hy : y ∈ (Sector.ofPlace F z v).U) : z.below ℚ = v :=
  Sector.places_below (S := Sector.ofPlace F z v) ⟨y,hy,hy⟩

variable (R : Realization) [R.World] (x : ℝ) (n : ℕ) [NeZero n]
variable (s : PencilSlot) (hs : s.P.Fit) {I J : Type}

include hs in
lemma deck_regular (T : Table s.P s.a I) :
    (T.deck s).Regular (R.theatre x n) := fun _ => R.regular x n _ hs

abbrev deckChart (T : Table s.P s.a I) := (R.deck_regular x n s hs T).chart

variable {T : Table s.P s.a I} {T' : Table s.P s.a J}
variable [Fintype I] [Fintype J]
variable (h : T.Valid) (h' : T'.Valid) (v : Place ℚ)
include h

lemma eventually_light :
    ∀ᶠ F : Level in atTop, ∀ z : Place F, ∀ _ ∈ (Sector.ofPlace F z v).U,
      (R.deckChart x n s hs T (Sector.ofPlace F z v)).Light := by
  filter_upwards [eventually_geared (.single s hs) R.factorial h]
  rintro F ⟨P,rfl,⟨G⟩⟩ z y hy
  exact Plate.light (R.trained x n) G h (below hy)

include h'

lemma eventually_hits :
    ∀ᶠ F : Level in atTop, ∀ z : Place F, ∀ y ∈ (Sector.ofPlace F z v).U,
      ∀ i j d, T.Collides y.val.abs i (T'.pt j) (T'.dep j) d →
      (R.deckChart x n s hs T (Sector.ofPlace F z v)).Hits
        (R.deckChart x n s hs T' (Sector.ofPlace F z v)) i j d := by
  let A := Program.single s hs
  filter_upwards [Plate.eventually_plate A () h, Plate.eventually_plate A () h']
  rintro F ⟨P,rfl⟩ ⟨Q,rfl⟩ z y hy i j d h
  have r := R.trained x n
  let W := r.local A (below hy)
  exact (P.pairing (P.reg r) W).hits (Q.pairing (Q.reg r) W)
    (P.hits _ Q (show y.val.res F = z from hy) h)

lemma eventually_tracks :
    ∀ᶠ F : Level in atTop, ∀ z : Place F, ∀ y ∈ (Sector.ofPlace F z v).U,
      ∀ A B d c η, T.Coupled T' y.val.abs A B d c η →
      (R.deckChart x n s hs T (Sector.ofPlace F z v)).Tracks
        (R.deckChart x n s hs T' (Sector.ofPlace F z v)) A B d c η := by
  let A := Program.single s hs
  filter_upwards [Plate.eventually_plate A () h, Plate.eventually_plate A () h']
  rintro F ⟨P,rfl⟩ ⟨Q,rfl⟩ z y hy a b d c η h
  have r := R.trained x n
  let W := r.local A (below hy)
  exact (P.pairing (P.reg r) W).tracks (Q.pairing (Q.reg r) W)
    (P.positive _ _) (Q.positive _ _) (P.tracks _ Q (show y.val.res F = z from hy) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
