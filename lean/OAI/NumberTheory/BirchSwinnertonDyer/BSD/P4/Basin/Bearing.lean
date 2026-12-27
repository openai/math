module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Refrain

/-! # Coefficients on the arithmetic residue truncations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Basin

open Rec Shore Rect

variable (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

lemma hubCoeff_follows (n) :
    (deckWing (B.lanePilot Y n)).Follows (deckWing (B.lanePilot Z n))
      (B.hubCoeff D₀ f n).deck :=
  (B.legal_hubCoeff D₀ f n).deck

local notation "RY" => Loom.stack (B.refrain Y)
local notation "RZ" => Loom.stack (B.refrain Z)
local notation "CY" => Loom.cuff (B.refrain Y)
local notation "CZ" => Loom.cuff (B.refrain Z)

def bearingBand (n i) : ((CY).band n).K i ⟶ ((CZ).band n).K i :=
  (small B.R).map (Wing.Follows.map (B.hubCoeff_follows f n) i)

lemma bearingBand_eq (n) {i : Slab} (h : i.lo ≤ i.hi) :
    B.bearingBand f n i = (small B.R).map ((B.legal_hubCoeff D₀ f n).dmap h) :=
  congrArg (small B.R).map (Wing.Follows.map_eq (B.hubCoeff_follows f n) h)

@[reassoc] lemma bearingBand_move (n i j) :
    B.bearingBand f n i ≫ ((CZ).band n).move i j =
      ((CY).band n).move i j ≫ B.bearingBand f n j := by
  have h := congrArg (small B.R).map (Wing.Follows.move (B.hubCoeff_follows f n) i j)
  rw [Functor.map_comp, Functor.map_comp, Panel.map_move, Panel.map_move] at h
  exact h

def bearingLamp (n) : (CY).lamp n ⟶ (CZ).lamp n :=
  match n with
  | .ofNat 0 => (earth B.R).map (B.pool.mapJ f)
  | .ofNat (_+1) => 0
  | .negSucc _ => 0

def bearingMap (s n) : ((RY).slot s).lane n ⟶ ((RZ).slot s).lane n :=
  ((CY).hem s n).bin.map ((CZ).hem s n).bin (B.bearingLamp f n)
    (B.bearingBand f n ⟨r₀.ν,s⟩)

@[reassoc] lemma bearing_fst (s n) :
    B.bearingMap f s n ≫ ((CZ).hem s n).fst = ((CY).hem s n).fst ≫ B.bearingLamp f n :=
  ((CY).hem s n).bin.map_fst ..

@[reassoc] lemma bearing_snd (s n) :
    B.bearingMap f s n ≫ ((CZ).hem s n).snd =
      ((CY).hem s n).snd ≫ B.bearingBand f n ⟨r₀.ν,s⟩ :=
  ((CY).hem s n).bin.map_snd ..

@[reassoc] lemma inl_bearing (s n) :
    ((CY).hem s n).inl ≫ B.bearingMap f s n = B.bearingLamp f n ≫ ((CZ).hem s n).inl :=
  ((CY).hem s n).bin.inl_map ..

@[reassoc] lemma inr_bearing (s n) :
    ((CY).hem s n).inr ≫ B.bearingMap f s n =
      B.bearingBand f n ⟨r₀.ν,s⟩ ≫ ((CZ).hem s n).inr :=
  ((CY).hem s n).bin.inr_map ..

@[reassoc] lemma lie_bearing (s) :
    ((RY).lie s).hom ≫ B.bearingMap f s 0 =
      (earth B.R).map (B.pool.mapJ f) ≫ ((RZ).lie s).hom :=
  B.inl_bearing f s 0

@[reassoc] lemma bearing_move (s t n) :
    B.bearingMap f s n ≫ (RZ).move s t n = (RY).move s t n ≫ B.bearingMap f t n := by
  apply ((CZ).hem t n).hom_ext
  · rw [assoc, Cuff.fst, bearing_fst, assoc, bearing_fst, Cuff.fst_assoc]
  · rw [assoc, Cuff.snd, bearing_snd_assoc, assoc, bearing_snd, Cuff.snd_assoc]
    exact congrArg (_ ≫ ·) (B.bearingBand_move f n ⟨r₀.ν,s⟩ ⟨r₀.ν,t⟩)

def bearingDia (s i) : ((RY).slot s).term i ⟶ ((RZ).slot s).term i :=
  ((RY).slot s).dia ((RZ).slot s) (B.bearingMap f s) i

@[reassoc] lemma bearing_slide (s t i) :
    B.bearingDia f s i ≫ (RZ).slide s t i = (RY).slide s t i ≫ B.bearingDia f t i := by
  simp only [bearingDia, Stack.slide, Slots.dia_dia, bearing_move]

/-- Range for strict compatibility of the compressed residue
**edge**, as opposed to just residue differentials.

* Equal height ensures a single delay for projection through Spots.
* Or, vanishing target (as encountered in the marking extension).
-/
def Aligned (Y Z : Primary) : Prop :=
  Y.height = Z.height ∨ ∀ s n, IsZero (((B.refrain Z).stack.slot s).lane n)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
