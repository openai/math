module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFace

/-!
# Large stars and formal face expansions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open Rope Shore P3.Stars

variable (B : Basin)
variable {S : Set Nat.Primes} {Y Z : Primary}
variable (x : Guarded S) (y : Entry S Y) (z : Entry S Z)

/-- The large-span pond. -/
abbrev fringes :=
  B.shortPond (fun _ : Unit => B.rudder) x.rim (fun _ => B.rudder_allowed) y

lemma fringes_laws : (B.fringes x y).Laws :=
  B.shortPond_laws ..

@[instance_reducible] def fringe : B.Rim ⥤ Restrict B.R S :=
  (B.fringes_laws x y).toLaws.system

@[instance_reducible] def fringeCoeff (f : Y ⟶ Z) :
    B.fringe x y ⟶ B.fringe x z :=
  (B.shortCoeff (fun _ : Unit => B.rudder) x.rim (fun _ => B.rudder_allowed)
    y z f).slice.toNat (B.fringes_laws x y).toLaws (B.fringes_laws x z).toLaws

lemma fringeCoeff_app (f : Y ⟶ Z) (s) :
    ((B.fringeCoeff x y z f).app s).under =
      (B.cCoeff f (B.bay s)).carry := rfl

lemma fringeCoeff_comp {V : Primary} (v : Entry S V) (f : Y ⟶ Z) (g : Z ⟶ V) :
    B.fringeCoeff x y v (f ≫ g) = B.fringeCoeff x y z f ≫ B.fringeCoeff x z v g :=
  NatTrans.ext (funext fun s => Restrict.ext
    (congrArg (fun u => u.app (B.bay s)) (B.ponds.map_comp f g)))

lemma fringeCoeff_add (f g : Y ⟶ Z) :
    B.fringeCoeff x y z (f + g) = B.fringeCoeff x y z f + B.fringeCoeff x y z g :=
  NatTrans.ext (funext fun s => Restrict.ext (B.pondCoeff_add f g (B.bay s)))

lemma fringeCoeff_zero :
    B.fringeCoeff x y z 0 = 0 := by simpa using (B.fringeCoeff_add x y z 0 0).symm


variable {C : Type*} [Category* C] [Abelian C]
variable (J : Restrict B.R S ⥤ C) [J.Additive]

lemma fringe_subdivision : Subdivision (B.fringe x y ⋙ J) :=
  ((B.fringes_laws x y).toLaws.map J).subdivision

variable [HasLimitsOfSize.{0,0} C]

/-- Formal faces on real axes. -/
@[instance_reducible] def foam : FaceLimit (B.fringe x y ⋙ J) :=
  FaceLimit.chosen B.rim_domain (B.fringe_subdivision x y J)

@[instance_reducible] def foamCoeff (f : Y ⟶ Z) :
    (B.foam x y J).diagram ⟶ (B.foam x z J).diagram :=
  (B.foam x y J).map (B.foam x z J) (Functor.whiskerRight (B.fringeCoeff x y z f) J)

@[reassoc] lemma coeff_lip (f : Y ⟶ Z) (n) :
    (B.reel.map (B.foamCoeff x y z J f)).f 1 ≫ B.lip (B.foam x z J) n =
      B.lip (B.foam x y J) n ≫ J.map ((B.fringeCoeff x y z f).app (B.cape n)) :=
  B.map_lip (B.foam x y J) (B.foam x z J) _ n


/-- Restricted expansion at recurrence horizon. -/
@[instance_reducible] def wrap : Expansion (B.expand x y J) where
  diagram := B.along ⋙ (B.foam x y J).diagram
  proj s h := (B.foam x y J).proj (B.inlet.star s) (Finset.map_subset_map.mpr h)
  __ := (B.foam x y J).rename B.inlet (domain _) B.rim_domain B.axes_eq (B.fringe_subdivision x y J)

lemma wrap_foam :
    (B.wrap x y J).diagram = B.along ⋙ (B.foam x y J).diagram := rfl

lemma wrap_reel :
    (B.wrap x y J).complex = B.reel.obj (B.foam x y J).diagram := rfl

def capeStep : (B.fringe x y).obj (B.cape 0) ⟶ (B.fringe x y).obj B.capeCell :=
  (B.fringe x y).map B.capeChange

lemma wrap_lip :
    (B.wrap x y J).select 1 ≫ (B.wrap x y J).probe 0 1 first =
      B.lip (B.foam x y J) 0 ≫ J.map (B.capeStep x y) := by
  rw [lip, assoc]
  exact (congrArg (_ ≫ ·) (B.point_map (B.foam x y J) 0 B.capeCell_face.ge)).symm

lemma wrap_epic
    [(lim (J := ℕᵒᵖ) (C := C)).PreservesEpimorphisms]
    (h : ∀ ⦃u v : Restrict B.R S⦄ (f : u ⟶ v), f.under.Crest → Epi (J.map f)) :
    (B.wrap x y J).Epic :=
  Expansion.epic_of_epic _ fun _ _ k => h _ (B.rrope_crest x y k)


variable {K : Restrict B.R S ⥤ C} [K.Additive]
variable {J} (τ : J ⟶ K)

@[instance_reducible] def foamMap :
    (B.foam x y J).diagram ⟶ (B.foam x y K).diagram :=
  (B.foam x y J).map (B.foam x y K) (Functor.whiskerLeft _ τ)

@[reassoc] lemma foamCoeff_foamMap (f : Y ⟶ Z) :
    B.foamCoeff x y z J f ≫ B.foamMap x z τ =
      B.foamMap x y τ ≫ B.foamCoeff x y z K f := by
  rw [foamCoeff, foamMap, ← FaceLimit.map_comp, foamMap, foamCoeff, ← FaceLimit.map_comp]
  exact congrArg ((B.foam x y J).map (B.foam x z K))
    (NatTrans.ext (funext fun s => τ.naturality _))

@[reassoc] lemma foam_lip (n) :
    (B.reel.map (B.foamMap x y τ)).f 1 ≫ B.lip (B.foam x y K) n =
      B.lip (B.foam x y J) n ≫ τ.app _ :=
  B.map_lip (B.foam x y J) (B.foam x y K) _ n

open SharedCat

lemma wrap_map :
    (B.wrap x y J).morph (B.wrap x y K) ((B.rrope x y).mapped τ).slice =
      Functor.whiskerLeft B.along (B.foamMap x y τ) :=
  FaceLimit.map_rename (B.foam x y J) B.inlet (domain _) B.rim_domain B.axes_eq
    (B.fringe_subdivision x y J) (B.foam x y K) (B.fringe_subdivision x y K)
    (Functor.whiskerLeft _ τ)

lemma wrap_map_reel :
    (cube ℕ).cochainMap ((B.wrap x y J).morph (B.wrap x y K) ((B.rrope x y).mapped τ).slice) =
      B.reel.map (B.foamMap x y τ) :=
  congrArg ((cube ℕ).cochainMap) (B.wrap_map x y τ)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
