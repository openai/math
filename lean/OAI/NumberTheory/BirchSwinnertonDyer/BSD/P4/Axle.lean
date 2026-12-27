module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Fringe

/-! # Transporting coefficients through the recurrence projection -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4

namespace Rope
variable {P : Config} {C D : Type*} [Category* C] [Category* D]

lemma Lines.Inter.whisker {X Y : Sys P C} {R S : ℤ → C} {L : Lines X R} {M : Lines Y S}
    {f : X ⟶ Y} {g : ∀ n, R n ⟶ S n} (h : L.Inter M f g)
    (F : C ⥤ D) :
    (L.map F).Inter (M.map F) (f.map F) (fun n => F.map (g n)) where
  give n i := by
    dsimp only [Lines.map, Sys.Hom.map]
    rw [← F.map_comp, ← F.map_comp, h.give]
  take n i := by
    dsimp only [Lines.map, Sys.Hom.map]
    rw [← F.map_comp, ← F.map_comp, h.take]
end Rope

namespace Basin
open Rope Shore P3.Stars SharedCat P3.Paired

variable (B : Basin) {S : Set Nat.Primes} {Y Z : Primary}
variable (x : Guarded S) (y : Entry S Y) (z : Entry S Z)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Restrict B.R S ⥤ C) [J.Additive]

/-- Coefficient map on restricted recurrence. -/
abbrev enterCoeff (f : Y ⟶ Z) : B.enter x y ⟶ B.enter x z :=
  (B.enters x).map (X := ⟨_,y⟩) (Y := ⟨_,z⟩) ⟨f⟩

/-- Coefficient map on the paired complex. -/
abbrev enterMap (f : Y ⟶ Z)
    (T : Sums ((B.enter x y).map J).R) (U : Sums ((B.enter x z).map J).R) :
    ((B.enter x y).map J).complex' T ⟶ ((B.enter x z).map J).complex' U :=
  Pair.complexMap' T U (Pair.mapHom J (B.enterCoeff x y z f))

variable [HasLimitsOfSize.{0,0} C]

lemma wrap_coeff (f : Y ⟶ Z) :
    (B.wrap x y J).morph (B.wrap x z J) ((B.rropeCoeff x y z f).map J).slice =
    Functor.whiskerLeft B.along (B.foamCoeff x y z J f) :=
  FaceLimit.map_rename (B.foam x y J) B.inlet (domain _) B.rim_domain B.axes_eq
    (B.fringe_subdivision x y J) (B.foam x z J) (B.fringe_subdivision x z J)
    (Functor.whiskerRight (B.fringeCoeff x y z f) J)

lemma wrap_coeff_reel (f : Y ⟶ Z) :
    (cube ℕ).cochainMap ((B.wrap x y J).morph (B.wrap x z J)
      ((B.rropeCoeff x y z f).map J).slice) =
      B.reel.map (B.foamCoeff x y z J f) :=
  congrArg ((cube ℕ).cochainMap) (B.wrap_coeff x y z J f)

/-- Recurrence comparison, naturally in coefficients. -/
@[reassoc]
lemma project_coeff (f : Y ⟶ Z) (h : (B.wrap x y J).Epic) (k : (B.wrap x z J).Epic)
    (T : Sums ((B.enter x y).map J).R) (U : Sums ((B.enter x z).map J).R) :
    B.project x y J _ h T ≫ B.enterMap x y z J f T U =
      B.reel.map (B.foamCoeff x y z J f) ≫ B.project x z J _ k U := by
  rw [← B.wrap_coeff_reel]
  exact (B.predicts x y J _ h T).naturality (B.predicts x z J _ k U)
    (Pair.mapHom J (B.enterCoeff x y z f)) ((B.rlines_inter x y z f).whisker J)

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
