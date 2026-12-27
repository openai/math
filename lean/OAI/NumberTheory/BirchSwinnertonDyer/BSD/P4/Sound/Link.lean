module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Ocean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrictLamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect

/-!
# Link the lamp to arithmetic

The source of an integral column in strict comparisons is the Lamp
object. Here it is identified as the realization of a singleton depth
sequence. Formula at every precision via the wiring comparison.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Sound
open P3.Raw Depth Log

variable {C : Context} (D : Sheet C) (p : Nat.Primes)

abbrev coreLamp : RawDepth C.R :=
  (RCat.core _ _).obj D.lamp

structure Link where
  tower : (powerTower p ⋙ D.W) ≅ (streamTower C.R p).obj (coreLamp D)
  hom (n : ℕᵒᵖ) :
    tower.hom.app n = (D.litAt ((powerTower p).obj n)).hom ≫
      (streamAcoustic C.R p n).core.hom.app D.lamp

opaque link : Link D p := {
  tower := Functor.isoWhiskerLeft (powerTower p) D.lit ≪≫ (streamCore C.R p).app D.lamp
  hom n := by
    rw [← streamCore_hom]
    rfl
}

/-- Identify the unit column source at a precision. -/
abbrev lkAt (n : ℕᵒᵖ) :
    D.W.obj ((powerTower p).obj n) ≅ (streamAt C.R p n).obj (coreLamp D) :=
  (link D p).tower.app n

lemma lkAt_hom (n : ℕᵒᵖ) :
    (lkAt D p n).hom = (D.litAt ((powerTower p).obj n)).hom ≫
      (streamAcoustic C.R p n).core.hom.app D.lamp :=
  (link D p).hom n

/-- Identify the lamp with the realization of the arithmetic unit column source. -/
def lk : lamp p D.W ≅ (ocean C.R p).obj (coreLamp D) :=
  lim.mapIso (link D p).tower

@[reassoc] lemma lk_π (n : ℕᵒᵖ) :
    (lk D p).hom ≫ limit.π ((streamTower C.R p).obj (coreLamp D)) n =
      lamp.π p D.W n.unop ≫ (lkAt D p n).hom :=
  limMap_π _ _

lemma lk_map_π {X : RawDepth C.R} (f : coreLamp D ⟶ X) (n : ℕᵒᵖ) :
    (lk D p).hom ≫ (ocean C.R p).map f ≫ limit.π ((streamTower C.R p).obj X) n =
      lamp.π p D.W n.unop ≫ (lkAt D p n).hom ≫ (streamAt C.R p n).map f := by
  erw [limMap_π ((streamTower C.R p).map f), lk_π_assoc]
  rfl

lemma spread_lkAt {D E : Sheet C} (h : D ≤ E) (n : ℕᵒᵖ) :
    (lkAt D p n).hom ≫ (streamAt C.R p n).map ((RCat.core _ _).map (Sheet.spread h)) =
      (Sheet.inc h).app _ ≫ (lkAt E p n).hom := by
  erw [lkAt_hom, lkAt_hom, Sheet.inc_litAt_assoc, Category.assoc]
  exact congrArg ((D.litAt _).hom ≫ ·)
    ((streamAcoustic C.R p n).core.hom.naturality (Sheet.spread h)).symm

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
