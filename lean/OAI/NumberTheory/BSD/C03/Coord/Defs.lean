module

public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.BSD.C03.Form.Twist

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC
open Lit

structure Coord (A : AC) [A.Tensor] (Ω : Amb) where
  U : Ultrafilter ℕ+
  large : (U : Filter ℕ+) ≤ dlarge
  obj : Space → A.Bundle
  map {X Y : Space} (f : X.Mat Y) : (obj X).fiber ⟶ₒ (obj Y).fiber
  neutral (X) : (obj X).Neutral
  map_one (X) : map 1 = (obj X).fiber.id
  map_add {X Y : Space} {f g : X.Mat Y} : f.Good Ω → g.Good Ω →
    map (f + g) = map f + map g
  map_mul {X Y Z : Space} {g : Y.Mat Z} {f : X.Mat Y} : g.Good Ω → f.Good Ω →
    map (g * f) = map g ∘ₒ map f
  len_range {X Y : Space} {f : X.Mat Y} : f.Good Ω → len (map f).range = f.rank U

  unitIso : obj .unit ≅ᵦ A.unit
  tensIso (X Y : Space) : obj (X.tens Y) ≅ᵦ obj X ⊗ᵦ obj Y
  tens_nat {X X' Y Y' : Space} {f : X.Mat X'} {g : Y.Mat Y'} : f.Good Ω → g.Good Ω →
    (tensIso X' Y').fiber.hom ∘ₒ map (f.tens g) =
    map f ⊗ₕ map g ∘ₒ (tensIso X Y).fiber.hom
  assoc (X Y Z : Space) :
    (obj X).fiber.id ⊗ₕ (tensIso Y Z).fiber.hom ∘ₒ (tensIso X (Y.tens Z)).fiber.hom ∘ₒ
      map (.reindex (fun _ => Equiv.prodAssoc ..)) =
    (Obj.assoc _ _ _).hom ∘ₒ (tensIso X Y).fiber.hom ⊗ₕ (obj Z).fiber.id ∘ₒ
      (tensIso (X.tens Y) Z).fiber.hom
  braid (X Y : Space) :
    (tensIso Y X).fiber.hom ∘ₒ map (.reindex (fun _ => Equiv.prodComm ..)) =
    (Obj.braid _ _).hom ∘ₒ (tensIso X Y).fiber.hom
  unitLeft (X : Space) :
    map (.reindex (fun _ => Equiv.punitProd _)) =
    (Obj.unitLeft _).hom ∘ₒ unitIso.fiber.hom ⊗ₕ (obj X).fiber.id ∘ₒ
      (tensIso .unit X).fiber.hom
  unitRight (X : Space) :
    map (.reindex (fun _ => Equiv.prodPUnit _)) =
    (Obj.unitRight _).hom ∘ₒ (obj X).fiber.id ⊗ₕ unitIso.fiber.hom ∘ₒ
      (tensIso X .unit).fiber.hom

  line : Budget Ω → A.Form A.G.unit
  line_mono : Monotone line
  line_zero : line 0 = A.unit.form
  line_add (d e) : line (d + e) = (line d).twist (line e)
  mass_line (d) : (line d).mass = d.degree
  line_join {d e : Budget Ω} (h : d ⊔ e = 0) :
    ∃ (f : (line d).bundle ⟶ᵦ A.unit) (g : (line e).bundle ⟶ᵦ A.unit),
      f.fiber = A.G.unit.id ∧ g.fiber = A.G.unit.id ∧ f.obj.range ⊔ g.obj.range = ⊤
  integral {X Y : Space} {f : X.Mat Y} {d : Budget Ω} :
    X.grade = Y.grade → f.Cost d →
    (obj X).Integral ((line d).tw (obj Y)) (map f)

namespace Coord

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω)

abbrev tw (d : Budget Ω) (B : A.Bundle) : A.Bundle := (c.line d).tw B

end Coord
end OAI.NumberTheory.BSD.AC
