module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Allowable diagrams in the ambient

For restriction along a set D of tokens. A Scene (satisfying Laws)
lets us mark objects and specify *allowed* arrows between marked objects.

* An object token in D gives a mark on the object.
* We can combine marks along units, tensor products and generic fiber.
* Arrow tokens in D correspond to allowed arrows. Witness tokens
  (for tensor products, etc.) in D correspond to allowed identifications.

In the club-many case, a mark just means membership in D,
and similarly allowed arrows are D-arrows. For Maneuver, marks will consist
of frames and allowance means compatibility. This language lets us work in
the ambient for tensor coherence, while avoiding strict tensor assumptions.

-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R : Arith}

structure Scene (D : Set R.Token) where
  Tag {s : Side} : s.cat R → Type
  seed {s X} : Token.obj s X ∈ D → Tag X
  prod {s : Side} {X Y : s.cat R} : Tag X → Tag Y → Tag (X ⊗ₒ Y)
  unit (s : Side) : Tag (tUnit (s.cat R))
  fiber {X} : @Tag .c X → @Tag .g (R.η X)
  Ok {s : Side} {X Y : s.cat R} : Tag X → Tag Y → Mor X Y → Prop

namespace Scene

variable {D : Set R.Token} (v : Scene D)

abbrev CTag := @Scene.Tag R D v .c
abbrev GTag := @Scene.Tag R D v .g


@[mk_iff]
structure Laws : Prop where
  identity {s} {X} {x : @v.Tag s X} : v.Ok x x (aid _)
  zero {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} : v.Ok x y 0
  neg {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {f} : v.Ok x y f → v.Ok x y (-f)
  add {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {f} : v.Ok x y f → ∀ {g}, v.Ok x y g → v.Ok x y (f+g)
  comp {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {Z} {z : @v.Tag s Z} {f} :
    v.Ok x y f → ∀ {g}, v.Ok y z g → v.Ok x z (f ≫ₐ g)
  mono {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {Z} {z : @v.Tag s Z} {g} :
    v.Ok y z g → g.Monic → ∀ {f}, v.Ok x z (f ≫ₐ g) → v.Ok x y f
  epi {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {Z} {z : @v.Tag s Z} {f} :
    v.Ok x y f → f.Epic → ∀ {g}, v.Ok x z (f ≫ₐ g) → v.Ok y z g
  tensor {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y}
      {Z} {z : @v.Tag s Z} {W} {w : @v.Tag s W} {f} :
    v.Ok x y f → ∀ {g}, v.Ok z w g → v.Ok (v.prod x z) (v.prod y w) (f ⊗ₐ g)
  assoc {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} {Z} {z : @v.Tag s Z} :
    v.Ok (v.prod (v.prod x y) z) (v.prod x (v.prod y z)) (tAssoc ..).hom
  braid {s} {X} {x : @v.Tag s X} {Y} {y : @v.Tag s Y} :
    v.Ok (v.prod x y) (v.prod y x) (tBraid ..).hom
  left {s} {X} {x : @v.Tag s X} : v.Ok (v.prod (v.unit s) x) x (tLUnit _).hom
  right {s} {X} {x : @v.Tag s X} : v.Ok (v.prod x (v.unit s)) x (tRUnit _).hom
  map {X} {x : v.CTag X} {Y} {y : v.CTag Y} {f} :
    v.Ok x y f → v.Ok (v.fiber x) (v.fiber y) (R.η.map f)
  map_mul {X} {x : v.CTag X} {Y} {y : v.CTag Y} :
    v.Ok (v.prod (v.fiber x) (v.fiber y)) (v.fiber (v.prod x y)) (R.ηT.mul ..).hom
  map_unit : v.Ok (v.unit .g) (v.fiber (v.unit .c)) R.ηT.unit.hom
  arr {s X} {x : Token.obj s X ∈ D} {Y} {y : Token.obj s Y ∈ D} {f} :
    v.Ok (v.seed x) (v.seed y) f ↔ Token.arr s f ∈ D
  prod {s X} {x : Token.obj s X ∈ D} {Y} {y : Token.obj s Y ∈ D}
      {Z} {z : Token.obj s Z ∈ D} {i : IsoA (X ⊗ₒ Y) Z} :
    v.Ok (v.prod (v.seed x) (v.seed y)) (v.seed z) i.hom ↔ Token.mul s i ∈ D
  unit {s X} {x : Token.obj s X ∈ D} {i : IsoA (tUnit _) X} :
    v.Ok (v.unit s) (v.seed x) i.hom ↔ Token.unit s i ∈ D
  fiber {X} {x : Token.obj .c X ∈ D} {Y} {y : Token.obj .g Y ∈ D}
      {i : IsoA (R.η X) Y} :
    v.Ok (v.fiber (v.seed x)) (v.seed y) i.hom ↔ Token.fiber i ∈ D

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
