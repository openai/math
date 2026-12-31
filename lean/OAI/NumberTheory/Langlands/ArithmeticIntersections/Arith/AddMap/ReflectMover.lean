module

public import OAI.NumberTheory.Langlands.ED.Reflect
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.Valid.MoverScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.AFExact

/-!
# Reflecting by additive maps

For maps realizing wire systems, use a spectator comparison
to obtain scalar compatibility.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap

open ED
open scoped Ac

variable {R S : Arith} (m : AddMap R S)
variable {s : Scalar R} {t : Scalar S}

theorem reflects
    (hs : ∀ a X, m.c.map (tScalar (s a) X) = tScalar (t a) (m.c X))
    (hf : m.c.Faithful) :
    s.target.Reflects t.target m.bundleAF where
  faithful := fun {X Y} f g => hf (X := R.obj X) (Y := R.obj Y) (f := f) (g := g)
  linear a X := hs a (R.obj X)
  of_short := hf.of_map_shortExact

namespace Mover.Valid

variable {m} [S.NeutralTensor]
variable {F : TFun S.N R.B} {M : m.Mover F S.nInclT}

private theorem nIncl_mapUnit (b : Mor (tUnit S.N) (tUnit S.N)) :
    S.nInclT.mapUnit b = S.nIncl.map b := by
  change aid _ ≫ₐ S.nIncl.map b ≫ₐ aid _ = _
  simp

theorem wire_scalar (h : M.Valid) (b : Mor (tUnit S.C) (tUnit S.C)) (X : R.C) :
    m.c.map (tScalar (C := R.C) (F.mapUnit b) X) =
      tScalar b (m.c X) := by
  erw [h.scalar b, nIncl_mapUnit]
  rfl

end Mover.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap
