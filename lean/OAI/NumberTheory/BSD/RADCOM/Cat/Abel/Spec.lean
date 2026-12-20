module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Existence and universal properties of abelizations of sheets. -/
class AbelTheory : Prop where
  /-- Additive abelization. -/
  abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob

  /-- Tensor abelization. Supplies embeddings strict on additive
  and tensor structures. Subobjects of images are flat. If rectangles
  are pure, the entire category has exact tensor. -/
  tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact)

  /-- Extend a PP map, literally if object-injective on the domain.
  (Just the literal case is included here.) -/
  extend {C D E : Sheet} [D.Ab] [E.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (F : C.Map E) [F.PP]
      (inj : Set.InjOn j.ob {X | j.Dom X})
      (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F

  /-- Strong symmetric monoidal structure on an extension.
  Here the rectangles in the two target categories must match
  via the source. Full-category flatness isn't needed: just on
  subobjects of images. -/
  extend_sym {C D E : Sheet} [C.Tensor] [C.Rectangle]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
      {j : C.Map D} [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.FlatImage]
      {F : C.Map E} [F.PP] [F.Sym] [F.Rect] [F.FlatImage]
      {H : D.Map E} [H.Total] [H.PP] (h : H.ExtendsAlong j F) :
    ∃ (_ : H.Sym), H.ExtendsSymAlong j F

  /-- Extend a natural iso from the generators, provided compatible
  on cuts. -/
  extend_iso {C D E : Sheet} [D.Ab] [E.Ab]
      {j : C.Map D} [j.PP] [j.Embeds] [j.Spans]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {a : C.Ob → E.Arr} (h : j.GeneratorIso H K a) :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X

  /-- Natural transformations are determined on generators. -/
  trans_ext {C D E : Sheet}
      (j : C.Map D) [j.Spans]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {η θ : H.Trans K}
      (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ

  /-- Check monoidality on generators. -/
  monoidal {C D E : Sheet}
      [D.Tensor] [D.RightExact] [E.Tensor]
      (j : C.Map D) [j.Spans] [j.FlatImage]
      {H K : D.Map E} [H.Total] [H.PP] [H.Sym] [K.Total] [K.PP] [K.Sym]
      (η : H.Trans K)
      (unit : K.unit ⊚ η.app 1 = H.unit)
      (split : ∀ X Y, j.Dom X → j.Dom Y →
        K.split (j.ob X) (j.ob Y) ⊚ η.app (j.ob X * j.ob Y) =
        η.app (j.ob X) * η.app (j.ob Y) ⊚ H.split (j.ob X) (j.ob Y)) :
    η.Monoidal

  /-- Charge extension. -/
  charge {C D : Sheet} [D.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (q : C.Charge) :
    ∃! r : D.Charge, j.Preserves q r

  /-- Length extension. -/
  length {C D : Sheet} [D.Ab] [C.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] :
    ∃ (_ : D.Length), j.LengthPreserving

  ranked {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.LengthPreserving]
      [C.Ranked] : D.Ranked

  complete {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.LengthPreserving]
      [C.Complete] : D.Complete

  product_length {C D : Sheet} [D.Ab]
      [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
      [j.Sym] [j.Rect] [j.LengthPreserving] :
    D.ProductLength

end OAI.NumberTheory.BSD.RADCOM.Sheet
