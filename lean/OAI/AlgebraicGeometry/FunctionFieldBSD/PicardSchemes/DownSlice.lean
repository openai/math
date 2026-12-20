module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Fiber

/-!
# Rational slices after promotion
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

/-- Regard a rational point of a K-scheme as parameter over k. -/
def downPoint (i : Sp K ⟶ Sp k) (y : star K ⟶ Y') :
    Over.mk i ⟶ down i (over Y') :=
  Over.homMk y.hom ((y.over_assoc i).trans (Category.id_comp i))

lemma atRat_promote (c : SFT.Cart i X' X)
    (y : star K ⟶ Y') (p : Lines X (down i (over Y'))) :
    atRat y (promote c _ p) = fiber c (downPoint i y) p := by
  simp only [atRat, promote_apply, fiber, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, promoteIso_fst, fiberObj_fst_assoc, fiberObj_fst,
      SFT.Cart.id_hom, Category.id_comp]
  · rw [Category.assoc, promoteIso_snd, fiberObj_snd, fiberObj_snd]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
