module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Duet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lane.Fluent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.AllMoves

/-!
Calibration reading for any comparison of legs, across ambient equivalences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Dock

variable {l : Type} [Field l]
variable {C : Type 2} [Category.{1} C]
variable {F : Aff l ⥤ C} (N : Dock F)

abbrev realize : N.site.Test ⥤ C where
  obj := N.obj
  map := N.arr
  map_id _ := rfl
  map_comp _ _ := rfl

end Dock

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Tower p} {T : Tower q} {e : Retag k l}

/-- Choices relating tests to two ambient equivalences and comparing
their affine embeddings. -/
structure Link (p : F.site.Sh ⥤ C) (q : F'.site.Sh ⥤ C) where
  s : Tower p
  t : Tower q
  e : Retag k l
  σ : s.aff ≅ e.functor ⋙ t.aff

namespace Link

variable [IsSite F.site] [IsSite F'.site]
variable (w : Link p q)

abbrev dock := Duet.pair w.σ

variable {a b : Bool}

/-- Left lane on the dock induced by the given leg iso. -/
abbrev left (y : leg p a ≅ leg q b) : Lane w.e w.s a w.dock.realize (leg q b) where
  i := Duet.L w.σ
  test _ := Iso.refl _
  natural _ := (Category.comp_id _).trans (Category.id_comp _).symm
  way := y

/-- Right lane, identity match. -/
abbrev right (b : Bool) : Lane (.refl l) w.t b w.dock.realize (leg q b) where
  i := Duet.R w.σ
  test _ := Iso.refl _
  natural _ := (Category.comp_id _).trans (Category.id_comp _).symm
  way := Iso.refl _

variable [p.IsEquivalence] [q.IsEquivalence] [AllMoves F] [AllMoves F']

lemma fluent (y : leg p a ≅ leg q b) : Lane.Fluent (w.left y) (w.right b) (motion y) := by
  intro g
  change y.inv ≫ action p a g ≫ y.hom = 𝟙 _ ≫ action q b (motion y g) ≫ 𝟙 _
  rw [carries_motion y g,y.inv_hom_id_assoc,Category.comp_id,Category.id_comp]

/-- The calibration witness for the given link and leg iso.
Its motion is motion y; its unary and binary comparisons are `across`
the respective cargo sites over y. -/
abbrev reading (y : leg p a ≅ leg q b) : CalibrationWitness F F' a b :=
  (w.fluent y).witness

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
