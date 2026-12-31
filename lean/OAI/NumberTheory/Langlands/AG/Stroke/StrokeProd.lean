module

public import OAI.NumberTheory.Langlands.AG.Stroke
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! Horizontal strokes. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Stroke
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
    {X Y X' Y' Z : Space k} (a : Stroke X Y)

def west (Z) : Stroke (X ×ₛ Z) (Y ×ₛ Z) :=
  a.base (k := prod.map a.f (𝟙 Z))
    (.of_bot (prod.isPullback ..) rfl (prod.isPullback ..))

lemma west_copy (Z) : a.Copy prod.fst prod.fst (a.west Z) := a.copy _

def east (Z) : Stroke (Z ×ₛ X) (Z ×ₛ Y) :=
  a.base (k := prod.map (𝟙 Z) a.f)
    (.of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip)

lemma east_copy (Z) : a.Copy prod.snd prod.snd (a.east Z) := a.copy _

variable {a} {b : Stroke X' Y'}

lemma Strong.west (h : a.Strong) (Z) : (a.west Z).Strong := h.base _
lemma Strong.east (h : a.Strong) (Z) : (a.east Z).Strong := h.base _

lemma Copy.west {u : X' ⟶ X} {v : Y' ⟶ Y} (s : a.Copy u v b) (z : X' ⟶ Z) :
    (a.west Z).Copy (prod.lift u z) (prod.lift v (b.f ≫ z)) b :=
  (a.west_copy Z).factor s (prod.hom_ext s.pb.w rfl) rfl rfl

lemma Copy.east {u : X' ⟶ X} {v : Y' ⟶ Y} (s : a.Copy u v b) (z : X' ⟶ Z) :
    (a.east Z).Copy (prod.lift z u) (prod.lift (b.f ≫ z) v) b :=
  (a.east_copy Z).factor s (prod.hom_ext rfl s.pb.w) rfl rfl

lemma swap (a : Stroke X Y) (b : Stroke X' Y') :
    a.west X' ⨟ b.east Y = b.east X ⨟ a.west Y' := by
  refine Copy.swap ?_ ?_
  · exact Copy.east (b.east_copy Y) (prod.fst ≫ a.f)
  · exact Copy.west (a.west_copy Y') (prod.snd ≫ b.f)

end OAI.NumberTheory.Langlands.AG.Stroke
