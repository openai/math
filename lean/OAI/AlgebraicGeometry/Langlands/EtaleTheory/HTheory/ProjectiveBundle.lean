module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
import OAI.NumberTheory.Langlands.AG.Grass.Pre
import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.LocalBasis
import OAI.NumberTheory.Langlands.AG.QC.LocalFree

/-!
# Projectivized vector bundles satisfy IsPB
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false


variable {X Y : Space ℤ}

lemma projSquare {V : QC X} {W : QC Y} (f : Y ⟶ X)
    (e : (QC.pull f).obj V ≅ W) :
    ∃ g, IsPullback g (Grass.π W 1) (Grass.π V 1) f ∧
      Pic.pull g (ProjB.O1 V).cls = (ProjB.O1 W).cls := by
  let i := Grass.congr 1 e.symm
  refine ⟨i.hom ≫ Grass.pullback f V 1, ?_, ?_⟩
  · have t : IsPullback i.hom (Grass.π W 1) (Grass.π _ 1) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(Category.id_comp _).symm⟩
    simpa using t.paste_horiz (Grass.isPullback f V 1)
  · rw [Pic.pull_cls]
    exact QC.Line.cls_eq (Grass.preIso 1 (QC.Surjective.of_isIso e.hom))


lemma projSpaceSquare (f : Y ⟶ X) (d : ℕ) :
    ∃ g, IsPullback g (ProjSpace.π Y (Fin d)) (ProjSpace.π X (Fin d)) f ∧
      Pic.pull g (ProjSpace.O1 X (Fin d)).cls = (ProjSpace.O1 Y (Fin d)).cls :=
  projSquare f (.refl _)

variable {K : Type} [Field K]

lemma isPB_proj {Y : Over (spec K)} [IsScheme Y.left]
    {V : QC Y.left} {d : ℕ} (h : V.HasRank d) :
    IsPB d (Y := Y) (X := Over.mk (Grass.π V 1 ≫ Y.hom)) (Over.homMk _ rfl)
      (ProjB.O1 V).cls := by
  intro y
  obtain ⟨A,x,hx,hy,⟨b⟩⟩ := h.exists_chart_basis y
  obtain ⟨e⟩ := QC.free_of_basis b
  obtain ⟨g,s,k⟩ := projSquare (ofPoint x) e
  obtain ⟨q,t,l⟩ := projSpaceSquare (ofPoint x ≫ Y.hom) d
  rw [← range_ptMap_ofPoint] at hy
  exact ⟨_,_,g,_,ofPoint x,q,hx,hy,s,t,k.trans l.symm⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
