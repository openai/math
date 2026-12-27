module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Faithful
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits

namespace BSD.SharedCat.StdD

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

section
variable {I : Type v} [SmallCategory I] [IsFiltered I]
  [HasColimitsOfShape I C]
  {X : I ⥤ C} {Y : C} {c : Cocone X}
  (f : c.pt ⟶ Y)

private lemma epi_stage (hc : IsColimit c) (epi : Epi f)
    (compact : ∀ (U : I ⥤ C) (i : I) (p : Y ⟶ U.obj i),
      p ≫ colimit.ι U i = 0 → ∃ j, ∃ t : i ⟶ j, p ≫ U.map t = 0) :
    ∃ i, Epi (c.ι.app i ≫ f) := by
  let g (i : I) := c.ι.app i ≫ f
  let a {i j : I} (t : i ⟶ j) : cokernel (g i) ⟶ cokernel (g j) :=
    cokernel.desc _ (cokernel.π _) (by
      rw [show g i = X.map t ≫ g j from (c.w_assoc t f).symm, assoc,
        cokernel.condition, comp_zero])
  have w {i j} (t : i ⟶ j) : cokernel.π (g i) ≫ a t = cokernel.π (g j) := cokernel.π_desc ..
  let U : I ⥤ C :=
    { obj i := cokernel (g i)
      map := a
      map_id i := by rw [← cancel_epi (cokernel.π (g i)), w (𝟙 i), comp_id]
      map_comp {i j k} t s := by
        rw [← cancel_epi (cokernel.π (g i)), w (t ≫ s), ← assoc, w t, w s] }
  let p (i : I) : Y ⟶ U.obj i := cokernel.π (g i)
  have w' {i j} (t : i ⟶ j) : p i ≫ U.map t = p j := w t
  let m (i : I) := p i ≫ colimit.ι U i
  have z {i j} (t : i ⟶ j) : m i = m j := by
    unfold m
    rw [← colimit.w U t, ← assoc, w']
  obtain ⟨i⟩ := IsFiltered.nonempty (C := I)
  have e : m i = 0 := by
    rw [← cancel_epi f, comp_zero]
    apply hc.hom_ext
    intro j
    have : g j ≫ p j = 0 := cokernel.condition _
    rw [z (IsFiltered.leftToMax i j), ← z (IsFiltered.rightToMax i j)]
    unfold m
    rw [comp_zero, ← assoc, ← assoc]
    exact (this =≫ _).trans zero_comp
  obtain ⟨k, t, b⟩ := compact U i (p i) e
  rw [w'] at b
  exact ⟨k, Preadditive.epi_of_cokernel_zero b⟩

end

lemma refines_ind : RefinesLeft (Ind.yoneda (C := C)) := by
  intro Y X f h
  obtain ⟨i, e⟩ := epi_stage f X.presentationIsColimit h (by
    intro U i p e
    obtain ⟨k, t, _, b⟩ := (Ind.factors_eq_iff (colimit.isColimit U) (j := i) p 0).mp
      (e.trans zero_comp.symm)
    exact ⟨k, t, b.trans zero_comp⟩)
  obtain ⟨p, b⟩ := Ind.yoneda.map_surjective (X.presentationι i ≫ f)
  exact ⟨_, p, Ind.yoneda.epi_of_epi_map (by rw [b]; exact e), _, b⟩

lemma refines_pro : RefinesRight (Pro.const (C := C)) := by
  intro Y X f _
  change (Opposite.op (Ind.yoneda.obj (Opposite.op Y))) ⟶ X at f
  have : Mono f := by assumption
  obtain ⟨Y', p, _, g, b⟩ := refines_ind (C := Cᵒᵖ) (A := Opposite.op Y) f.unop
  exact ⟨Y'.unop, p.unop, inferInstance, g.op, congrArg Quiver.Hom.op b⟩

theorem indFF : BddFF (Ind.yoneda (C := C)) :=
  bddFF_of_refines _ (.inl refines_ind)

theorem proFF : BddFF (Pro.const (C := C)) :=
  bddFF_of_refines _ (.inr refines_pro)

theorem ipFF : BddFF (IP.const (C := C)) := proFF.comp indFF

theorem pipFF : BddFF (PIP.const (C := C)) := ipFF.comp proFF

end BSD.SharedCat.StdD

end OAI.NumberTheory.BirchSwinnertonDyer
