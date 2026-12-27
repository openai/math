module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# A pro-isomorphism criterion

For a map of cofiltered diagrams, if at each stage some transition lifts
to a triangle-wise inverse then we get an isomorphism on limits. The
criterion is absolute (persists after any functor), hence also gives an
isomorphism of pro-objects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory
open _root_.CategoryTheory

open Limits

namespace NatTrans
open _root_.CategoryTheory.NatTrans

variable {I C D : Type*} [Category* I] [Category* C] [Category* D]
  {X Y Z : I ⥤ C}

/-- Stage-wise criterion for a map to induce an iso on pro-objects.
Use with cofiltered `I`. -/
def IsProIso (f : X ⟶ Y) : Prop :=
  ∀ i, ∃ (j : I) (u : j ⟶ i) (v : Y.obj j ⟶ X.obj i),
    f.app j ≫ v = X.map u ∧ v ≫ f.app i = Y.map u

namespace IsProIso

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma of_isIso (f : X ⟶ Y) [IsIso f] : f.IsProIso := by
  intro i
  exact ⟨i, 𝟙 i, inv (f.app i), by simp, by simp⟩

lemma whiskerRight (hf : f.IsProIso) (F : C ⥤ D) :
    (Functor.whiskerRight f F).IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,h₂⟩ := hf i
  exact ⟨j, u, F.map v,
    (F.map_comp _ _).symm.trans (congrArg F.map h₁),
    (F.map_comp _ _).symm.trans (congrArg F.map h₂)⟩

lemma of_whiskerRight (F : C ⥤ D) [F.Full] [F.Faithful]
    (hf : (Functor.whiskerRight f F).IsProIso) : f.IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,h₂⟩ := hf i
  change F.obj (Y.obj j) ⟶ F.obj (X.obj i) at v
  refine ⟨j,u,F.preimage v, F.map_injective ?_, F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage]; exact h₁
  · rw [F.map_comp, F.map_preimage]; exact h₂

lemma comp (hf : f.IsProIso) (hg : g.IsProIso) : (f ≫ g).IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,h₂⟩ := hf i
  obtain ⟨k,u',v',h₁',h₂'⟩ := hg j
  refine ⟨k, u' ≫ u, v' ≫ v, ?_, ?_⟩
  · rw [comp_app, Category.assoc, ← Category.assoc (g.app _), h₁',
      ← f.naturality_assoc, h₁, X.map_comp]
  · rw [comp_app, Category.assoc, ← Category.assoc v, h₂, g.naturality,
      ← Category.assoc, h₂', Z.map_comp]

lemma whiskerLeft (hf : f.IsProIso) {J : Type*} [Category* J] (F : J ⥤ I)
    (h : ∀ (i : J) {j : I} (u : j ⟶ F.obj i),
      ∃ (k : J) (a : k ⟶ i) (b : F.obj k ⟶ j), b ≫ u = F.map a) :
    (Functor.whiskerLeft F f).IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,h₂⟩ := hf (F.obj i)
  obtain ⟨k,a,b,w⟩ := h i u
  refine ⟨k,a, Y.map b ≫ v, ?_, ?_⟩
  · change f.app (F.obj k) ≫ Y.map b ≫ v = X.map (F.map a)
    rw [← f.naturality_assoc, h₁, ← X.map_comp, w]
  · change (Y.map b ≫ v) ≫ f.app _ = Y.map (F.map a)
    rw [Category.assoc, h₂, ← Y.map_comp, w]

lemma of_left_right
    (hl : ∀ i, ∃ (j : I) (u : j ⟶ i) (v : Y.obj j ⟶ X.obj i),
      f.app j ≫ v = X.map u)
    (hr : ∀ i, ∃ (j : I) (u : j ⟶ i) (v : Y.obj j ⟶ X.obj i),
      v ≫ f.app i = Y.map u) :
    f.IsProIso := by
  intro i
  obtain ⟨j,u,v,h⟩ := hl i
  obtain ⟨k,u',v',h'⟩ := hr j
  refine ⟨k, u' ≫ u, Y.map u' ≫ v, ?_, ?_⟩
  · rw [← f.naturality_assoc, h, X.map_comp]
  · rw [← h', Category.assoc, Category.assoc, ← Category.assoc (f.app _), h,
      f.naturality, ← Category.assoc, h', Y.map_comp]

lemma left_of_comp (h : (f ≫ g).IsProIso) (hg : g.IsProIso) : f.IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,_⟩ := hg i
  obtain ⟨k,u',v',h₁',h₂'⟩ := h j
  refine ⟨k, u' ≫ u, g.app k ≫ v' ≫ X.map u, ?_, ?_⟩
  · rw [← Category.assoc, ← comp_app, ← Category.assoc, h₁', X.map_comp]
  · rw [Category.assoc, Category.assoc, f.naturality, ← h₁,
      ← Category.assoc (f.app _), ← comp_app, ← Category.assoc v', h₂',
      ← g.naturality_assoc, h₁, Y.map_comp]

lemma right_of_comp (h : (f ≫ g).IsProIso) (hf : f.IsProIso) : g.IsProIso := by
  intro i
  obtain ⟨j,u,v,h₁,h₂⟩ := h i
  obtain ⟨k,u',v',_,h₂'⟩ := hf j
  refine ⟨k, u' ≫ u, Z.map u' ≫ v ≫ f.app i, ?_, ?_⟩
  · rw [← g.naturality_assoc, ← h₂', Category.assoc,
      ← Category.assoc (f.app _), ← comp_app, ← Category.assoc ((f ≫ g).app _), h₁,
      f.naturality, ← Category.assoc, h₂', Y.map_comp]
  · rw [Category.assoc, Category.assoc, ← comp_app, h₂, Z.map_comp]

variable [IsCofilteredOrEmpty I]

variable [HasLimit X] [HasLimit Y]

omit [IsCofilteredOrEmpty I] [HasLimit X] in
private lemma cone_cancel (hf : f.IsProIso) {i : I} {T : C} {a b : Y.obj i ⟶ T}
    (h : f.app i ≫ a = f.app i ≫ b) :
    limit.π Y i ≫ a = limit.π Y i ≫ b := by
  obtain ⟨j,u,v,_,hv⟩ := hf i
  rw [← limit.w Y u, ← hv]
  simp only [Category.assoc, h]

omit [HasLimit X] in
private lemma lift_eq (hf : f.IsProIso) {i j j' : I}
    (u : j ⟶ i) (u' : j' ⟶ i)
    {v : Y.obj j ⟶ X.obj i} {v' : Y.obj j' ⟶ X.obj i}
    (h : f.app j ≫ v = X.map u)
    (h' : f.app j' ≫ v' = X.map u') :
    limit.π Y j ≫ v = limit.π Y j' ≫ v' := by
  obtain ⟨k,a,b,w⟩ := IsCofiltered.cospan u u'
  rw [← limit.w Y a, ← limit.w Y b, Category.assoc, Category.assoc]
  apply hf.cone_cancel
  rw [← f.naturality_assoc, h, ← f.naturality_assoc, h', ← X.map_comp, ← X.map_comp, w]

lemma isIso_lim (hf : f.IsProIso) : IsIso (limMap f) := by
  choose j u v hv hv' using (show f.IsProIso from hf)
  let c : Cone X :=
    { pt := limit Y
      π :=
        { app := fun i ↦ limit.π Y (j i) ≫ v i
          naturality := by
            intro i i' a
            change 𝟙 _ ≫ _ = (limit.π Y (j i) ≫ v i) ≫ _
            rw [Category.id_comp, Category.assoc]
            refine hf.lift_eq (u i') (u i ≫ a) (hv i') ?_
            rw [← Category.assoc, hv, X.map_comp] } }
  let g : limit Y ⟶ limit X := limit.lift X c
  have wg (i) : g ≫ limit.π X i = limit.π Y (j i) ≫ v i := limit.lift_π c i
  refine ⟨g, ?_, ?_⟩
  · apply limit.hom_ext
    intro i
    rw [Category.id_comp, Category.assoc, wg, ← Category.assoc, limMap_π, Category.assoc,
      hv, limit.w]
  · apply limit.hom_ext
    intro i
    rw [Category.id_comp, Category.assoc, limMap_π, ← Category.assoc, wg, Category.assoc,
      hv', limit.w]

end IsProIso

end NatTrans
end CategoryTheory

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe u v w
variable {C : Type u} [Category.{v} C]

lemma BSD.SharedCat.Pro.hasCofilteredLimits₀ (C : Type u) [Category.{v} C] :
    HasCofilteredLimitsOfSize.{0,0} (Pro C) :=
  hasCofilteredLimitsOfSize_shrink.{0,0,v,v}

lemma CategoryTheory.NatTrans.IsProIso.isIso_pro
    {I : Type*} [Category* I] [IsCofilteredOrEmpty I] [HasLimitsOfShape I (Pro C)]
    {X Y : I ⥤ C} {f : X ⟶ Y} (hf : f.IsProIso) :
    IsIso (limMap (Functor.whiskerRight f Pro.const)) :=
  (hf.whiskerRight _).isIso_lim

end OAI.NumberTheory.BirchSwinnertonDyer
