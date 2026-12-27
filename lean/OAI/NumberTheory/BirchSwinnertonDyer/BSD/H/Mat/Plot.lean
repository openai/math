module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame.SumFrameTools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Graph

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

open SharedCat Functor.LaxMonoidal

variable {A : Arith.{u}} {X Y Z X' Y' Z' W : A.C}

def plot (s : SumFrame X Y Z) (f : GenHom X Y) : Cut Z :=
  kernelSubobject ((A.η.map s.fst ≫ f) - A.η.map s.snd)

def std (X Y : A.C) : SumFrame X Y (X ⊞ Y) := (BinSum.std X Y).fixed

lemma plot_std (f : GenHom X X) : plot (std X X) f = graph f := rfl

attribute [local simp] SumFrame.image_fst SumFrame.image_snd

section

variable (s : SumFrame X Y Z) (f : GenHom X Y)

def pen : GenHom X Z :=
  (s.image A.η).bin.lift (𝟙 _) f

@[reassoc (attr := simp)] lemma pen_fst :
    pen s f ≫ A.η.map s.fst = 𝟙 _ :=
  (s.image A.η).lift_fst _ _

@[reassoc (attr := simp)] lemma pen_snd :
    pen s f ≫ A.η.map s.snd = f :=
  (s.image A.η).lift_snd _ _

lemma plot_factors {T : A.G} (g : T ⟶ A.η.obj Z) :
    (plot s f).Factors g ↔ g ≫ A.η.map s.fst ≫ f = g ≫ A.η.map s.snd := by
  rw [plot,kernelSubobject_factors_iff,Preadditive.comp_sub,sub_eq_zero]

lemma pen_factor : (plot s f).Factors (pen s f) := by simp [plot_factors]

@[reassoc]
lemma plot_arrow :
    (plot s f).arrow ≫ A.η.map s.fst ≫ f = (plot s f).arrow ≫ A.η.map s.snd := by
  rw [← plot_factors]
  exact Subobject.factors_self _

lemma through_pen {T : A.G} (g : T ⟶ A.η.obj Z) (h : (plot s f).Factors g) :
    (g ≫ A.η.map s.fst) ≫ pen s f = g := by
  apply (s.image A.η).hom_ext
  · simp
  · simpa using (plot_factors ..).mp h

instance : IsIso ((plot s f).arrow ≫ A.η.map s.fst) :=
  ⟨(plot s f).factorThru _ (pen_factor s f),
   by rw [← cancel_mono (plot s f).arrow,Category.assoc,Category.assoc,
          Subobject.factorThru_arrow,← Category.assoc,through_pen _ _ _ (Subobject.factors_self _), Category.id_comp],
   by simp⟩

lemma size_plot : size (plot s f) = mass X :=
  len_iso (asIso ((plot s f).arrow ≫ A.η.map s.fst))

lemma plot_le_iff (U : Cut Z) : plot s f ≤ U ↔ U.Factors (pen s f) := by
  constructor
  · exact fun h => Subobject.factors_of_le _ h (pen_factor s f)
  · intro h
    apply Subobject.le_of_factors
    rw [← through_pen s f (plot s f).arrow (Subobject.factors_self _)]
    exact Subobject.factors_of_factors_right _ h

lemma plot_injective : Function.Injective (plot s) := by
  intro f g e
  have h := (plot_factors _ _ _).mp ((plot_le_iff _ _ _).mp e.le)
  simpa using h.symm

lemma axis : pushCut s.inr ⊤ = kernelSubobject (A.η.map s.fst) := by
  have z : A.η.map s.inr ≫ A.η.map s.fst = 0 := by simp [← Functor.map_comp]
  rw [pushCut,Subobject.push_top]
  apply le_antisymm (Subobject.image_le_kernel_iff.mpr z)
  let K := kernelSubobject (A.η.map s.fst)
  have k : K.arrow ≫ A.η.map s.fst = 0 :=
    (kernelSubobject_factors_iff ..).mp (Subobject.factors_self K)
  have e : (K.arrow ≫ A.η.map s.snd) ≫ A.η.map s.inr = K.arrow := by
    apply (s.image A.η).hom_ext
    · simp [z,k]
    · rw [SumFrame.image_snd,Category.assoc,Category.assoc,← Functor.map_comp (f := s.inr)]
      simp
  apply Subobject.le_of_factors
  rw [← e]
  exact Subobject.factors_of_factors_right _ (Subobject.image_le_iff.mp le_rfl)

lemma exists_plot (U : Cut Z)
    (hi : U ⊓ pushCut s.inr ⊤ = ⊥)
    (hs : U ⊔ pushCut s.inr ⊤ = ⊤) :
    ∃ f, plot s f = U := by
  rw [axis] at hi
  have : IsIso (U.arrow ≫ A.η.map s.fst) := by
    refine (isIso_arrow_comp_iff ..).mpr ⟨hi,?_⟩
    have re : A.η.map s.inl ≫ A.η.map s.fst = 𝟙 _ := by simp [← Functor.map_comp]
    have := epi_of_epi_fac re
    have g := congrArg (Subobject.push (A.η.map s.fst)) hs
    rw [Subobject.push_sup,pushCut, ← Subobject.push_comp, ← Functor.map_comp,
      SumFrame.inr_fst,Functor.map_zero,Subobject.push_zero,sup_bot_eq,
      Subobject.push_top,Subobject.image_eq_top_iff.mpr this] at g
    exact g
  let k := asIso (U.arrow ≫ A.η.map s.fst)
  let g := k.inv ≫ U.arrow ≫ A.η.map s.snd
  refine ⟨g,Eq.symm (eq_of_le_of_size_eq ?_ ?_)⟩
  · apply Subobject.le_of_factors
    rw [plot_factors, ← Category.assoc]
    exact k.hom_inv_id_assoc _
  · rw [size_plot]
    exact len_iso k

lemma plot_push : plot s f = Subobject.push (pen s f) ⊤ := by
  apply eq_of_forall_ge_iff
  intro U
  rw [plot_le_iff,Subobject.push_top,Subobject.image_le_iff]

lemma push_plot_le (k : GenHom Z Z') (t : SumFrame X' Y' Z') (g : GenHom X' Y') :
    Subobject.push k (plot s f) ≤ plot t g ↔
    pen s f ≫ k ≫ A.η.map t.fst ≫ g = pen s f ≫ k ≫ A.η.map t.snd := by
  rw [plot_push,← Subobject.push_comp,Subobject.push_top,
    Subobject.image_le_iff,plot_factors,Category.assoc,Category.assoc]

lemma plot_transport (k : Z ≅ Z') (t : SumFrame X' Y' Z')
    (i : X ≅ X') (j : Y ≅ Y')
    (hx : k.hom ≫ t.fst = s.fst ≫ i.hom)
    (hy : k.hom ≫ t.snd = s.snd ≫ j.hom)
    (g : GenHom X' Y') (hg : A.η.map i.hom ≫ g = f ≫ A.η.map j.hom) :
    pushCut k.hom (plot s f) = plot t g := by
  apply eq_of_le_of_size_eq
  · rw [pushCut,push_plot_le, ← Functor.map_comp_assoc,hx,
      ← Functor.map_comp _ k.hom,hy]
    simp [hg]
  · rw [size_pushCut_mono,size_plot,size_plot,mass_iso i]

lemma plot_cylinder (W : A.C) :
    (⊤ : Cut W) ⊗ₖ plot s f = plot (s.left W) (genTensor (𝟙 _) f) := by
  let g := genTensor (𝟙 (A.η.obj W)) f
  let p := genTensor (𝟙 (A.η.obj W)) (pen s f)
  have k : pen (s.left W) g = p := by
    apply ((s.left W).image A.η).hom_ext
    · rw [SumFrame.image_fst,pen_fst]
      change 𝟙 _ = p ≫ A.η.map (W ◁ s.fst)
      unfold p
      rw [map_whiskerLeft_genTensor,genTensor_comp,pen_fst]
      simp [genTensor]
    · rw [SumFrame.image_snd,pen_snd]
      change g = p ≫ A.η.map (W ◁ s.snd)
      unfold p
      rw [map_whiskerLeft_genTensor,genTensor_comp,pen_snd,Category.id_comp]
  rw [plot_push,plot_push,k,← tensorCut_top_top W X,
    tensorCut_eq_push,tensorCut_eq_push,← Subobject.push_tensor_whiskerLeft,
    ← Subobject.push_comp, ← Subobject.push_comp]
  simp [p,genTensor]

end

def spacer (X : A.C) (e : Y ≅ 𝟙_ A.C) : X ⊗ Y ≅ X :=
  whiskerLeftIso X e ≪≫ ρ_ X

def scalarOf (e : Y ≅ 𝟙_ A.C) (f : GenHom Y Y) : GenHom (𝟙_ A.C) (𝟙_ A.C) :=
  A.η.map e.inv ≫ f ≫ A.η.map e.hom

lemma spacer_comp (X : A.C) (e : Y ≅ 𝟙_ A.C) (f : GenHom Y Y) :
    A.η.map (spacer X e).hom ≫ byScalar (scalarOf e f) X =
    genTensor (𝟙 _) f ≫ A.η.map (spacer X e).hom := by
  change A.η.map (X ◁ e.hom ≫ (ρ_ X).hom) ≫ _ =
    _ ≫ A.η.map (X ◁ e.hom ≫ (ρ_ X).hom)
  rw [Functor.map_comp,byScalar,Category.assoc,← Functor.map_comp_assoc (f := (ρ_ X).hom),
    Iso.hom_inv_id,A.η.map_id,Category.id_comp,map_whiskerLeft_genTensor,
    genTensor_comp_assoc,genTensor_comp_assoc,scalarOf]
  simp

/-- Tensor the scalar graph through a coordinate change.
Used both from cylinder to generic action and back. -/
lemma plot_scalar (s : SumFrame Y Y Z) (t : SumFrame X X W)
    (e : Y ≅ 𝟙_ A.C) (k : X ⊗ Z ≅ W)
    (h : k.hom ≫ t.fst = X ◁ s.fst ≫ (spacer X e).hom)
    (j : k.hom ≫ t.snd = X ◁ s.snd ≫ (spacer X e).hom)
    (f : GenHom Y Y) :
    pushCut k.hom (⊤ ⊗ₖ plot s f) =
      plot t (byScalar (scalarOf e f) X) := by
  rw [plot_cylinder]
  exact plot_transport _ _ k t (spacer X e) (spacer X e) h j _ (spacer_comp ..)

section

variable (s : SumFrame X Y Z) (a : GenHom X W) (b : GenHom Y W)

def blend : GenHom Z W :=
  (A.η.map s.fst ≫ a) + (A.η.map s.snd ≫ b)

@[reassoc (attr := simp)]
lemma inl_blend : A.η.map s.inl ≫ blend s a b = a := by
  rw [blend,Preadditive.comp_add,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
  simp

@[reassoc (attr := simp)]
lemma inr_blend : A.η.map s.inr ≫ blend s a b = b := by
  rw [blend,Preadditive.comp_add,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
  simp

lemma blend_expand (f : GenHom Z W) :
    blend s (A.η.map s.inl ≫ f) (A.η.map s.inr ≫ f) = f := by
  apply (s.image A.η).hom_ext' <;> simp [SumFrame.image_inl,SumFrame.image_inr]

def toStd : Z ≅ X ⊞ Y := s.mapIso (std X Y) (.refl _) (.refl _)

lemma blend_toStd : A.η.map (toStd s).hom ≫ blend (std X Y) a b = blend s a b := by
  simp only [blend,toStd,Preadditive.comp_add]
  rw [← Functor.map_comp_assoc,← Functor.map_comp_assoc]
  simp

lemma plot_toStd (f : GenHom X Y) :
    pushCut (toStd s).hom (plot s f) = plot (std X Y) f :=
  plot_transport s f (toStd s) _ (.refl _) (.refl _)
    (by simp [toStd]) (by simp [toStd]) _ (by simp)

end

lemma row_eq_plot (a b : GenHom X X) :
    row a b = plot (std (X ⊞ X) X) (blend (std X X) a b) := by
  simp only [row,plot,blend,Preadditive.comp_add,Functor.map_comp,Category.assoc]
  rfl

def toStd₂ (s : SumFrame X X Y) (t : SumFrame Y X Z) :
    Z ≅ (X ⊞ X) ⊞ X :=
  t.mapIso (std (X ⊞ X) X) (toStd s) (.refl _)

lemma row_standard (s : SumFrame X X Y) (t : SumFrame Y X Z) (a b : GenHom X X) :
    pushCut (toStd₂ s t).hom (plot t (blend s a b)) = row a b := by
  rw [row_eq_plot]
  exact plot_transport _ _ _ _ (toStd s) (.refl _)
    (by simp [toStd₂]) (by simp [toStd₂]) _ (by simp [blend_toStd])

section

variable (t : SumFrame Y X Z) (g : GenHom Y X)

def residual : GenHom Z X :=
  (A.η.map t.fst ≫ g) - A.η.map t.snd

@[reassoc (attr := simp)]
lemma inl_residual : A.η.map t.inl ≫ residual t g = g := by
  rw [residual,Preadditive.comp_sub,← Functor.map_comp_assoc,← Functor.map_comp]
  simp

@[reassoc (attr := simp)]
lemma inr_residual : A.η.map t.inr ≫ residual t g = -𝟙 _ := by
  rw [residual,Preadditive.comp_sub,← Functor.map_comp_assoc,← Functor.map_comp]
  simp

lemma constrain (s : SumFrame X X W) (f : GenHom X X) (p q : GenHom X Z)
    (h : Subobject.push (blend s p q) (plot s f) ≤ plot t g) :
    (p ≫ residual t g) + (f ≫ q ≫ residual t g) = 0 := by
  have e : pen s f ≫ blend s p q ≫ residual t g = 0 := by
    rw [residual,Preadditive.comp_sub,Preadditive.comp_sub,sub_eq_zero]
    rwa [push_plot_le] at h
  simpa [blend,Preadditive.add_comp,Preadditive.comp_add] using e

end

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
