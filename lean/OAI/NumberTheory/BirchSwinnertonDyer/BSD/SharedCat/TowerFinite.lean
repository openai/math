module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Limits and finite lengths

Milnor exactness on finite-length towers in a replete category with a continuous
extended length. The key is that images in the tower converge in gap metric to
their intersection. Thus intersections here commute with pushing along morphisms;
stable images have epic transition maps, detected by the limit via repleteness.
We also run this argument on the affine towers of `Milnor`.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology Opposite
open scoped ENNReal ERankMetric

variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C]

section Limits
variable [LengthInf C] [LengthInf.Continuous C]
variable {J : Type*} [Category* J] {F : J ⥤ C}

omit [LengthInf C] [LengthInf.Continuous C] in
private theorem ker_bot {s : Cone F} (h : IsLimit s) :
    (⨅ j, kernelSubobject (s.π.app j)) = ⊥ := by
  rw [← Subobject.image_arrow (⨅ j, _), Subobject.image_eq_bot_iff]
  apply h.hom_ext
  intro j
  rw [zero_comp, ← Subobject.le_kernel_iff]
  exact iInf_le _ _

theorem erk_iSup_comp_of_isLimit [IsCofilteredOrEmpty J] {s : Cone F}
    (h : IsLimit s) {X : C} (g : X ⟶ s.pt) :
    erk g = ⨆ j, erk (g ≫ s.π.app j) := by
  have mono {i j : J} (f : i ⟶ j) : kernelSubobject (s.π.app i) ≤
      kernelSubobject (s.π.app j) := by
    rw [← s.w f]
    exact (Subobject.kernel_le_pull ..).trans (Subobject.kernel_comp ..).ge
  have dir : Directed (· ≥ ·) (fun j => kernelSubobject (s.π.app j)) := fun i j =>
    ⟨IsCofiltered.min i j, mono (IsCofiltered.minToLeft ..), mono (IsCofiltered.minToRight ..)⟩
  simp only [erk_comp_eq_edefect]
  rw [← edefect_iInf _ dir, ker_bot h, edefect_bot, esize_imageSubobject]

omit [LengthInf C] [LengthInf.Continuous C] in
private theorem im_top {s : Cocone F} (h : IsColimit s) :
    (⨆ j, imageSubobject (s.ι.app j)) = ⊤ := by
  set U := ⨆ j, imageSubobject (s.ι.app j)
  have hp : U.proj = 0 := by
    apply h.hom_ext
    intro j
    rw [comp_zero, ← Subobject.image_le_kernel_iff, Subobject.kernel_proj]
    exact le_iSup (fun k => imageSubobject (s.ι.app k)) j
  rw [← Subobject.kernel_proj U, hp, Subobject.kernel_eq_top_iff]

theorem erk_iSup_comp_of_isColimit [IsFilteredOrEmpty J] {s : Cocone F}
    (h : IsColimit s) {X : C} (g : s.pt ⟶ X) :
    erk g = ⨆ j, erk ((show F.obj j ⟶ s.pt from s.ι.app j) ≫ g) := by
  have mono {i j : J} (f : i ⟶ j) : imageSubobject (s.ι.app i) ≤
      imageSubobject (s.ι.app j) := by
    rw [← s.w f]
    exact (Subobject.image_comp ..).le.trans (Subobject.push_le_image ..)
  have dir : Directed (· ≤ ·) (fun j => imageSubobject (show F.obj j ⟶ s.pt from s.ι.app j)) := fun i j =>
    ⟨IsFiltered.max i j, mono (IsFiltered.leftToMax ..), mono (IsFiltered.rightToMax ..)⟩
  simp only [erk_comp_eq_edefect]
  rw [← edefect_iSup dir, im_top h, edefect_top_left, elen_quot_kernel]

theorem elen_limit [IsCofilteredOrEmpty J] (F : J ⥤ C) [HasLimit F] :
    elen (limit F) = ⨆ j, erk (limit.π F j) := by
  rw [← erk_id]
  simpa using erk_iSup_comp_of_isLimit (limit.isLimit F) (𝟙 _)

theorem elen_colimit [IsFilteredOrEmpty J] (F : J ⥤ C) [HasColimit F] :
    elen (colimit F) = ⨆ j, erk (colimit.ι F j) := by
  rw [← erk_id]
  simpa using erk_iSup_comp_of_isColimit (colimit.isColimit F) (𝟙 _)

end Limits

namespace Tower

variable (X : ℕᵒᵖ ⥤ C) {i j k : ℕ}

omit [Abelian C] [SubobjectComplete C] in
abbrev tr (h : i ≤ j) : X.obj (op j) ⟶ X.obj (op i) :=
  X.map (homOfLE h).op

omit [Abelian C] [SubobjectComplete C] in
lemma tr_comp (h : i ≤ j) (h' : j ≤ k) : tr X h' ≫ tr X h = tr X (h.trans h') :=
  (X.map_comp _ _).symm

omit [SubobjectComplete C] in
lemma image_tr_le (h : i ≤ j) (h' : j ≤ k) :
    imageSubobject (tr X (h.trans h')) ≤ imageSubobject (tr X h) := by
  rw [← tr_comp X h h', Subobject.image_comp]
  exact Subobject.push_le_image ..

/-- Stable image. -/
@[expose] def stable (i : ℕ) : Subobject (X.obj (op i)) :=
  ⨅ j : Set.Ici i, imageSubobject (tr X j.prop)

lemma stable_le (h : i ≤ j) : stable X i ≤ imageSubobject (tr X h) :=
  iInf_le (fun j : Set.Ici i => imageSubobject (tr X j.prop)) ⟨j, h⟩

lemma image_π_le_stable [HasLimit X] (i : ℕ) :
    imageSubobject (limit.π X (op i)) ≤ stable X i := by
  apply le_iInf
  intro j
  rw [← limit.w X (homOfLE j.prop).op, Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma push_stable_le (h : i ≤ j) : (stable X j).push (tr X h) ≤ stable X i := by
  apply le_iInf
  intro k
  apply (Subobject.push_mono _ (stable_le X (le_max_left j k.val))).trans
  rw [← Subobject.image_comp, tr_comp]
  exact image_tr_le X k.prop (le_max_right ..)

variable [LengthInf C]

/-- The images converge in defect, not necessarily literally stabilizing. -/
@[expose] def Tame : Prop := ∀ i : ℕ,
  Tendsto (fun j : Set.Ici i => imageSubobject (tr X j.prop)) atTop (𝓝 (stable X i))

lemma tame_of_stable [LengthInf.Continuous C]
    (h : ∀ i, elen (stable X i).quot ≠ ∞) : Tame X := by
  intro i
  apply tendsto_subobject_iInf _ ⊤ (fun _ => le_top)
  · rw [edefect_top_left]
    exact h i
  · exact fun j _ h => image_tr_le X j.prop h

lemma tame_of_finite [LengthInf.Continuous C]
    (h : ∀ i : ℕ, elen (X.obj (op i)) ≠ ∞) : Tame X :=
  tame_of_stable _ fun i => ne_top_of_le_ne_top (h i) (elen_quot_le _)

variable {X}

lemma Tame.push_stable (hx : Tame X) (h : i ≤ j) :
    (stable X j).push (tr X h) = stable X i := by
  apply le_antisymm (push_stable_le X h)
  unfold stable
  rw [push_iInf_of_tendsto (hx j)]
  apply le_iInf
  intro k
  rw [← Subobject.image_comp, tr_comp]
  exact stable_le X _

section
variable [HasLimitsOfShape ℕᵒᵖ C] [Replete C]

lemma Tame.image_π (hx : Tame X) (i : ℕ) :
    imageSubobject (limit.π X (op i)) = stable X i := by
  apply le_antisymm (image_π_le_stable X i)
  let Y := Functor.ofOpSequence (X := fun i => (stable X i : C))
    fun i => Subobject.subRestrict _ (push_stable_le X i.le_succ)
  have epi (i : ℕ) : Epi (step Y i) := by
    rw [step, Functor.ofOpSequence_map_homOfLE_succ]
    exact (Subobject.epi_subRestrict_iff _ _).mpr (hx.push_stable _)
  let f : Y ⟶ X := NatTrans.ofOpSequence (fun i => (stable X i).arrow) (by
    intro i
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact Subobject.subRestrict_arrow ..)
  have fac : limMap f ≫ limit.π X (op i) = limit.π Y (op i) ≫ (stable X i).arrow :=
    limMap_π f _
  have : Epi (limit.π Y (op i)) := Replete.epi_π epi _
  calc
    _ = imageSubobject (limMap f ≫ limit.π X (op i)) := by
      rw [fac, Subobject.image_comp, Subobject.image_eq_top_iff.mpr inferInstance]
      exact (Subobject.push_arrow_top _).symm
    _ ≤ _ := by
      rw [Subobject.image_comp]
      exact Subobject.push_le_image ..

lemma Tame.image_π_post (hx : Tame X) {B : C} (f : X.obj (op i) ⟶ B) :
    imageSubobject (limit.π X (op i) ≫ f) =
      ⨅ j : Set.Ici i, imageSubobject (tr X j.prop ≫ f) := by
  simp only [Subobject.image_comp, hx.image_π]
  exact push_iInf_of_tendsto (hx i) f

lemma Tame.erk_π_post (hx : Tame X) {B : C} (f : X.obj (op i) ⟶ B) :
    erk (limit.π X (op i) ≫ f) =
      ⨅ j : Set.Ici i, erk (tr X j.prop ≫ f) := by
  simp only [← esize_imageSubobject, Subobject.image_comp, hx.image_π]
  refine le_antisymm (le_iInf fun j => esize_mono
    (Subobject.push_mono _ (stable_le X j.prop))) ?_
  apply ge_of_tendsto' ((continuous_esize.comp (ERankMetric.continuous_push f)).tendsto _
    |>.comp (hx i))
  intro j
  exact iInf_le _ j

lemma Tame.erk_π (hx : Tame X) (i : ℕ) :
    erk (limit.π X (op i)) = ⨅ j : Set.Ici i, erk (tr X j.prop) := by
  simpa using hx.erk_π_post (i := i) (𝟙 _)

end

variable {Y : ℕᵒᵖ ⥤ C}

omit [SubobjectComplete C] in
private lemma defect_tr_le (f : X ⟶ Y) (h : i ≤ j) (g : j ≤ k)
    (he : imageSubobject (f.app (op j)) ⊔ imageSubobject (tr Y g) = ⊤) :
    edefect (imageSubobject (tr Y h)) (imageSubobject (tr Y (h.trans g))) ≤
    edefect (imageSubobject (tr X h)) (imageSubobject (tr X (h.trans g))) := by
  have eq := congrArg (Subobject.push (tr Y h)) he
  have comm (a b : ℕ) (e : a ≤ b) : f.app (op b) ≫ tr Y e = tr X e ≫ f.app (op a) :=
    (f.naturality _).symm
  rw [Subobject.push_top, Subobject.push_sup, ← Subobject.image_comp, comm,
    ← Subobject.image_comp, tr_comp, Subobject.image_comp] at eq
  rw [← eq, edefect_sup_of_le _ le_rfl]
  apply le_trans _ (edefect_push_le (f.app (op i)) ..)
  apply edefect_antitone_right
  rw [← Subobject.image_comp, ← comm, Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma Tame.of_cover [LengthInf.Continuous C] (hx : Tame X) (f : X ⟶ Y)
    (he : ∀ {j k : ℕ} (g : j ≤ k),
      imageSubobject (f.app (op j)) ⊔ imageSubobject (tr Y g) = ⊤) :
    Tame Y := by
  intro i
  rw [tendsto_iff_edist_tendsto_0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp (hx i)) (fun _ => bot_le)
  intro j
  dsimp only
  rw [edist_eq_edefect (stable_le Y j.prop), edist_eq_edefect (stable_le X j.prop)]
  unfold stable
  have ha : Antitone (fun j : Set.Ici i => imageSubobject (tr Y j.prop)) :=
    fun j _ h => image_tr_le _ j.prop h
  rw [edefect_iInf _ ha.directed_ge]
  apply iSup_le
  intro k
  rcases le_total j.val k.val with h | h
  · exact (defect_tr_le f j.prop h (he h)).trans
      (edefect_antitone_right _ (stable_le X k.prop))
  · rw [edefect_of_le (image_tr_le _ k.prop h)]
    exact bot_le

section
omit [SubobjectComplete C] [LengthInf C]
variable {B : C}

private lemma cover_biprod {A D : C} (f : D ⟶ (B ⊞ A)) (hf : Epi (f ≫ biprod.fst)) :
    imageSubobject biprod.inr ⊔ imageSubobject f = ⊤ := by
  apply top_le_iff.mp
  let p : (B ⊞ A) ⟶ B := biprod.fst
  have ker : kernelSubobject p ≤ imageSubobject biprod.inr := by
    set K := kernelSubobject p
    have eq : K.arrow ≫ biprod.snd ≫ biprod.inr = K.arrow := by
      ext
      · rw [Category.assoc, Category.assoc, biprod.inr_fst, comp_zero, comp_zero]
        exact (Subobject.le_kernel_iff.mp (le_refl K)).symm
      · simp
    rw [← Subobject.image_arrow K, ← eq, ← Category.assoc, Subobject.image_comp]
    exact Subobject.push_le_image ..
  apply le_trans _ (sup_le_sup_right ker _)
  rw [← Subobject.pull_push, ← Subobject.image_comp, Subobject.image_eq_top_iff.mpr hf,
    Subobject.pull_top]

variable (X) (f : ∀ i : ℕ, B ⟶ X.obj (op i))

private def affIn : X ⟶ affine X f :=
  NatTrans.ofOpSequence (fun _ => biprod.inr) fun n => by
    rw [show (affine X f).map _ = _ from step_affine X f n]
    change step X n ≫ biprod.inr = biprod.inr ≫ affineStep X f n
    ext <;> simp [affineStep]

private lemma epi_tr_fst (h : i ≤ j) :
    Epi (tr (affine X f) h ≫ biprod.fst) := by
  let p : affine X f ⟶ (Functor.const _).obj B :=
    NatTrans.ofOpSequence (fun _ => biprod.fst) fun n => by
      rw [show (affine X f).map _ = _ from step_affine X f n]
      change affineStep X f n ≫ biprod.fst = biprod.fst ≫ 𝟙 B
      simp [affineStep]
  have eq : tr (affine X f) h ≫ biprod.fst = biprod.fst :=
    (p.naturality (homOfLE h).op).trans (Category.comp_id _)
  rw [eq]
  exact inferInstanceAs (Epi (biprod.fst : (B ⊞ X.obj (op j)) ⟶ B))

end

variable [LengthInf.Continuous C] [HasCountableLimits C] [Replete C]

theorem Tame.acyclic (hx : Tame X) : Acyclic X := by
  apply acyclic_of_affine
  have hy : Tame (affine X (π X)) := hx.of_cover (affIn X _) fun g =>
    cover_biprod _ (epi_tr_fst X _ g)
  rw [← Subobject.image_eq_top_iff, ← affineπ_fst _ _ 0]
  refine (hy.image_π_post (i := 0) biprod.fst).trans ?_
  apply top_le_iff.mp
  exact le_iInf fun j => (Subobject.image_eq_top_iff.mpr (epi_tr_fst X _ j.prop)).ge

theorem acyclic_of_finite (h : ∀ i : ℕ, elen (X.obj (op i)) ≠ ∞) :
    Acyclic X := (tame_of_finite X h).acyclic

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
