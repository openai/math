module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Actions of depths on subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

universe u

variable {A : Arith.{u}}

namespace Depth

variable {X Y Z : A.C}
variable (d e : Depth A)

open Subobject

lemma down_mono {d e : Depth A} (h : d ≤ e) (X : A.C) : e.down X ≤ d.down X := by
  change imageSubobject _ ≤ imageSubobject _
  simp only [← inc_tr h X, image_comp]
  exact push_le_image _ _

lemma onSub_eq (S : Subobject X) :
    d.onSub S = imageSubobject (d.tr S ≫ S.arrow) :=
  (image_comp _ _).symm

lemma onSub_le (S : Subobject X) : d.onSub S ≤ S := by
  unfold onSub
  exact le_trans (push_le_image _ _) (by rw [imageSubobject_mono, mk_arrow])


lemma onSub_eq_push_fmap (S : Subobject X) :
    d.onSub S = (S.fmap d.functor).push (d.transition.app X) := by
  rw [onSub_eq]
  simp only [naturality, image_comp]
  rfl

lemma onSub_mono {S T : Subobject X} (h : S ≤ T) : d.onSub S ≤ d.onSub T := by
  rw [onSub_eq_push_fmap, onSub_eq_push_fmap]
  exact push_mono _ (fmap_mono _ h)

lemma onSub_anti {d e : Depth A} (h : d ≤ e) (S : Subobject X) :
    e.onSub S ≤ d.onSub S :=
  push_mono _ (down_mono h S)

lemma onSub_push (f : X ⟶ Y) (S : Subobject X) :
    d.onSub (S.push f) = (d.onSub S).push f := by
  simp only [onSub_eq_push_fmap, fmap_push, ← push_comp]
  rw [d.transition.naturality f, Functor.id_map]

@[simp] lemma onSub_bot : d.onSub (⊥ : Subobject X) = ⊥ := le_bot_iff.mp (d.onSub_le _)

@[simp] lemma onSub_top (X : A.C) : d.onSub (⊤ : Subobject X) = d.down X := by
  rw [onSub_eq_push_fmap, fmap_top, push_top]
  rfl

lemma onSub_sup (S T : Subobject X) :
    d.onSub (S ⊔ T) = d.onSub S ⊔ d.onSub T := by
  simp only [onSub_eq_push_fmap, fmap_sup, push_sup]

instance [Bundle X] : Mono (d.transition.app X) :=
  inferInstanceAs (Mono (d.tr X))

lemma onSub_inf [Bundle X] (S T : Subobject X) :
    d.onSub (S ⊓ T) = d.onSub S ⊓ d.onSub T := by
  simp only [onSub_eq_push_fmap, fmap_inf, push_inf]

lemma onSub_image (f : X ⟶ Y) :
    d.onSub (imageSubobject f) = imageSubobject (d.tr X ≫ f) := by
  rw [← push_top, onSub_push, onSub_top, image_comp]
  rfl

lemma onSub_kernel (f : X ⟶ Y) [Bundle Y] :
    d.onSub (kernelSubobject f) = d.down X ⊓ kernelSubobject f := by
  rw [onSub_eq_push_fmap, fmap_kernel]
  have aux : kernelSubobject (d.functor.map f ≫ d.transition.app Y) = _ :=
    (kernel_comp ..).trans (by rw [kernel_eq_bot_iff.mpr (by infer_instance), pull_bot])
  simp only [← aux, d.transition.naturality f]
  rw [kernel_comp, push_pull]
  rfl

lemma onSub_of_saturated (S : Subobject X) (h : Saturated S) :
    d.onSub S = d.down X ⊓ S := by
  let : Bundle S.quot := h
  have := d.onSub_kernel S.proj
  rwa [← pull_bot, pull_proj_bot] at this

instance : IsIso ((0 : Depth A).tr X) := by unfold tr; infer_instance

@[simp] lemma zero_down (X : A.C) : (0 : Depth A).down X = ⊤ :=
  image_eq_top_iff.mpr inferInstance

@[simp] lemma zero_onSub (S : Subobject X) : (0 : Depth A).onSub S = S := by
  rw [onSub, zero_down, push_arrow_top]

lemma add_onSub (S : Subobject X) :
    (d+e).onSub S = e.onSub (d.onSub S) := by
  rw [onSub_eq, d.onSub_eq, onSub_image,
    ← image_comp_epi (d.compIso e _).hom, compIso_hom_tr_assoc]

lemma add_down (X : A.C) : (d+e).down X = e.onSub (d.down X) := by
  simpa using add_onSub d e (⊤ : Subobject X)

lemma onSub_le_down (S : Subobject X) : d.onSub S ≤ d.down X :=
  (d.onSub_mono le_top).trans_eq (d.onSub_top _)

lemma onSub_le_onSub_iff [Bundle X] {S T : Subobject X} :
    d.onSub S ≤ d.onSub T ↔ S ≤ T := by
  rw [onSub_eq_push_fmap, onSub_eq_push_fmap]
  exact (push_le_push_iff _).trans (fmap_le_fmap_iff _ _ _)

lemma exists_onSub_eq {S : Subobject X} (h : S ≤ d.down X) :
    ∃ T : Subobject X, d.onSub T = S := by
  let P := S.pull (d.transition.app X)
  let i := d.functor.objObjPreimageIso (P : A.C)
  refine ⟨imageSubobject (d.functor.preimage (i.hom ≫ P.arrow)), ?_⟩
  rw [onSub_eq_push_fmap, fmap_image, Functor.map_preimage, image_comp_epi, imageSubobject_mono,
    mk_arrow]
  exact push_pull_of_le h

lemma down_unit : d.down (𝟙_ A.C) = d.sub := by
  have key : d.tr (𝟙_ A.C) = (λ_ d.obj).hom ≫ d.ι := by unfold tr; monoidal
  unfold down
  simp only [key, image_comp_epi]
  rw [imageSubobject_mono]
  exact mk_arrow _

lemma add_sub : (d+e).sub = e.onSub d.sub := by rw [← down_unit, add_down, down_unit]

instance : IsOrderedCancelAddMonoid (Depth A) where
  add_le_add_left _ _ h _ := by
    rwa [le_def, add_sub, add_sub, onSub_le_onSub_iff]
  le_of_add_le_add_left c d e h := by
    rwa [add_comm c d, add_comm c e, le_def, add_sub, add_sub, onSub_le_onSub_iff] at h

@[simp] lemma nonneg : 0 ≤ d := le_top (a := d.sub)

lemma proj_spec {d e : Depth A} (h : d ≤ e) (S : Cut X) :
    (e.spec S).push (proj h X) = d.spec S := by
  rw [spec, ← push_comp, π_proj]
  rfl

lemma kernel_π (X : A.C) : kernelSubobject (d.π X) = d.down X := by
  rw [← pull_bot, pull_proj_bot]

lemma kernel_band (X : A.C) [Bundle X] : kernelSubobject (band d e X) = ⊥ := by
  apply pull_injective (e.π _)
  rw [← kernel_comp, π_band, kernel_comp, kernel_π, pull_bot, kernel_π]
  rw [add_down, down, onSub_image, image_comp]
  exact pull_push_of_mono _ _

instance (X : A.C) [Bundle X] : Mono (band d e X) := kernel_eq_bot_iff.mp (kernel_band d e X)

lemma image_band (X : A.C) :
    imageSubobject (band d e X) = (d.down X).push ((d+e).π X) := by
  rw [← image_comp_epi (e.π _), π_band, image_comp]
  rfl

lemma kernel_proj_add (h : d ≤ d+e) (X : A.C) :
    kernelSubobject (proj h X) = imageSubobject (band d e X) := by
  apply pull_injective ((d+e).π X)
  rw [← kernel_comp, π_proj, kernel_π, image_band]
  exact (pull_push_of_le (by rw [kernel_π]; exact down_mono h X)).symm

lemma redMap_image (f : X ⟶ Y) :
    imageSubobject (d.redMap f) = (imageSubobject f).push (d.π Y) := by
  rw [← image_comp_epi (d.π _), π_redMap, image_comp]

lemma redMap_pull_kernel (f : X ⟶ Y) :
    (kernelSubobject (d.redMap f)).pull (d.π X) = (d.down Y).pull f := by
  rw [← kernel_comp, π_redMap, kernel_comp, kernel_π]

lemma kills_iff_down : d.Kills X ↔ d.down X = ⊥ := image_eq_bot_iff.symm

lemma push_down_of_epi (f : X ⟶ Y) [Epi f] :
    (d.down X).push f = d.down Y := by
  rw [← onSub_top, ← onSub_push, push_top, image_eq_top_iff.mpr inferInstance, onSub_top]

lemma kills_red (X : A.C) : d.Kills (d.red X) := by
  rw [kills_iff_down, ← push_down_of_epi d (d.π X), push_eq_bot_iff, kernel_π]

lemma kills_quot_iff (S : Subobject X) : d.Kills S.quot ↔ d.down X ≤ S := by
  rw [kills_iff_down, ← push_down_of_epi d S.proj, push_eq_bot_iff, ← pull_bot, pull_proj_bot]

lemma Kills.of_mono {d : Depth A} (h : d.Kills X) (f : Y ⟶ X) [Mono f] : d.Kills Y := by
  unfold Kills
  rw [← cancel_mono f, naturality, h, comp_zero, zero_comp]

lemma Kills.of_epi {d : Depth A} (h : d.Kills X) (f : X ⟶ Y) [Epi f] : d.Kills Y := by
  rw [kills_iff_down] at *
  rw [← push_down_of_epi d f, h, push_bot]

lemma redMap_kernel_epi (f : X ⟶ Y) [Epi f] :
    kernelSubobject (d.redMap f) = (kernelSubobject f).push (d.π X) := by
  apply pull_injective (d.π X)
  rw [redMap_pull_kernel, ← push_down_of_epi d f, pull_push, pull_push, kernel_π]
  exact sup_comm _ _

end Depth

namespace Shift

lemma monotone (v : Shift A) : Monotone v := by
  intro s t h
  rcases le_total s 0 with hs|hs
  · rw [v.of_nonpos hs]; simp
  · obtain ⟨r,rfl⟩ := exists_add_of_le h
    rw [v.map_add hs (by simpa using h)]
    simp

end Shift

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
