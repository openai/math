module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-!
Subobject calculations for diagrams and direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


section
variable {X Y Z T : C} {i : X ⟶ Z} {j : Y ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y}

theorem image_epi (f : X ⟶ Y) (_ : Epi f := by infer_instance) :
    imageSubobject f = ⊤ := image_eq_top_iff.mpr inferInstance

theorem kernel_mono (f : X ⟶ Y) (_ : Mono f := by infer_instance) :
    kernelSubobject f = ⊥ := kernel_eq_bot_iff.mpr inferInstance

theorem image_comp_epi (f : X ⟶ Y) (g : Y ⟶ Z) (_ : Epi f := by infer_instance) :
    imageSubobject (f ≫ g) = imageSubobject g := by rw [image_comp,image_epi f,push_top]

theorem kernel_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) (_ : Mono g := by infer_instance) :
    kernelSubobject (f ≫ g) = kernelSubobject f := by rw [kernel_comp,kernel_mono g,pull_bot]

theorem Same.image (h : Same i j) : imageSubobject i = imageSubobject j := by cases h; rfl

theorem Same.kernel (h : Same p q) : kernelSubobject p = kernelSubobject q := by cases h; rfl

theorem image_le_image_iff [Mono j] :
    imageSubobject i ≤ imageSubobject j ↔ ∃ f, f ≫ j = i := by
  rw [image_le_iff,imageSubobject_mono,mk_factors_iff]; rfl

theorem image_kernel_of_lift {i : X ⟶ Z} {q : Z ⟶ Y} (z : i ≫ q = 0)
    (h : ∀ {A} (f : A ⟶ Z), f ≫ q = 0 → ∃ g, g ≫ i = f) :
    kernelSubobject q = imageSubobject i := by
  apply le_antisymm _ (image_le_kernel_iff.mpr z)
  obtain ⟨g,e⟩ := h _ (le_kernel_iff.mp le_rfl)
  simpa [e,imageSubobject_mono] using imageSubobject_comp_le g i

theorem ses_of_kernel [Mono i] [IsSplitEpi q] (h : kernelSubobject q = imageSubobject i) :
    Ses i q :=
  ses_of_lift (image_le_kernel_iff.mp h.ge) fun _ z =>
    image_le_image_iff.mp ((image_le_kernel_iff.mpr z).trans h.le)

theorem Ses.kernel (h : Ses i q) : kernelSubobject q = imageSubobject i :=
  image_kernel_of_lift h.zero h.lift

theorem mono_comp_iff (j : X ⟶ Z) (q : Z ⟶ Y) [Mono j] :
    Mono (j ≫ q) ↔ imageSubobject j ⊓ kernelSubobject q = ⊥ := by
  rw [← kernel_eq_bot_iff, kernel_comp, ← (push_injective j).eq_iff,push_pull,push_bot]

theorem epi_comp_iff (j : X ⟶ Z) (q : Z ⟶ Y) [Epi q] :
    Epi (j ≫ q) ↔ kernelSubobject q ⊔ imageSubobject j = ⊤ := by
  rw [← image_eq_top_iff, image_comp, ← (pull_injective q).eq_iff,pull_push,pull_top]

theorem iso_comp_iff (j : X ⟶ Z) (q : Z ⟶ Y) [Mono j] [Epi q] :
    IsIso (j ≫ q) ↔ IsCompl (kernelSubobject q) (imageSubobject j) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, inf_comm, ← mono_comp_iff, ← epi_comp_iff]
  exact ⟨fun _ => ⟨inferInstance,inferInstance⟩, fun ⟨_,_⟩ => isIso_of_mono_of_epi _⟩

theorem Duo.mono (h : Duo i j) : Mono i := by have := h.split; infer_instance

theorem Duo.isCompl (h : Duo i j) : IsCompl (imageSubobject i) (imageSubobject j) := by
  have := h.symm.mono
  have := h.ses.epi
  rw [← h.ses.kernel, ← iso_comp_iff,h.rr]; infer_instance

theorem duo_of_isCompl (_ : Mono i) (_ : Mono j)
    (h : IsCompl (imageSubobject i) (imageSubobject j)) : Duo i j := by
  let q := (imageSubobject i).proj
  have : Epi q := by unfold q; infer_instance
  have ker : kernelSubobject q = imageSubobject i := by rw [← pull_bot,pull_proj_bot]
  have iso : IsIso (j ≫ q) := (iso_comp_iff j q).mpr (ker.symm ▸ h)
  have : IsSplitEpi q := splitEpi_right j q (by infer_instance)
  exact (ses_of_kernel ker).duo j iso

theorem kernel_le_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernelSubobject f ≤ kernelSubobject (f ≫ g) := by rw [kernel_comp]; exact kernel_le_pull ..

variable {f : X ⟶ Y} {g : Y ⟶ Z} {l : X ⟶ T} {r : T ⟶ Z}

theorem image_map (e : f ≫ g = l ≫ r) :
    MapsTo g (imageSubobject f) (imageSubobject r) := by
  rw [MapsTo,← image_comp,e]; exact imageSubobject_comp_le ..

theorem image_square (e : f ≫ g = l ≫ r) (_ : Epi l := by infer_instance) :
    push g (imageSubobject f) = imageSubobject r := by
  rw [← image_comp,e,image_comp_epi l]

theorem kernel_map (e : f ≫ g = l ≫ r) :
    MapsTo f (kernelSubobject l) (kernelSubobject g) := by
  rw [mapsTo_iff_le_pull,← kernel_comp,e]; exact kernel_le_comp ..

theorem kernel_square (e : f ≫ g = l ≫ r) (_ : Mono r := by infer_instance) :
    pull f (kernelSubobject g) = kernelSubobject l := by
  rw [← kernel_comp,e,kernel_comp_mono _ r]

end

section
variable {A : Type*} [Preorder A] (F : Net A C) {x y z t : A}

theorem image_go_eq (e : x = y) {l : x ≤ z} {r : y ≤ z} :
    imageSubobject (F.go l) = imageSubobject (F.go r) := by subst e; rfl

theorem kernel_go_eq (e : y = z) {l : x ≤ y} {r : x ≤ z} :
    kernelSubobject (F.go l) = kernelSubobject (F.go r) := by subst e; rfl

theorem go_iso {C : Type*} [Category* C] [Abelian C] {A : Type*} [Preorder A]
    (F : Net A C) {x y : A} (e : x = y) (l : x ≤ y := e.le) : IsIso (F.go l) := by
  subst e; rw [F.go_refl]; infer_instance

theorem image_go_le (g : x ≤ y) {l : x ≤ z} {r : y ≤ z} :
    imageSubobject (F.go l) ≤ imageSubobject (F.go r) := by
  rw [F.go_via _ g r]; exact imageSubobject_comp_le ..

theorem kernel_go_le (g : y ≤ z) {l : x ≤ y} {r : x ≤ z} :
    kernelSubobject (F.go l) ≤ kernelSubobject (F.go r) := by
  rw [F.go_via _ l g]; exact kernel_le_comp ..

theorem push_go (l : x ≤ y) (r : y ≤ z) :
    push (F.go r) (imageSubobject (F.go l)) = imageSubobject (F.go (l.trans r)) := by
  rw [← image_comp,F.go_go]

theorem pull_go (l : x ≤ y) (r : y ≤ z) :
    pull (F.go l) (kernelSubobject (F.go r)) = kernelSubobject (F.go (l.trans r)) := by
  rw [← kernel_comp,F.go_go]

theorem image_go_square {l : x ≤ y} {r : y ≤ z} (g : x ≤ t) {k : t ≤ z}
    (epi : Epi (F.go g)) :
    push (F.go r) (imageSubobject (F.go l)) = imageSubobject (F.go k) :=
  image_square ((F.go_go ..).trans (F.go_via _ g k)) epi

theorem kernel_go_square {l : x ≤ y} {r : y ≤ z} {g : x ≤ t} (k : t ≤ z)
    (mono : Mono (F.go k)) :
    pull (F.go l) (kernelSubobject (F.go r)) = kernelSubobject (F.go g) :=
  kernel_square ((F.go_go ..).trans (F.go_via _ g k)) mono

variable {F} {G : Net A C} (α : F ⟶ G)

theorem image_go_natural (g : x ≤ y) :
    MapsTo (α.app y) (imageSubobject (F.go g)) (imageSubobject (G.go g)) :=
  image_map (α.go_naturality g)

theorem kernel_go_natural (g : x ≤ y) :
    MapsTo (α.app x) (kernelSubobject (F.go g)) (kernelSubobject (G.go g)) :=
  kernel_map (α.go_naturality g).symm

end

section
variable {X Y Z : C} {i : X ⟶ Z} {j : Y ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y}
  {U : Subobject X} {V : Subobject Y} {S : Subobject Z}

theorem push_split (e : i ≫ p = 𝟙 _) (hi : MapsTo i U S) (hp : MapsTo p S U) :
    S.push p = U := by
  apply le_antisymm hp
  simpa only [← push_comp,e,push_id] using push_mono p hi

theorem pull_split (e : i ≫ p = 𝟙 _) (hi : MapsTo i U S) (hp : MapsTo p S U) :
    S.pull i = U := by
  apply le_antisymm _ hi.le_pull
  simpa only [← pull_comp,e,pull_id] using pull_mono i hp.le_pull

theorem Sums.decompose (h : Sums i j p q)
    (hi : MapsTo i U S) (hj : MapsTo j V S) (hp : MapsTo p S U) (hq : MapsTo q S V) :
    U.push i ⊔ V.push j = S := by
  apply le_antisymm (sup_le hi hj)
  rw [← push_id S, ← h.total] -- only on left
  exact (push_add_le ..).trans (sup_le_sup ((push_comp ..).le.trans (push_mono i hp))
    ((push_comp ..).le.trans (push_mono j hq)))

end

section
variable {A : Type*} [Preorder A] {F : Net (I → A) C} {i : I} {a b : A} {s x y : I → A}
  (hx : Loc i s x a) (hy : Loc i s y b)
  {X : Subobject (F.obj x)} {Y : Subobject (F.obj y)}
  (f : (axis F i).obj a ⟶ (axis F i).obj b)
  (hf : MapsTo (slide hx hy f) X Y)
  (hg : ∀ g, MapsTo (slide hy hx g) Y X)
include hf hg

theorem push_slide [IsSplitEpi f] : X.push (slide hx hy f) = Y :=
  push_split (by rw [slide_comp, IsSplitEpi.id,slide_id]) (hg (section_ f)) hf

theorem pull_slide [IsSplitMono f] : Y.pull (slide hx hy f) = X :=
  pull_split (by rw [slide_comp, IsSplitMono.id,slide_id]) hf (hg (retraction f))

end

section
variable {A : Type*} [Preorder A] {F : Net (I → A) C} {i : I} {a b : A}
  {s t x y x' y' : I → A}
  (hx : Loc i s x a) (hy : Loc i s y b) (hx' : Loc i t x' a) (hy' : Loc i t y' b)
  (g : s ≤ t)
  (f : (axis F i).obj a ⟶ (axis F i).obj b)

theorem image_slide :
    MapsTo (slide hx' hy' f)
      (imageSubobject (F.go (hx.le_same hx' g))) (imageSubobject (F.go (hy.le_same hy' g))) :=
  image_map (slide_natural hx hy hx' hy' f g)

theorem kernel_slide :
    MapsTo (slide hx hy f)
      (kernelSubobject (F.go (hx.le_same hx' g))) (kernelSubobject (F.go (hy.le_same hy' g))) :=
  kernel_map (slide_natural hx hy hx' hy' f g).symm

theorem push_image_slide [IsSplitEpi f] :
    push (slide hx' hy' f) (imageSubobject (F.go (hx.le_same hx' g))) =
      imageSubobject (F.go (hy.le_same hy' g)) :=
  push_slide hx' hy' _ (image_slide hx hy hx' hy' g _) (image_slide hy hx hy' hx' g)

theorem pull_image_slide [IsSplitMono f] :
    pull (slide hx' hy' f) (imageSubobject (F.go (hy.le_same hy' g))) =
      imageSubobject (F.go (hx.le_same hx' g)) :=
  pull_slide hx' hy' _ (image_slide hx hy hx' hy' g _) (image_slide hy hx hy' hx' g)

theorem push_kernel_slide [IsSplitEpi f] :
    push (slide hx hy f) (kernelSubobject (F.go (hx.le_same hx' g))) =
      kernelSubobject (F.go (hy.le_same hy' g)) :=
  push_slide hx hy _ (kernel_slide hx hy hx' hy' g _) (kernel_slide hy hx hy' hx' g)

theorem pull_kernel_slide [IsSplitMono f] :
    pull (slide hx hy f) (kernelSubobject (F.go (hy.le_same hy' g))) =
      kernelSubobject (F.go (hx.le_same hx' g)) :=
  pull_slide hx hy _ (kernel_slide hx hy hx' hy' g _) (kernel_slide hy hx hy' hx' g)

end

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
