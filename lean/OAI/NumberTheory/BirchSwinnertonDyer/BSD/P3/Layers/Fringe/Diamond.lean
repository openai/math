module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# No extra top-degree kernel

Exact ladder: pulling an image subobject along the middle horizontal.
Then the form needed at top degree in the layer recipe. Since there
we constantly send subgroups through the wire, transport via an iso,
then push to the pages, it is convenient to also bundle that operation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex BSD.SharedCat
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

namespace BSD.P3.Layers.Fringe

variable {D : Type*} [Category* D] [Abelian D]

lemma exact_image {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) :
    imageSubobject f = kernelSubobject g :=
  h.sc.exact_iff_image_eq_kernel.mp h.exact

lemma diamond {A B C D' X Y Z T : D}
    {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D'}
    {f' : X ⟶ Y} {g' : Y ⟶ Z} {h' : Z ⟶ T}
    {a : A ⟶ X} {b : B ⟶ Y} {c : C ⟶ Z} {d : D' ⟶ T}
    (r : ExactPair f g) (s : ExactPair g h)
    (r' : ExactPair f' g') (s' : ExactPair g' h')
    (i : a ≫ f' = f ≫ b) (j : b ≫ g' = g ≫ c) (k : c ≫ h' = h ≫ d)
    (ep : Epi a) (mo : Mono d)
    (P : Subobject C) :
    (P.push c).pull g' = (P.pull g).push b := by
  have him : (imageSubobject g').pull c = imageSubobject g := by
    rw [exact_image s', exact_image s, ← kernel_comp, k, kernel_comp, kernel_eq_bot_iff.mpr mo,
      pull_bot]
  have ker : kernelSubobject g' ≤ (P.pull g).push b := by
    rw [← exact_image r', ← image_comp_epi a, i, image_comp, exact_image r]
    exact push_mono _ (kernel_le_pull ..)
  rw [← pull_push_of_le ker, ← push_comp, j, push_comp, push_pull,
    inf_comm, ← him, push_inf_pull, pull_inf,
    pull_eq_top_iff.mpr le_rfl, inf_top_eq]

variable {C : Type*} [Category* C]
  {W : C ⥤ D} {X Y : C} {Z T : D}

/-- Typical β: W X ≅ H(art) → H(pg). Send a subgroup of X to pages. -/
def post (β : W.obj X ⟶ Z) (P : Subobject X) : Subobject Z :=
  (P.fmap W).push β

lemma post_mono (β : W.obj X ⟶ Z) : Monotone (post β) :=
  fun _ _ h ↦ push_mono _ (fmap_mono _ h)

lemma post_top (β : W.obj X ⟶ Z) :
    post β ⊤ = imageSubobject β := by
  rw [post, fmap_top, push_top]

lemma post_top_epi (i : W.obj X ⟶ T) [Epi i] (α : T ⟶ Z) :
    post (i ≫ α) ⊤ = imageSubobject α := by
  rw [post_top, image_comp_epi]

variable [Abelian C]

lemma post_bot (β : W.obj X ⟶ Z) [W.PreservesZeroMorphisms] : post β ⊥ = ⊥ := by
  rw [post, fmap_bot, push_bot]

lemma post_finset_sup [W.Additive] [W.PreservesEpimorphisms]
    (β : W.obj X ⟶ Z) {ι : Type*} (s : Finset ι) (P : ι → Subobject X) :
    post β (s.sup P) = s.sup (fun i ↦ post β (P i)) := by
  rw [post, fmap_finset_sup, push_finset_sup]
  rfl

lemma post_push [W.PreservesEpimorphisms]
    {β : W.obj X ⟶ Z} {γ : W.obj Y ⟶ T} {f : X ⟶ Y} {g : Z ⟶ T}
    (e : β ≫ g = W.map f ≫ γ) (P : Subobject X) :
    post γ (P.push f) = (post β P).push g := by
  rw [post, post, fmap_push, ← push_comp, ← e, push_comp]

variable [PreservesFiniteLimits W]
  {E : Type*} [Category* E] {x y z : E}
  {A B : E ⥤ CochainComplex D ℤ}

lemma post_pull (d : ℤ) (e : A ⟶ B) {f : x ⟶ y} {g : y ⟶ z}
    (r : IsSES (A.map f) (A.map g))
    (s : IsSES (B.map f) (B.map g))
    (low : IsIso (homologyMap (e.app z) (d-1))) (high : Mono (homologyMap (e.app z) d))
    {i : (A.obj x).homology d ≅ W.obj X} {j : (A.obj y).homology d ≅ W.obj Y}
    {F : X ⟶ Y}
    (h : homologyMap (A.map f) d ≫ j.hom = i.hom ≫ W.map F)
    (P : Subobject Y) :
    (post (j.inv ≫ homologyMap (e.app y) d) P).pull (homologyMap (B.map f) d) =
      post (i.inv ≫ homologyMap (e.app x) d) (P.pull F) := by
  have k := r.ladder s (e.app x) (e.app y) (e.app z)
    (e.naturality f).symm (e.naturality g).symm
  rw [post, post, push_comp, push_comp, ← pull_iso, ← pull_iso,
    diamond (r.les.exact₁' _ _ (sub_add_cancel d 1)) (r.les.exact₂ d)
      (s.les.exact₁' _ _ _) (s.les.exact₂ d)
      (k.comm₃' _ _ _) (k.comm₁ d) (k.comm₂ d) inferInstance high,
    ← pull_comp, h, pull_comp, fmap_pull]

lemma image_parts {ι : Type*} [Fintype ι] {L : ι → D} (p : Parts L Z) (f : Z ⟶ T) :
    Finset.univ.sup (fun i ↦ imageSubobject (p.ι i ≫ f)) = imageSubobject f := by
  apply eq_of_forall_ge_iff
  intro S
  rw [← pull_proj_bot S, pull_bot]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies, image_le_kernel_iff,
    Category.assoc]
  exact ⟨fun h ↦ p.ι_ext (by simp only [h, comp_zero, implies_true]),
    fun h _ ↦ by rw [h, comp_zero]⟩

end BSD.P3.Layers.Fringe

end OAI.NumberTheory.BirchSwinnertonDyer
