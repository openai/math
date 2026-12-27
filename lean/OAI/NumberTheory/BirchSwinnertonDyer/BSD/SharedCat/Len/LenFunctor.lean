module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Length estimates for functors

Given a length `L` on the target of `F`, account for rank, size and defect
after applying `F` via `L` of the image, subobject and grade objects sent
across. Always an upper bound for rank and size. Also for defect under
left or right exactness. Equality under exactness.
-/

@[expose] public section

noncomputable section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable (L : Len D M) (F : C ⥤ D)
variable {X Y : C}

omit [Abelian C] in
theorem size_fmap [F.PreservesMonomorphisms] (S : Subobject X) :
    L.size (S.fmap F) = L (F.obj S) :=
  L.rk_of_mono (F.map S.arrow)

theorem rk_map [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] (f : X ⟶ Y) :
    L.rk (F.map f) = L (F.obj (imageSubobject f)) := by
  rw [← L.size_imageSubobject, ← Subobject.fmap_image, L.size_fmap]

private theorem kernel_map_proj_left [PreservesFiniteLimits F] (T : Subobject X) :
    kernelSubobject (F.map T.proj) = T.fmap F := by
  rw [← Subobject.fmap_kernel, ← Subobject.pull_bot, Subobject.pull_proj_bot]

private theorem kernel_map_proj_right [PreservesFiniteColimits F] (T : Subobject X) :
    kernelSubobject (F.map T.proj) = T.fmap F := by
  rw [← kernelSubobject_comp_mono _ (PreservesCokernel.iso F T.arrow).hom]
  unfold Subobject.proj
  simp only [PreservesCokernel.π_iso_hom]
  exact ((ShortComplex.exact_iff_image_eq_kernel _).mp
    (ShortComplex.exact_cokernel (F.map T.arrow))).symm

theorem defect_fmap_eq_rk_map (S T : Subobject X)
    (h : kernelSubobject (F.map T.proj) = T.fmap F) :
    L.defect (S.fmap F) (T.fmap F) = L.rk (F.map (S.arrow ≫ T.proj)) := by
  rw [F.map_comp, L.rk_comp_eq_defect, h]
  rfl

theorem defect_fmap [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (S T : Subobject X) :
    L.defect (S.fmap F) (T.fmap F) = L (F.obj (T.grade S)) := by
  rw [L.defect_fmap_eq_rk_map F S T (kernel_map_proj_left ..)]
  exact L.rk_map ..

section Ordered

variable [IsOrderedAddMonoid M]

omit [Abelian C] in
theorem size_fmap_le (S : Subobject X) :
    L.size (S.fmap F) ≤ L (F.obj S) :=
  L.rk_le_len_source (F.map S.arrow)

theorem rk_map_le (f : X ⟶ Y) :
    L.rk (F.map f) ≤ L (F.obj (imageSubobject f)) :=
  (L.size_mono (Subobject.image_le_fmap ..)).trans (L.size_fmap_le ..)

theorem defect_fmap_le_of_leftExact [PreservesFiniteLimits F] (S T : Subobject X) :
    L.defect (S.fmap F) (T.fmap F) ≤ L (F.obj (T.grade S)) := by
  rw [L.defect_fmap_eq_rk_map F S T (kernel_map_proj_left ..)]
  exact L.rk_map_le ..

theorem defect_fmap_le_of_rightExact [PreservesFiniteColimits F] (S T : Subobject X) :
    L.defect (S.fmap F) (T.fmap F) ≤ L (F.obj (T.grade S)) := by
  rw [L.defect_fmap_eq_rk_map F S T (kernel_map_proj_right ..)]
  exact L.rk_map_le ..

end Ordered

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem rk_map_eq_precomp (f : X ⟶ Y) : L.rk (F.map f) = (L.precomp F).rk f :=
  L.rk_map F f

theorem size_fmap_eq_precomp (S : Subobject X) :
    L.size (S.fmap F) = (L.precomp F).size S :=
  L.size_fmap F S

theorem defect_fmap_eq_precomp (S T : Subobject X) :
    L.defect (S.fmap F) (T.fmap F) = (L.precomp F).defect S T :=
  L.defect_fmap F S T

theorem faithful_of_precomp (h : (L.precomp F).Faithful) : F.Faithful where
  map_injective {X Y f g} hf := by
    have := F.additive_of_preserves_binary_products
    rw [← sub_eq_zero, ← (L.precomp F).rk_eq_zero h, ← L.rk_map_eq_precomp,
      F.map_sub, hf, sub_self, L.rk_zero]

end Exact

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len
