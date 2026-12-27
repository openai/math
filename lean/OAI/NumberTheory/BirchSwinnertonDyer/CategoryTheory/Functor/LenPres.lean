module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Functor

open Limits BSD.SharedCat

variable {C D E : Type*} [Category* C] [Abelian C] [Length C]
  [Category* D] [Abelian D] [Length D] [Category* E] [Abelian E] [Length E]

/-- Functor preserves standard length. -/
def LenPres (F : C ⥤ D) : Prop := ∀ X, len (F.obj X) = len X

namespace LenPres

theorem id : (𝟭 C).LenPres := fun _ => rfl

variable {F : C ⥤ D} (h : F.LenPres)
include h

theorem comp {G : D ⥤ E} (hG : G.LenPres) : (F ⋙ G).LenPres :=
  fun X => (hG _).trans (h X)

theorem iso {G : C ⥤ D} (e : F ≅ G) : G.LenPres :=
  fun X => (len_iso (e.symm.app X)).trans (h X)

variable [PreservesFiniteLimits F] {X Y : C}

theorem size_fmap (S : Subobject X) :
    size (S.fmap F) = size S := by
  rw [Subobject.fmap_eq_mk, size_mk, h]
  rfl

variable [PreservesFiniteColimits F]

theorem rk_map (f : X ⟶ Y) :
    rk (F.map f) = rk f := by
  simpa only [Subobject.fmap_image, size_imageSubobject] using h.size_fmap (imageSubobject f)

theorem faithful : F.Faithful where
  map_injective := by
    intro X Y f g e
    have := F.additive_of_preserves_binary_products
    rw [← sub_eq_zero, ← rk_eq_zero, ← h.rk_map, F.map_sub, e, sub_self, rk_zero]

theorem isometry_fmap : Isometry (Subobject.fmap F (X := X)) := by
  have := F.additive_of_preserves_binary_products
  refine Isometry.of_dist_eq (fun S T => ?_)
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq,
    ← Subobject.fmap_inf, ← Subobject.fmap_sup, h.size_fmap, h.size_fmap]

theorem fmap_le_fmap_iff (S T : Subobject X) :
    S.fmap F ≤ T.fmap F ↔ S ≤ T := by
  let := h.faithful
  exact Subobject.fmap_le_fmap_iff ..

variable [Length.Complete C]

theorem closedEmbedding_fmap :
    Topology.IsClosedEmbedding (Subobject.fmap F (X := X)) :=
  h.isometry_fmap.isClosedEmbedding

variable [Length.Complete D]

theorem fmap_iSup {ι : Sort*} (S : ι → Subobject X) :
    (⨆ i, S i).fmap F = ⨆ i, (S i).fmap F := by
  classical
  have := F.additive_of_preserves_binary_products
  rw [← Equiv.plift.surjective.iSup_comp S,
    ← Equiv.plift.surjective.iSup_comp (fun i => (S i).fmap F)]
  refine tendsto_nhds_unique ?_ (tendsto_finset_sup _)
  simpa only [Function.comp_def, Subobject.fmap_finset_sup] using
    (h.isometry_fmap.continuous.tendsto _).comp (tendsto_finset_sup (S ∘ Equiv.plift))

theorem fmap_iInf {ι : Sort*} (S : ι → Subobject X) :
    (⨅ i, S i).fmap F = ⨅ i, (S i).fmap F := by
  classical
  rw [← Equiv.plift.surjective.iInf_comp S,
    ← Equiv.plift.surjective.iInf_comp (fun i => (S i).fmap F)]
  refine tendsto_nhds_unique ?_ (tendsto_finset_inf _)
  simpa only [Function.comp_def, Subobject.fmap_finset_inf] using
    (h.isometry_fmap.continuous.tendsto _).comp (tendsto_finset_inf (S ∘ Equiv.plift))

end LenPres
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor
