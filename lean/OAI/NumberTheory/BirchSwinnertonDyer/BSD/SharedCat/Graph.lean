module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
# Graph subobjects

Shared algebra for rank-metric completeness (P3 proof via graphs).
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C}

/-- Inclusion of the graph. -/
def graphIncl (f : X ⟶ Y) : X ⟶ X ⊞ Y := biprod.lift (𝟙 X) f

/-- Quotient by the graph. -/
def graphProj (f : X ⟶ Y) : X ⊞ Y ⟶ Y := biprod.snd - biprod.fst ≫ f

@[reassoc (attr := simp)] theorem graphIncl_fst (f : X ⟶ Y) :
    graphIncl f ≫ biprod.fst = 𝟙 X := biprod.lift_fst ..

@[reassoc (attr := simp)] theorem graphIncl_snd (f : X ⟶ Y) :
    graphIncl f ≫ biprod.snd = f := biprod.lift_snd ..

instance (f : X ⟶ Y) : Mono (graphIncl f) := mono_of_mono_fac (graphIncl_fst f)

/-- Graph as subobject of the biproduct. -/
def graphSub (f : X ⟶ Y) : Subobject (X ⊞ Y) := Subobject.mk (graphIncl f)

theorem graphIncl_graphProj (f g : X ⟶ Y) :
    graphIncl f ≫ graphProj g = f - g := by simp [graphProj, Preadditive.comp_sub]

theorem graphSub_eq_image (f : X ⟶ Y) : graphSub f = imageSubobject (graphIncl f) :=
  (imageSubobject_mono _).symm

theorem graphSub_eq_kernel (f : X ⟶ Y) : graphSub f = kernelSubobject (graphProj f) := by
  apply le_antisymm
  · rw [graphSub_eq_image, Subobject.image_le_kernel_iff, graphIncl_graphProj, sub_self]
  · apply Subobject.mk_le_mk_of_comm (kernel.ι (graphProj f) ≫ biprod.fst)
    have h : kernel.ι (graphProj f) ≫ (biprod.snd - biprod.fst ≫ f) = 0 :=
      kernel.condition (graphProj f)
    rw [Preadditive.comp_sub, sub_eq_zero] at h
    apply biprod.hom_ext
    · simp
    · simpa using h.symm

instance (f : X ⟶ Y) : IsIso ((graphSub f).arrow ≫ biprod.fst) := by
  rw [graphSub, ← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, graphIncl_fst]
  infer_instance

theorem mem_range_graphSub (S : Subobject (X ⊞ Y)) :
    S ∈ Set.range graphSub ↔ IsIso (S.arrow ≫ biprod.fst) := by
  constructor
  · rintro ⟨f, rfl⟩
    infer_instance
  intro h
  let i := asIso (S.arrow ≫ biprod.fst)
  refine ⟨i.inv ≫ S.arrow ≫ biprod.snd, Eq.symm ?_⟩
  refine Subobject.eq_mk_of_comm _ i ?_
  apply biprod.hom_ext
  · rw [Category.assoc, graphIncl_fst, Category.comp_id]
    rfl
  · rw [Category.assoc, graphIncl_snd, i.hom_inv_id_assoc]

theorem mono_arrow_comp_iff (S : Subobject X) (f : X ⟶ Y) :
    Mono (S.arrow ≫ f) ↔ S ⊓ kernelSubobject f = ⊥ := by
  rw [← Subobject.kernel_eq_bot_iff, ← (Subobject.push_injective S.arrow).eq_iff,
    Subobject.push_bot, Subobject.kernel_comp, Subobject.push_pull,
    ← Subobject.push_top, Subobject.push_arrow_top]

theorem epi_arrow_comp_iff (S : Subobject X) (f : X ⟶ Y) :
    Epi (S.arrow ≫ f) ↔ S.push f = ⊤ :=
  Subobject.image_eq_top_iff.symm

theorem isIso_arrow_comp_iff (S : Subobject X) (f : X ⟶ Y) :
    IsIso (S.arrow ≫ f) ↔ S ⊓ kernelSubobject f = ⊥ ∧ S.push f = ⊤ := by
  rw [← mono_arrow_comp_iff, ← epi_arrow_comp_iff]
  exact ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ => isIso_of_mono_of_epi _⟩

theorem range_graphSub :
    Set.range graphSub = {S : Subobject (X ⊞ Y) |
      S ⊓ kernelSubobject biprod.fst = ⊥ ∧ S.push biprod.fst = ⊤} := by
  ext S
  rw [mem_range_graphSub, isIso_arrow_comp_iff, _root_.Set.mem_ofPred_eq]

namespace Len

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable (L : Len C M)

theorem size_graphSub (f : X ⟶ Y) : L.size (graphSub f) = L X :=
  L.size_mk (graphIncl f)

theorem defect_graphSub (f g : X ⟶ Y) :
    L.defect (graphSub f) (graphSub g) = L.rk (f - g) := by
  rw [graphSub_eq_image f, graphSub_eq_kernel g, ← L.rk_comp_eq_defect, graphIncl_graphProj]

end Len

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
