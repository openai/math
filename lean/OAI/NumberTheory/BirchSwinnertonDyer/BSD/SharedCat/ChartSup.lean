module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Chart
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Chart union and sections

The limit of a chart diagram (compatible sections). When the diagram is invariant
under adjoining a fixed chart c, it is equivalent to sections at c.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

variable {I : Type*}

instance : SemilatticeSup (Chart I) where
  sup x y := ⟨fun i => ⟨(x i).1 ∪ (y i).1, (x i).2.mono Set.subset_union_left⟩⟩
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h k i := Set.union_subset (h i) (k i)

@[simp] theorem Chart.coe_sup (x y : Chart I) (i : I) :
    ((x ⊔ y) i).val = (x i).val ∪ (y i).val := rfl


instance [Finite I] : FinCategory (Chart I) where
  fintypeObj := Fintype.ofFinite _
  fintypeHom _ _ := Fintype.ofFinite _

namespace Chart

variable {C : Type*} [Category* C]
variable (c : Chart I) (F : Chart I ⥤ C)

/-- Adjoining any of c's displayed places acts invertibly. -/
def Inverts : Prop :=
  ∀ ⦃x y : Chart I⦄ (f : x ⟶ y), y ≤ x ⊔ c → IsIso (F.map f)


variable {c F}

set_option backward.isDefEq.respectTransparency false in
lemma Inverts.isIso (h : c.Inverts F) {s : Cone F} (hs : IsLimit s) :
    IsIso (s.π.app c) := by
  let a (x : Chart I) : x ⟶ x ⊔ c := homOfLE le_sup_left
  let b (x : Chart I) : c ⟶ x ⊔ c := homOfLE le_sup_right
  have iso (x) : IsIso (F.map (a x)) := h _ le_rfl
  let t := Cone.mk (F := F) (F.obj c)
    { app := fun x => F.map (b x) ≫ inv (F.map (a x))
      naturality := by
        intro x y f
        let g : x ⊔ c ⟶ y ⊔ c := homOfLE (sup_le_sup_right f.le c)
        have h₁ : F.map f ≫ F.map (a y) = F.map (a x) ≫ F.map g := by
          rw [← F.map_comp, ← F.map_comp]; congr 1
        change 𝟙 _ ≫ F.map (b y) ≫ inv (F.map (a y)) = (F.map (b x) ≫ inv (F.map (a x))) ≫ F.map f
        rw [Category.id_comp, ← cancel_mono (F.map (a y))]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, h₁,
          IsIso.inv_hom_id_assoc]
        rw [← F.map_comp]; congr 1 }
  refine ⟨hs.lift t, ?_, ?_⟩
  · apply hs.hom_ext
    intro x
    rw [Category.assoc, hs.fac, Category.id_comp]
    change s.π.app c ≫ F.map (b x) ≫ inv _ = s.π.app x
    rw [← cancel_mono (F.map (a x))]
    simp
  · rw [hs.fac]
    change F.map (b c) ≫ inv (F.map (a c)) = _
    rw [show b c = a c from by subsingleton, IsIso.hom_inv_id]

lemma Inverts.limit [HasLimit F] (h : c.Inverts F) : IsIso (limit.π F c) :=
  h.isIso (limit.isLimit _)


end Chart

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
