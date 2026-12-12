import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
A tensor product preserving sifted colimits in each variable preserves them jointly.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

variable {D : Type*} [Category* D]

theorem preserves_fst : PreservesColimitsOfShape J (CategoryTheory.Prod.fst C D) where
  preservesColimit {X} := by
    constructor
    intro s h
    let F := CategoryTheory.Prod.fst C D
    let G := CategoryTheory.Prod.snd C D
    let t₂ := G.mapCocone s
    let p (t : Cocone (X ⋙ F)) : Cocone X :=
      ⟨(t.pt, t₂.pt), {
        app j := Prod.mkHom (t.ι.app j) (t₂.ι.app j)
        naturality _ _ f := Prod.hom_ext (t.ι.naturality f) (t₂.ι.naturality f)
        }⟩
    exact ⟨{
      desc t := (h.desc (p t)).1
      fac t j := congrArg (fun f => f.1) (h.fac (p t) j)
      uniq t m hm := congrArg (fun f => f.1) (h.uniq (p t) (Prod.mkHom m (𝟙 _))
        (fun j => Prod.hom_ext (hm j) (comp_id _)))
      }⟩

theorem preserves_snd : PreservesColimitsOfShape J (CategoryTheory.Prod.snd C D) := by
  change PreservesColimitsOfShape J
    ((Prod.braiding C D).functor ⋙ CategoryTheory.Prod.fst D C)
  have := preserves_fst (J := J) (C := D) (D := C)
  infer_instance

attribute [local instance] preserves_fst preserves_snd

open MonoidalCategory

theorem sifted_tensor [IsSifted J] [MonoidalCategory C] [BraidedCategory C]
    [∀ x : C, PreservesColimitsOfShape J (tensorLeft x)] :
    PreservesColimitsOfShape J (tensor C) where
  preservesColimit {X} := by
    constructor
    intro c h
    let A := CategoryTheory.Prod.fst C C
    let B := CategoryTheory.Prod.snd C C
    have : PreservesColimit₂ (X ⋙ A) (X ⋙ B) (curriedTensor C) := by
      refine @PreservesColimit₂.of_preservesColimits_in_each_variable
        _ _ _ _ _ _ _ _ _ _ _ _ _ (fun x => ?_) (fun x => ?_)
      · change PreservesColimit _ (tensorRight x)
        exact preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight x)
      · change PreservesColimit _ (tensorLeft x)
        infer_instance
    exact ⟨(isColimitOfPreserves A h).tensor (isColimitOfPreserves B h)⟩

end

end OAI.CategoryTheory.DG
