module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndExact

/-!
# All colimits from finite and filtered
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace CategoryTheory.Limits

open CoproductsFromFiniteFiltered

universe w
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)


set_option backward.isDefEq.respectTransparency false in
lemma preservesCoproducts_of_finite_and_filtered
    [HasFiniteCoproducts C] [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFiniteCoproducts F] [PreservesFilteredColimitsOfSize.{w, w} F]
    (α : Type w) : PreservesColimitsOfShape (Discrete α) F where
  preservesColimit {K} := by
    classical
    let G := liftToFinsetObj K
    let d := liftToFinsetColimitCocone K
    let I := Finset (Discrete α)
    let V (s : I) (j : s) := K.obj j.val
    let ι (s : I) (j : s) : K.obj j.val ⟶ G.obj s := Sigma.ι (V s) j
    have compat {s t : I} (f : s ⟶ t) (j : s) :
        ι s j ≫ G.map f = ι t ⟨j.val, leOfHom f j.property⟩ := by
      exact _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
    have leg (s : I) (j : s) : ι s j ≫ colimit.ι G s = d.cocone.ι.app j.val := by
      let j' : ({j.val} : I) := ⟨j.val, Finset.mem_singleton_self _⟩
      let f : ({j.val} : I) ⟶ s := homOfLE (Finset.singleton_subset_iff.mpr j.property)
      change _ = ι _ j' ≫ colimit.ι G {j.val}
      rw [← colimit.w G f, ← Category.assoc, compat]
    let hs := isColimitOfPreserves F (colimit.isColimit G)
    let ht (s : I) := isColimitOfPreserves F (coproductIsCoproduct (V s))
    apply preservesColimit_of_preserves_colimit_cocone d.isColimit
    let y (c : Cocone (K ⋙ F)) (s : I) : F.obj (G.obj s) ⟶ c.pt :=
      (ht s).desc { pt := c.pt, ι := Discrete.natTrans fun j ↦ c.ι.app j.as.val }
    have hy (c) (s : I) (j : s) : F.map (ι s j) ≫ y c s = c.ι.app j.val :=
      (ht s).fac _ (.mk j)
    let z (c : Cocone (K ⋙ F)) : Cocone (G ⋙ F) :=
      { pt := c.pt
        ι :=
        { app := y c
          naturality := by
            intro s t f
            erw [Functor.const_obj_map, Category.comp_id]
            apply (ht s).hom_ext
            rintro ⟨j⟩
            change F.map (ι s j) ≫ F.map (G.map f) ≫ y c t = F.map (ι s j) ≫ y c s
            rw [← F.map_comp_assoc, compat, hy, hy] }}
    refine .mk (fun c ↦ hs.desc (z c)) ?_ ?_
    · intro c j
      let j' : ({j} : I) := ⟨j, Finset.mem_singleton_self _⟩
      have w : F.map (colimit.ι G {j}) ≫ hs.desc (z c) = y c {j} := hs.fac (z c) _
      change F.map (ι _ j' ≫ colimit.ι G {j}) ≫ _ = _
      rw [F.map_comp_assoc, w, hy]
    · intro c m hm
      refine hs.uniq (z c) m ?_
      intro s
      apply (ht s).hom_ext
      rintro ⟨j⟩
      change F.map (ι s j) ≫ F.map (colimit.ι G s) ≫ _ = F.map (ι s j) ≫ y c s
      rw [← F.map_comp_assoc, leg, hy]
      exact hm _

lemma preservesColimits_of_finite_and_filtered
    [HasFiniteColimits C] [HasFilteredColimitsOfSize.{w, w} C]
    [PreservesFiniteColimits F] [PreservesFilteredColimitsOfSize.{w, w} F] :
    PreservesColimitsOfSize.{w, w} F :=
  have := preservesCoproducts_of_finite_and_filtered.{w} F
  have : HasCoproducts.{w} C := hasCoproducts_of_finite_and_filtered
  preservesColimits_of_preservesCoequalizers_and_coproducts F

lemma preservesLimits_of_finite_and_cofiltered
    [HasFiniteLimits C] [HasCofilteredLimitsOfSize.{w, w} C]
    [PreservesFiniteLimits F] [PreservesCofilteredLimitsOfSize.{w, w} F] :
    PreservesLimitsOfSize.{w, w} F :=
  have := preservesFiniteColimits_op F
  have : PreservesFilteredColimitsOfSize.{w, w} F.op := ⟨fun J _ _ ↦ preservesColimitsOfShape_op J F⟩
  have := preservesColimits_of_finite_and_filtered.{w} F.op
  preservesLimitsOfSize_of_op F

end CategoryTheory.Limits

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)

instance [HasFiniteColimits C] [HasFiniteColimits D] [PreservesFiniteColimits F] :
    PreservesColimits (Ind.map F) :=
  CategoryTheory.Limits.preservesColimits_of_finite_and_filtered _

open BSD.SharedCat

instance [HasFiniteLimits C] [HasFiniteLimits D] [PreservesFiniteLimits F] :
    PreservesLimits (Pro.map F) :=
  CategoryTheory.Limits.preservesLimits_of_finite_and_cofiltered _

instance (priority := 50) : PreservesLimitsOfSize.{0, 0} (Ind.yoneda (C := C)) :=
  preservesLimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) : PreservesColimitsOfSize.{0, 0} (Pro.const (C := C)) :=
  preservesColimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits F] : PreservesColimitsOfSize.{0, 0} (Ind.map F) :=
  preservesColimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits F] : PreservesLimitsOfSize.{0, 0} (Pro.map F) :=
  preservesLimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) [Abelian C] : AB5OfSize.{0, 0} (Ind C) :=
  AB5OfSize_shrink.{0, 0, v, v} _

end OAI.NumberTheory.BirchSwinnertonDyer
