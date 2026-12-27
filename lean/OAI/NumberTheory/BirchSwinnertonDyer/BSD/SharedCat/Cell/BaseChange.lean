module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Change of coefficient category

Comparison maps are isomorphisms for additive functors preserving
the relevant products (always if the shapes are finite).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

set_option backward.isDefEq.respectTransparency false

namespace Cell

open HomologicalComplex

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type*} [Category* C] [Preadditive C]
  {D : Type*} [Category* D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {A : C}

lemma map_edge (X : I ⥤ C) (i j) :
    F.map (c.edge X i j) = c.edge (X ⋙ F) i j := by
  unfold edge
  split <;> simp

lemma map_δ (X : I ⥤ C) (g : ∀ i, A ⟶ X.obj i) (j) :
    F.map (c.δ X g j) = c.δ (X ⋙ F) (fun i => F.map (g i)) j := by
  simp [δ, Functor.map_sum, map_edge]

lemma map_Δ (X : ChDiagram I C) (g : ∀ q i, A ⟶ (X.obj i).X q) (q j) :
    F.map (c.Δ X g q j) =
      c.Δ (X ⋙ F.mapHomologicalComplex _) (fun p i => F.map (g p i)) q j := by
  simp only [Δ, δRow, F.map_add, F.map_zsmul, F.map_comp, map_δ]
  rfl


section

variable [c.HasCochain C] [c.HasCochain D] (X : I ⥤ C)

def cochainComparisonX (n : ℤ) :
    F.obj ((c.cochain X).X n) ⟶ (c.cochain (X ⋙ F)).X n :=
  piComparison F (fun i : {i // c.deg i = n} => X.obj i)


lemma cochainComparisonX_π (n i) :
    c.cochainComparisonX F X n ≫ c.π _ n i = F.map (c.π X n i) := by
  by_cases h : c.deg i = n
  · unfold π proj
    simp only [_root_.dite_eq_left h]
    exact piComparison_comp_π ..
  rw [π_zero _ _ h, π_zero _ _ h, comp_zero, F.map_zero]

/-- Coefficient comparison. -/
def cochainComparison :
    (F.mapHomologicalComplex _).obj (c.cochain X) ⟶ c.cochain (X ⋙ F) where
  f := c.cochainComparisonX F X
  comm' := by
    rintro n _ rfl
    change _ = F.map ((c.cochain X).d n (n+1)) ≫ _
    apply π_ext
    intro i hi
    rw [Category.assoc, d_π, comp_δ, Category.assoc, cochainComparisonX_π,
      ← F.map_comp, d_π, map_δ]
    simp only [cochainComparisonX_π]

@[reassoc]
lemma cochainComparison_π (n i) :
    (c.cochainComparison F X).f n ≫ c.π _ n i = F.map (c.π X n i) :=
  c.cochainComparisonX_π F X n i


@[reassoc]
lemma map_ι_cochainComparison (n i) :
    F.map (c.ι X n i) ≫ (c.cochainComparison F X).f n = c.ι (X ⋙ F) n i := by
  apply π_ext
  intro j hj
  rw [Category.assoc, cochainComparison_π, ← F.map_comp]
  by_cases h : i = j
  · subst i
    rw [ι_π _ _ hj, ι_π _ _ hj, F.map_id]
    rfl
  rw [ι_π_ne _ _ _ h, ι_π_ne _ _ _ h, F.map_zero]

@[reassoc]
lemma cochainComparison_naturality {X Y : I ⥤ C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (c.cochainMap f) ≫ c.cochainComparison F Y =
      c.cochainComparison F X ≫ c.cochainMap (Functor.whiskerRight f _) := by
  ext n
  apply π_ext
  intro i hi
  simp only [comp_f, Category.assoc, cochainComparison_π, cochainMap_π,
    cochainComparison_π_assoc]
  change F.map ((c.cochainMap f).f n) ≫ _ =
    F.map (c.π X n i) ≫ F.map (f.app i)
  rw [← F.map_comp, ← F.map_comp, cochainMap_π]


@[reassoc]
lemma cochainComparison_natTrans {G : C ⥤ D} [G.Additive] (τ : F ⟶ G) :
    (τ.mapHomologicalComplex _).app (c.cochain X) ≫ c.cochainComparison G X =
      c.cochainComparison F X ≫
        c.cochainMap (Functor.whiskerLeft X τ) := by
  ext n
  apply π_ext
  intro i hi
  simp only [comp_f, Category.assoc, cochainComparison_π, cochainMap_π,
    cochainComparison_π_assoc]
  exact (τ.naturality _).symm

variable [∀ n, PreservesLimitsOfShape (Discrete {i // c.deg i = n}) F]

instance : IsIso (c.cochainComparison F X) := by
  have : ∀ n, IsIso ((c.cochainComparison F X).f n) := fun n => by
    change IsIso (piComparison F (fun i : {i // c.deg i = n} => X.obj i))
    infer_instance
  exact Hom.isIso_of_components _

/-- Coefficient comparison isomorphism. -/
def cochainIso :
    (F.mapHomologicalComplex _).obj (c.cochain X) ≅ c.cochain (X ⋙ F) :=
  asIso (c.cochainComparison F X)

lemma cochainIso_hom : (c.cochainIso F X).hom = c.cochainComparison F X := rfl


@[reassoc]
lemma cochainIso_hom_π (n i) :
    (c.cochainIso F X).hom.f n ≫ c.π _ n i = F.map (c.π X n i) :=
  c.cochainComparison_π F X n i

@[reassoc]
lemma cochainIso_inv_π (n i) :
    (c.cochainIso F X).inv.f n ≫ F.map (c.π X n i) = c.π _ n i := by
  rw [← cochainIso_hom_π, ← Category.assoc, ← comp_f, Iso.inv_hom_id, id_f, Category.id_comp]

/-- Coefficient comparison, natural. -/
def cochainNatIso :
    c.cochainFunctor ⋙ F.mapHomologicalComplex _ ≅
      (Functor.whiskeringRight _ _ _).obj F ⋙ c.cochainFunctor :=
  NatIso.ofComponents (fun X => c.cochainIso F X) (c.cochainComparison_naturality F)


lemma map_π_ext {B : D} {n} {f g : B ⟶ F.obj ((c.cochain X).X n)}
    (h : ∀ i, c.deg i = n →
      f ≫ F.map (c.π X n i) = g ≫ F.map (c.π X n i)) :
    f = g := by
  rw [← cancel_mono ((c.cochainIso F X).hom.f n)]
  refine c.π_ext _ fun i hi => ?_
  rw [Category.assoc, Category.assoc, cochainIso_hom_π, h i hi]


end

section

variable {E : Type*} [Category* E] [Preadditive E]
  [c.HasCochain C] [c.HasCochain D] [c.HasCochain E]

lemma cochainComparison_comp (G : D ⥤ E) [G.Additive] (X : I ⥤ C) :
    c.cochainComparison (F ⋙ G) X =
      (G.mapHomologicalComplex _).map (c.cochainComparison F X) ≫
        c.cochainComparison G (X ⋙ F) := by
  ext n
  apply π_ext
  intro i hi
  rw [cochainComparison_π, comp_f, Category.assoc]
  change G.map _ = G.map ((c.cochainComparison F X).f n) ≫
    (c.cochainComparison G (X ⋙ F)).f n ≫ c.π _ n i
  rw [cochainComparison_π, ← G.map_comp, cochainComparison_π]

end


section

variable [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete I) D] (X : ChDiagram I C)

def totalComparisonX (n : ℤ) :
    F.obj ((c.total X).X n) ⟶ (c.total (X ⋙ F.mapHomologicalComplex _)).X n :=
  piComparison F (fun i => (X.obj i).X (n - c.deg i))


lemma totalComparisonX_totalπ (n q i) :
    c.totalComparisonX F X n ≫ c.totalπ _ n q i = F.map (c.totalπ X n q i) := by
  by_cases h : n - c.deg i = q
  · subst q
    unfold totalπ
    rw [totalProj_diag, totalProj_diag]
    exact piComparison_comp_π ..
  rw [totalπ_zero _ _ h, totalπ_zero _ _ h, comp_zero, F.map_zero]

/-- Coefficient comparison. -/
def totalComparison :
    (F.mapHomologicalComplex _).obj (c.total X) ⟶ c.total (X ⋙ F.mapHomologicalComplex _) where
  f := c.totalComparisonX F X
  comm' := by
    rintro n _ rfl
    change _ = F.map ((c.total X).d n (n+1)) ≫ _
    apply totalπ_ext
    intro q i hi
    rw [Category.assoc, d_totalπ, comp_Δ, Category.assoc, totalComparisonX_totalπ,
      ← F.map_comp, d_totalπ, map_Δ]
    simp only [totalComparisonX_totalπ]

@[reassoc]
lemma totalComparison_totalπ (n q i) :
    (c.totalComparison F X).f n ≫ c.totalπ _ n q i = F.map (c.totalπ X n q i) :=
  c.totalComparisonX_totalπ F X n q i


@[reassoc]
lemma map_totalι_totalComparison (n q i) :
    F.map (c.totalι X n q i) ≫ (c.totalComparison F X).f n = c.totalι (X ⋙ F.mapHomologicalComplex _) n q i := by
  apply totalπ_ext
  intro r j hj
  rw [Category.assoc, totalComparison_totalπ, ← F.map_comp]
  by_cases h : i = j ∧ q = r
  · obtain ⟨rfl,rfl⟩ := h
    rw [totalι_totalπ _ _ hj, totalι_totalπ _ _ hj, F.map_id]
    rfl
  rw [totalι_totalπ_ne' _ _ _ h, totalι_totalπ_ne' _ _ _ h, F.map_zero]

@[reassoc]
lemma totalComparison_naturality {X Y : ChDiagram I C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (c.totalMap f) ≫ c.totalComparison F Y =
      c.totalComparison F X ≫ c.totalMap (Functor.whiskerRight f _) := by
  ext n
  apply totalπ_ext
  intro q i hi
  simp only [comp_f, Category.assoc, totalComparison_totalπ, totalMap_totalπ,
    totalComparison_totalπ_assoc]
  change F.map ((c.totalMap f).f n) ≫ _ =
    F.map (c.totalπ X n q i) ≫ F.map ((f.app i).f q)
  rw [← F.map_comp, ← F.map_comp, totalMap_totalπ]


@[reassoc]
lemma totalComparison_natTrans {G : C ⥤ D} [G.Additive] (τ : F ⟶ G) :
    (τ.mapHomologicalComplex _).app (c.total X) ≫ c.totalComparison G X =
      c.totalComparison F X ≫
        c.totalMap (Functor.whiskerLeft X (τ.mapHomologicalComplex _)) := by
  ext n
  apply totalπ_ext
  intro q i hi
  simp only [comp_f, Category.assoc, totalComparison_totalπ, totalMap_totalπ,
    totalComparison_totalπ_assoc]
  exact (τ.naturality _).symm

variable [PreservesLimitsOfShape (Discrete I) F]

instance : IsIso (c.totalComparison F X) := by
  have : ∀ n, IsIso ((c.totalComparison F X).f n) := fun n => by
    change IsIso (piComparison F (fun i => (X.obj i).X (n - c.deg i)))
    infer_instance
  exact Hom.isIso_of_components _

/-- Coefficient comparison isomorphism. -/
def totalIso :
    (F.mapHomologicalComplex _).obj (c.total X) ≅ c.total (X ⋙ F.mapHomologicalComplex _) :=
  asIso (c.totalComparison F X)

lemma totalIso_hom : (c.totalIso F X).hom = c.totalComparison F X := rfl


@[reassoc]
lemma totalIso_hom_totalπ (n q i) :
    (c.totalIso F X).hom.f n ≫ c.totalπ _ n q i = F.map (c.totalπ X n q i) :=
  c.totalComparison_totalπ F X n q i

@[reassoc]
lemma totalIso_inv_totalπ (n q i) :
    (c.totalIso F X).inv.f n ≫ F.map (c.totalπ X n q i) = c.totalπ _ n q i := by
  rw [← totalIso_hom_totalπ, ← Category.assoc, ← comp_f, Iso.inv_hom_id, id_f, Category.id_comp]

/-- Coefficient comparison, natural. -/
def totalNatIso :
    c.totalFunctor ⋙ F.mapHomologicalComplex _ ≅
      (Functor.whiskeringRight _ _ _).obj (F.mapHomologicalComplex _) ⋙ c.totalFunctor :=
  NatIso.ofComponents (fun X => c.totalIso F X) (c.totalComparison_naturality F)


lemma map_totalπ_ext {B : D} {n} {f g : B ⟶ F.obj ((c.total X).X n)}
    (h : ∀ q i, n - c.deg i = q →
      f ≫ F.map (c.totalπ X n q i) = g ≫ F.map (c.totalπ X n q i)) :
    f = g := by
  rw [← cancel_mono ((c.totalIso F X).hom.f n)]
  refine c.totalπ_ext _ fun q i hi => ?_
  rw [Category.assoc, Category.assoc, totalIso_hom_totalπ, h q i hi]


end

section

variable {E : Type*} [Category* E] [Preadditive E]
  [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete I) D] [HasLimitsOfShape (Discrete I) E]

lemma totalComparison_comp (G : D ⥤ E) [G.Additive] (X : ChDiagram I C) :
    c.totalComparison (F ⋙ G) X =
      (G.mapHomologicalComplex _).map (c.totalComparison F X) ≫
        c.totalComparison G (X ⋙ F.mapHomologicalComplex _) := by
  ext n
  apply totalπ_ext
  intro q i hi
  rw [totalComparison_totalπ, comp_f, Category.assoc]
  change G.map _ = G.map ((c.totalComparison F X).f n) ≫
    (c.totalComparison G (X ⋙ F.mapHomologicalComplex _)).f n ≫ c.totalπ _ n q i
  rw [totalComparison_totalπ, ← G.map_comp, totalComparison_totalπ]

end

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
