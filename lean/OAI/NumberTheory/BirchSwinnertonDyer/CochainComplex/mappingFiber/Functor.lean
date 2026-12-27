module
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import Mathlib.Algebra.Homology.Additive

/-!
# Applying additive functors to fibers

`comm F φ` is an isomorphism from F of the fiber to the fiber of F
of the morphism. `mapOver` also applies `map` afterwards.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
-- Ease rewrites across the definitional equations for the prolonged functor.
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
  (F : C ⥤ D) [F.Additive] {X Y : CochainComplex C ℤ}
  (φ : X ⟶ Y)

/-- Canonical isomorphism (as a forward map) between F of a fiber
and the fiber formed after applying F. -/
def comm :
    (F.mapHomologicalComplex _).obj (mappingFiber φ) ⟶
      mappingFiber ((F.mapHomologicalComplex _).map φ) :=
  lift _ ((F.mapHomologicalComplex _).map (π φ))
    (fun i j h => F.map (snd φ i j h)) <| by
      intro i k j hik hji
      simp only [Functor.mapHomologicalComplex_map_f,
        Functor.mapHomologicalComplex_obj_d, π_f]
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_add,
        d_snd φ i k j hik hji, sub_add_cancel]

@[reassoc (attr := simp)]
lemma comm_f_fst (i : ℤ) :
    (comm F φ).f i ≫ fst _ i = F.map (fst φ i) := by simp [comm]

@[reassoc (attr := simp)]
lemma comm_f_snd (i j : ℤ) (h : j + 1 = i) :
    (comm F φ).f i ≫ snd _ i j h = F.map (snd φ i j h) := by simp [comm]

@[reassoc (attr := simp)]
lemma comm_π :
    comm F φ ≫ π _ = (F.mapHomologicalComplex _).map (π φ) := lift_π ..

@[reassoc]
lemma inl_comm_f (i : ℤ) :
    F.map (inl φ i) ≫ (comm F φ).f i = inl ((F.mapHomologicalComplex _).map φ) i := by
  apply hom_ext _ (i-1) (by omega) <;> simp [← F.map_comp]

@[reassoc]
lemma inr_comm_f (i j : ℤ) (h : j + 1 = i) :
    F.map (inr φ i j h) ≫ (comm F φ).f i = inr ((F.mapHomologicalComplex _).map φ) i j h := by
  apply hom_ext _ j h <;> simp [← F.map_comp]

instance : IsIso (comm F φ) := by
  have : ∀ i, IsIso ((comm F φ).f i) := by
    intro i
    let j := i-1
    have h : j+1=i := by dsimp [j]; omega
    refine ⟨descX _ i j h (F.map (inl φ i)) (F.map (inr φ i j h)), ?_, ?_⟩
    · rw [descX, Preadditive.comp_add, comm_f_fst_assoc, comm_f_snd_assoc,
        ← F.map_comp, ← F.map_comp, ← F.map_add, total, F.map_id]
      rfl
    · rw [descX, Preadditive.add_comp, Category.assoc, inl_comm_f,
        Category.assoc, inr_comm_f, total]
  exact Hom.isIso_of_components _

@[reassoc]
lemma comm_natural {X' Y' : CochainComplex C ℤ} (ψ : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b) :
    (F.mapHomologicalComplex _).map (map φ ψ a b h) ≫ comm F ψ =
      comm F φ ≫ map _ _ ((F.mapHomologicalComplex _).map a)
        ((F.mapHomologicalComplex _).map b)
        (by rw [← Functor.map_comp, h, Functor.map_comp]) := by
  ext i
  apply hom_ext _ (i-1) (by omega) <;>
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      map_f_fst, map_f_snd, comm_f_fst, comm_f_snd, comm_f_fst_assoc,
      comm_f_snd_assoc, ← F.map_comp]

@[reassoc]
lemma comm_natural_nat (G : C ⥤ D) [G.Additive] (α : F ⟶ G) :
    (NatTrans.mapHomologicalComplex α _).app (mappingFiber φ) ≫ comm G φ =
      comm F φ ≫ map _ _ _ _
        ((NatTrans.mapHomologicalComplex α _).naturality φ).symm := by
  ext i
  apply hom_ext _ (i-1) (by omega) <;> simp

section
variable {X' Y' : CochainComplex D ℤ}
  (ψ : X' ⟶ Y')
  (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ X')
  (b : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y ⟶ Y')
  (h : a ≫ ψ = (F.mapHomologicalComplex _).map φ ≫ b)

/-- Map between fibers over an additive functor. -/
def mapOver :
    (F.mapHomologicalComplex _).obj (mappingFiber φ) ⟶ mappingFiber ψ :=
  comm F φ ≫ map _ _ a b h

@[reassoc (attr := simp)]
lemma mapOver_f_fst (i : ℤ) :
    (mapOver F φ ψ a b h).f i ≫ fst ψ i = F.map (fst φ i) ≫ a.f i := by
  simp [mapOver]

@[reassoc (attr := simp)]
lemma mapOver_f_snd (i j : ℤ) (hj : j + 1 = i) :
    (mapOver F φ ψ a b h).f i ≫ snd ψ i j hj =
      F.map (snd φ i j hj) ≫ b.f j := by simp [mapOver]

@[reassoc (attr := simp)]
lemma mapOver_π :
    mapOver F φ ψ a b h ≫ π ψ =
      (F.mapHomologicalComplex _).map (π φ) ≫ a := by simp [mapOver]

instance [IsIso a] [IsIso b] : IsIso (mapOver F φ ψ a b h) := by
  unfold mapOver
  infer_instance

@[reassoc]
lemma mapOver_map {U V : CochainComplex D ℤ} (θ : U ⟶ V)
    (u : X' ⟶ U) (v : Y' ⟶ V) (w : u ≫ θ = ψ ≫ v) :
    mapOver F φ ψ a b h ≫ map ψ θ u v w =
      mapOver F φ θ (a ≫ u) (b ≫ v) (by rw [Category.assoc, w, ← Category.assoc, h, Category.assoc]) := by
  simp only [mapOver, Category.assoc, ← map_comp]

@[reassoc]
lemma map_mapOver {U V : CochainComplex C ℤ} (θ : U ⟶ V)
    (u : U ⟶ X) (v : V ⟶ Y) (w : u ≫ φ = θ ≫ v) :
    (F.mapHomologicalComplex _).map (map θ φ u v w) ≫ mapOver F φ ψ a b h =
      mapOver F θ ψ ((F.mapHomologicalComplex _).map u ≫ a)
        ((F.mapHomologicalComplex _).map v ≫ b)
        (by rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp,
          w, Functor.map_comp, Category.assoc]) := by
  simp only [mapOver, comm_natural_assoc, ← map_comp]

@[reassoc]
lemma nat_mapOver (G : C ⥤ D) [G.Additive] (α : G ⟶ F) :
    (NatTrans.mapHomologicalComplex α _).app (mappingFiber φ) ≫
      mapOver F φ ψ a b h =
      mapOver G φ ψ ((NatTrans.mapHomologicalComplex α _).app _ ≫ a)
        ((NatTrans.mapHomologicalComplex α _).app _ ≫ b)
        (by rw [Category.assoc, h, NatTrans.naturality_assoc]) := by
  simp only [mapOver, comm_natural_nat_assoc, ← map_comp]

@[reassoc]
lemma mapOver_natural
    (G : C ⥤ D) [G.Additive] (α : F ⟶ G)
    {U V : CochainComplex C ℤ} {U' V' : CochainComplex D ℤ}
    (φ' : U ⟶ V) (ψ' : U' ⟶ V')
    (c : (G.mapHomologicalComplex _).obj U ⟶ U')
    (d : (G.mapHomologicalComplex _).obj V ⟶ V')
    (h' : c ≫ ψ' = (G.mapHomologicalComplex _).map φ' ≫ d)
    (u : X ⟶ U) (v : Y ⟶ V) (w : u ≫ φ' = φ ≫ v)
    (u' : X' ⟶ U') (v' : Y' ⟶ V') (w' : u' ≫ ψ' = ψ ≫ v')
    (ha : (F.mapHomologicalComplex _).map u ≫
      (NatTrans.mapHomologicalComplex α _).app U ≫ c = a ≫ u')
    (hb : (F.mapHomologicalComplex _).map v ≫
      (NatTrans.mapHomologicalComplex α _).app V ≫ d = b ≫ v') :
    (F.mapHomologicalComplex _).map (map φ φ' u v w) ≫
      (NatTrans.mapHomologicalComplex α _).app (mappingFiber φ') ≫
        mapOver G φ' ψ' c d h' =
      mapOver F φ ψ a b h ≫ map ψ ψ' u' v' w' := by
  simp only [nat_mapOver, map_mapOver, mapOver_map, ha, hb]

lemma mapOver_comp {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (G : D ⥤ E) [G.Additive]
    {X'' Y'' : CochainComplex E ℤ} (θ : X'' ⟶ Y'')
    (u : (G.mapHomologicalComplex _).obj X' ⟶ X'')
    (v : (G.mapHomologicalComplex _).obj Y' ⟶ Y'')
    (w : u ≫ θ = (G.mapHomologicalComplex _).map ψ ≫ v) :
    (G.mapHomologicalComplex _).map (mapOver F φ ψ a b h) ≫
      mapOver G ψ θ u v w =
      mapOver (F ⋙ G) φ θ ((G.mapHomologicalComplex _).map a ≫ u)
        ((G.mapHomologicalComplex _).map b ≫ v) (by
          change _ = (G.mapHomologicalComplex _).map ((F.mapHomologicalComplex _).map φ) ≫ _
          rw [Category.assoc, w, ← Category.assoc, ← Functor.map_comp,
            h, Functor.map_comp, Category.assoc]) := by
  ext i
  apply hom_ext _ (i-1) (by omega)
  · simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      mapOver_f_fst, Functor.comp_map]
    rw [← Category.assoc, ← G.map_comp, mapOver_f_fst, G.map_comp, Category.assoc]
  · simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      mapOver_f_snd, Functor.comp_map]
    rw [← Category.assoc, ← G.map_comp, mapOver_f_snd, G.map_comp, Category.assoc]

end

lemma mapOver_id :
    mapOver F φ _ (𝟙 _) (𝟙 _) (by simp) = comm F φ := by simp [mapOver]

lemma mapOver_identity {X' Y' : CochainComplex C ℤ} (ψ : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b) :
    mapOver (𝟭 C) φ ψ a b h = map φ ψ a b h := by
  ext i
  apply hom_ext _ (i-1) (by omega) <;> simp

lemma comm_identity : comm (𝟭 C) φ = 𝟙 _ := by
  ext i
  apply hom_ext _ (i-1) (by omega) <;> simp <;> rfl

lemma comm_comp {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E]
    (G : D ⥤ E) [G.Additive] :
    (G.mapHomologicalComplex _).map (comm F φ) ≫
      comm G ((F.mapHomologicalComplex _).map φ) =
      comm (F ⋙ G) φ := by
  ext i
  apply hom_ext _ (i-1) (by omega) <;>
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
      comm_f_fst, comm_f_snd, ← G.map_comp]
  · exact (comm_f_fst (F ⋙ G) φ i).symm
  · exact (comm_f_snd (F ⋙ G) φ i (i-1) (by omega)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
