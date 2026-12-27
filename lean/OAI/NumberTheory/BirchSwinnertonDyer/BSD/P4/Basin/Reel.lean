module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBigCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# Restricting to the sequence of axes and taking cube cochains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
variable (X : Finset ℝ ⥤ C)

@[instance_reducible] def axial : ℕ ↪o ℝ where
  toEmbedding := B.axis
  map_rel_iff' := B.mono.le_iff_le

@[instance_reducible] def along : Finset ℕ ⥤ Finset ℝ where
  obj s := s.map B.axis
  __ := FaceBig.rename B.axial

@[instance_reducible] def reel : (Finset ℝ ⥤ C) ⥤ CochainComplex C ℤ where
  obj X := (cube ℕ).cochain (B.along ⋙ X)
  map f := (cube ℕ).cochainMap (Functor.whiskerLeft B.along f)
  __ := (Functor.whiskeringLeft ..).obj B.along ⋙ (cube ℕ).cochainFunctor

instance : PreservesFiniteLimits (B.reel (C := C)) := by
  exact ⟨fun K => inferInstanceAs (PreservesLimitsOfShape K
    ((Functor.whiskeringLeft _ _ C).obj B.along ⋙ (cube ℕ).cochainFunctor))⟩

instance [AB4StarOfSize.{0} C] : PreservesFiniteColimits (B.reel (C := C)) := by
  have := (cube ℕ).cochain_preserves_finite_colimits (C := C)
  exact ⟨fun K => inferInstanceAs (PreservesColimitsOfShape K
    ((Functor.whiskeringLeft _ _ C).obj B.along ⋙ (cube ℕ).cochainFunctor))⟩

def ray (n : ℕ) : (B.reel.obj X).X 1 ⟶ X.obj {B.axis n} :=
  (cube ℕ).π (B.along ⋙ X) 1 {n}

lemma ray_ext {A : C} {f g : A ⟶ (B.reel.obj X).X 1}
    (h : ∀ n, f ≫ B.ray X n = g ≫ B.ray X n) : f = g :=
  FaceBig.vertices_ext (B.along ⋙ X) h

def reelOne {A : C} (g : ∀ n, A ⟶ X.obj {B.axis n}) :
    A ⟶ (B.reel.obj X).X 1 := FaceBig.vertices (B.along ⋙ X) g

@[reassoc] lemma reelOne_ray {A : C} (g : ∀ n, A ⟶ X.obj {B.axis n}) (n) :
    B.reelOne X g ≫ B.ray X n = g n :=
  FaceBig.vertices_π (B.along ⋙ X) g n

lemma reelOne_cycle {A : C} (g : ∀ n, A ⟶ X.obj {B.axis n})
    (h : ∀ n m s (i : ({B.axis n} : Finset ℝ) ⟶ s) (j : ({B.axis m} : Finset ℝ) ⟶ s),
      g n ≫ X.map i = g m ≫ X.map j) :
    B.reelOne X g ≫ (B.reel.obj X).d 1 2 = 0 :=
  FaceBig.vertices_cycle (B.along ⋙ X) g
    (fun n m _ => h n m _ (B.along.map FaceBig.fst) (B.along.map FaceBig.snd))


/-- Compare with (punctured) FaceBig on the range. -/
def surject : FaceBig.co (Set.range B.axis) X ⟶ B.reel.obj X :=
  FaceBig.reindex B.axial X ≫ FaceBig.toCube (B.along ⋙ X)

lemma surject_isIso (h : IsZero (X.obj ∅)) : IsIso (B.surject X) := by
  have := FaceBig.toCube_isIso (FaceBig.rename B.axial ⋙ X) h
  change IsIso (FaceBig.reindex B.axial X ≫ FaceBig.toCube (FaceBig.rename B.axial ⋙ X))
  infer_instance

@[reassoc] lemma surject_ray (n) :
    (B.surject X).f 1 ≫ B.ray X n =
      FaceBig.ν _ X (B.axis n) (Set.mem_range_self _) := by
  unfold surject ray
  erw [HomologicalComplex.comp_f, assoc, FaceBig.toCube_ν, FaceBig.reindex_ν]
  erw [show FaceBig.renameVert B.axial n = 𝟙 _ from Subsingleton.elim .., X.map_id, comp_id]
  rfl

variable {X} {Y : Finset ℝ ⥤ C}

@[reassoc] lemma map_ray (f : X ⟶ Y) (n : ℕ) :
    (B.reel.map f).f 1 ≫ B.ray Y n = B.ray X n ≫ f.app {B.axis n} :=
  (cube ℕ).cochainMap_π (Functor.whiskerLeft B.along f) 1 {n}

@[reassoc] lemma surject_nat (f : X ⟶ Y) :
    (FaceBig.functor (Set.range B.axis)).map f ≫ B.surject Y =
      B.surject X ≫ B.reel.map f := by
  refine (FaceBig.reindex_naturality_assoc B.axial f
      (FaceBig.toCube (FaceBig.rename B.axial ⋙ Y))).trans ?_
  refine (congrArg (FaceBig.reindex B.axial X ≫ ·)
    (FaceBig.toCube_naturality (Functor.whiskerLeft (FaceBig.rename B.axial) f))).trans ?_
  exact (assoc ..).symm

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
