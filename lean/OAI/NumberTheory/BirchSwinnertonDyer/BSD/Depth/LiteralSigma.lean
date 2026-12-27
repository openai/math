module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Restrict

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
    {I : Type} [Finite I] {X Y Z : I → DSeq C} {W V : DSeq C}



namespace Mat

def desc (f : ∀ i, Mat (X i) W) : Mat (DSeq.sigma X) W :=
  of fun y x => f x.1 y x.2

def lift (f : ∀ i, Mat W (X i)) : Mat W (DSeq.sigma X) :=
  of fun y x => f y.1 y.2 x

omit [Preadditive C] in
@[simp] theorem desc_apply [Preadditive C] {I : Type} [Finite I]
    {X : I → DSeq C} {W : DSeq C} (f : ∀ i, Mat (X i) W) (y x) :
    desc f y x = f x.1 y x.2 := rfl

omit [Preadditive C] in
@[simp] theorem lift_apply [Preadditive C] {I : Type} [Finite I]
    {X : I → DSeq C} {W : DSeq C} (f : ∀ i, Mat W (X i)) (y x) :
    lift f y x = f y.1 y.2 x := rfl

namespace Literal

private theorem combine {A B : I → DSeq C} {f : ∀ i, Mat (A i) (B i)} {F : Mat W V}
    (h : ∀ i, (f i).Literal)
    (r : ∀ k l, (∀ i, (f i).Allows k l) → F.Allows k l) : F.Literal where
  fwd k := by
    choose l hl using fun i => (h i).fwd k
    obtain ⟨_,a⟩ := (Set.finite_range l).bddBelow
    exact ⟨_, r _ _ fun i => (hl i).mono le_rfl (a ⟨_,rfl⟩)⟩
  bwd l := by
    choose k hk using fun i => (h i).bwd l
    obtain ⟨_,a⟩ := (Set.finite_range k).bddAbove
    exact ⟨_, r _ _ fun i => (hk i).mono (a ⟨_,rfl⟩) le_rfl⟩

theorem desc {f : ∀ i, Mat (X i) W} (h : ∀ i, (f i).Literal) : (desc f).Literal :=
  combine h (fun _ _ g _ x e => g x.1 (x := x.2) e)

theorem lift {f : ∀ i, Mat W (X i)} (h : ∀ i, (f i).Literal) : (lift f).Literal :=
  combine h (fun _ _ g y _ e => g y.1 (y := y.2) e)

end Literal

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

def blocks (f : ∀ i, Mat (X i) (Y i)) : Mat (DSeq.sigma X) (DSeq.sigma Y) :=
  desc (fun i => (f i).comp (inj Y i))

@[simp] theorem blocks_self (f : ∀ i, Mat (X i) (Y i)) (i y x) :
    blocks f ⟨i,y⟩ ⟨i,x⟩ = f i y x := comp_inj_apply ..

theorem blocks_ne (f : ∀ i, Mat (X i) (Y i)) {y x} (h : y.1 ≠ x.1) :
    blocks f y x = 0 := comp_inj_apply_ne _ _ _ _ h

end Mat

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

namespace DSeq

variable (X)

def σι (i) : X i ⟶ sigma X :=
  ⟨_, (Mat.levelId_inj X i).literal⟩

def σπ (i) : sigma X ⟶ X i :=
  ⟨_, (Mat.levelId_proj X i).literal⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem σι_level [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (i) : (σι X i).LevelId := Mat.levelId_inj X i

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem σπ_level [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (i) : (σπ X i).LevelId := Mat.levelId_proj X i

theorem σι_drop (i) : (σι X i).Drop 0 := (σι_level X i).drop

theorem σπ_drop (i) : (σπ X i).Drop 0 := (σπ_level X i).drop

@[reassoc (attr := simp)] theorem σι_σπ (i) : σι X i ≫ σπ X i = 𝟙 _ :=
  hom_ext (Mat.inj_proj_self ..)

@[reassoc (attr := simp)] theorem σι_σπ_ne {i j} (h : i ≠ j) : σι X i ≫ σπ X j = 0 :=
  hom_ext (Mat.inj_proj_ne _ h)

theorem sigma_total [Fintype I] : ∑ i, σπ X i ≫ σι X i = 𝟙 _ := by
  apply hom_ext; rw [mat_sum]
  exact Mat.proj_inj_sum X

instance : Limits.HasFiniteBiproducts (DSeq C) where
  out _ := ⟨fun X => Limits.hasBiproduct_of_total
    { pt := sigma X, π := σπ X, ι := σι X
      ι_π := by
        intro i j
        split
        · subst j; simp
        · exact σι_σπ_ne _ (by assumption) }
    (sigma_total X)⟩

@[simp] theorem σι_comp_apply (i) (f : sigma X ⟶ W) (y x) :
    (σι X i ≫ f) y x = f y ⟨i,x⟩ :=
  Mat.inj_comp_apply ..

@[simp] theorem comp_σπ_apply (f : W ⟶ sigma X) (i y x) :
    (f ≫ σπ X i) y x = f ⟨i,y⟩ x :=
  Mat.comp_proj_apply ..

@[reassoc (attr := simp)] theorem ιCore_σι (i x) :
    (X i).ιCore x ≫ σι X i = (sigma X).ιCore ⟨i,x⟩ :=
  col_ext fun _ => (ιCore_comp_apply ..)

@[reassoc (attr := simp)] theorem σπ_πCore (i y) :
    σπ X i ≫ (X i).πCore y = (sigma X).πCore ⟨i,y⟩ :=
  row_ext fun _ => (comp_πCore_apply ..)

variable {X}

theorem σι_ext {f g : sigma X ⟶ W} (h : ∀ i, σι X i ≫ f = σι X i ≫ g) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h x.1) y x.2

theorem σπ_ext {f g : W ⟶ sigma X} (h : ∀ i, f ≫ σπ X i = g ≫ σπ X i) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h y.1) y.2 x

def σdesc (f : ∀ i, X i ⟶ W) : sigma X ⟶ W :=
  ⟨_, .desc (fun i => (f i).literal)⟩

def σlift (f : ∀ i, W ⟶ X i) : W ⟶ sigma X :=
  ⟨_, .lift (fun i => (f i).literal)⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem σdesc_apply [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : ∀ i, X i ⟶ W) (y x) :
    σdesc f y x = f x.1 y x.2 := rfl

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[simp] theorem σlift_apply [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (f : ∀ i, W ⟶ X i) (y x) :
    σlift f y x = f y.1 y.2 x := rfl

@[reassoc (attr := simp)] theorem σι_desc (f : ∀ i, X i ⟶ W) (i) :
    σι X i ≫ σdesc f = f i := hom_ext' (by simp)

@[reassoc (attr := simp)] theorem lift_σπ (f : ∀ i, W ⟶ X i) (i) :
    σlift f ≫ σπ X i = f i := hom_ext' (by simp)

theorem lift_desc [Fintype I] (f : ∀ i, W ⟶ X i) (g : ∀ i, X i ⟶ V) :
    σlift f ≫ σdesc g = ∑ i, f i ≫ g i := by
  rw [← Category.comp_id (σlift f), ← sigma_total, Preadditive.comp_sum, Preadditive.sum_comp]
  simp

def sigmaMap (f : ∀ i, X i ⟶ Y i) : sigma X ⟶ sigma Y :=
  σdesc (fun i => f i ≫ σι Y i)

theorem sigmaMap_mat (f : ∀ i, X i ⟶ Y i) :
    (sigmaMap f).mat = Mat.blocks (fun i => (f i).mat) := rfl

@[simp] theorem sigmaMap_self (f : ∀ i, X i ⟶ Y i) (i y x) :
    sigmaMap f ⟨i,y⟩ ⟨i,x⟩ = f i y x := by simp [sigmaMap_mat]

theorem sigmaMap_ne (f : ∀ i, X i ⟶ Y i) {y x} (h : y.1 ≠ x.1) :
    sigmaMap f y x = 0 := by rw [sigmaMap_mat, Mat.blocks_ne _ h]

@[reassoc (attr := simp)] theorem σι_map (f : ∀ i, X i ⟶ Y i) (i) :
    σι X i ≫ sigmaMap f = f i ≫ σι Y i := σι_desc _ i

@[reassoc (attr := simp)] theorem map_σπ (f : ∀ i, X i ⟶ Y i) (i) :
    sigmaMap f ≫ σπ Y i = σπ X i ≫ f i :=
  σι_ext fun j => by
    by_cases e : j = i
    · subst j; simp
    · simp [e]

@[simp] theorem sigmaMap_id : sigmaMap (fun i => 𝟙 (X i)) = 𝟙 _ :=
  σι_ext (by simp)

@[reassoc] theorem sigmaMap_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    sigmaMap f ≫ sigmaMap g = sigmaMap (fun i => f i ≫ g i) :=
  σι_ext (by simp)

@[simp] theorem sigmaMap_zero : sigmaMap (fun i => (0 : X i ⟶ Y i)) = 0 :=
  σι_ext (by simp)

theorem sigmaMap_add (f g : ∀ i, X i ⟶ Y i) :
    sigmaMap (fun i => f i + g i) = sigmaMap f + sigmaMap g :=
  σι_ext (by simp [Preadditive.add_comp, Preadditive.comp_add])

theorem sigmaMap_neg (f : ∀ i, X i ⟶ Y i) :
    sigmaMap (fun i => -f i) = -sigmaMap f :=
  σι_ext (by simp)

variable {d : ℝ} {k l : ℤ}

namespace Hom.Allows

theorem of_σι {f : sigma X ⟶ W} (h : ∀ i, (σι X i ≫ f).Allows k l) :
    f.Allows k l :=
  fun y x g => h x.1 (y := y) (x := x.2) (by simpa using g)

theorem of_σπ {f : W ⟶ sigma X} (h : ∀ i, (f ≫ σπ X i).Allows k l) :
    f.Allows k l :=
  fun y x g => h y.1 (y := y.2) (x := x) (by simpa using g)

theorem σdesc {f : ∀ i, X i ⟶ W} (h : ∀ i, (f i).Allows k l) :
    (σdesc f).Allows k l := of_σι (by simpa)

theorem σlift {f : ∀ i, W ⟶ X i} (h : ∀ i, (f i).Allows k l) :
    (σlift f).Allows k l := of_σπ (by simpa)

theorem sigmaMap {f : ∀ i, X i ⟶ Y i} (h : ∀ i, (f i).Allows k l) :
    (sigmaMap f).Allows k l := by
  apply of_σι
  intro i
  rw [σι_map]
  exact (h i).comp ((σι_drop Y i).allows (by simp))

end Hom.Allows

namespace Hom.Drop

theorem of_σι {f : sigma X ⟶ W} (h : ∀ i, (σι X i ≫ f).Drop d) :
    f.Drop d :=
  fun y x g => h x.1 (y := y) (x := x.2) (by simpa using g)

theorem of_σπ {f : W ⟶ sigma X} (h : ∀ i, (f ≫ σπ X i).Drop d) :
    f.Drop d :=
  fun y x g => h y.1 (y := y.2) (x := x) (by simpa using g)

theorem σdesc {f : ∀ i, X i ⟶ W} (h : ∀ i, (f i).Drop d) :
    (σdesc f).Drop d := of_σι (by simpa)

theorem σlift {f : ∀ i, W ⟶ X i} (h : ∀ i, (f i).Drop d) :
    (σlift f).Drop d := of_σπ (by simpa)

theorem sigmaMap {f : ∀ i, X i ⟶ Y i} (h : ∀ i, (f i).Drop d) :
    (sigmaMap f).Drop d := by
  apply of_σι
  intro i
  rw [σι_map]
  simpa using (h i).comp (σι_drop Y i)

end Hom.Drop

end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
