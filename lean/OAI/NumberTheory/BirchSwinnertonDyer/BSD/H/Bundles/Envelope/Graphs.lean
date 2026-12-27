module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Graph
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.Limits

/-!
# Split squares and graph subobjects
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.H.Bundles

namespace Envelope

open SharedCat
open SharedCat.FM

variable {G : Type*} [Category* G] [Abelian G]
variable {X Y Z W : G}

/-- Direct sum of subobjects. -/
def pair (A : Subobject X) (B : Subobject Y) : Subobject (X ⊞ Y) :=
  A.pull biprod.fst ⊓ B.pull biprod.snd


variable (A : Subobject X) (B : Subobject Y) (S : Subobject (X ⊞ Y))

lemma pair_eq_sup :
    pair A B = A.push biprod.inl ⊔ B.push biprod.inr := by
  rw [FM.ext_iff]
  intro x
  simp only [pair, mem_inf, mem_pull, mem_sup, mem_push]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, k, rfl⟩, biPair_eta x⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, _, ⟨_, k, rfl⟩, rfl⟩
    simp [h,k]

lemma pair_bot_left :
    pair (⊥ : Subobject X) B = B.push biprod.inr := by simp [pair_eq_sup]

lemma pair_bot_right :
    pair A (⊥ : Subobject Y) = A.push biprod.inl := by simp [pair_eq_sup]

lemma pair_top_left :
    pair (⊤ : Subobject X) B = B.pull biprod.snd := by simp [pair]

lemma pair_top_right :
    pair A (⊤ : Subobject Y) = A.pull biprod.fst := by simp [pair]

lemma pair_top : pair (⊤ : Subobject X) (⊤ : Subobject Y) = ⊤ := by simp [pair]

lemma pair_bot : pair (⊥ : Subobject X) (⊥ : Subobject Y) = ⊥ := by simp [pair_eq_sup]

lemma push_pair (f : X ⟶ Z) (g : Y ⟶ W) :
    (pair A B).push (biprod.map f g) = pair (A.push f) (B.push g) := by
  simp [pair_eq_sup, Subobject.push_sup, ←Subobject.push_comp]

lemma pull_pair (f : Z ⟶ X) (g : W ⟶ Y) :
    (pair A B).pull (biprod.map f g) = pair (A.pull f) (B.pull g) := by
  simp [pair, Subobject.pull_inf, ←Subobject.pull_comp]

lemma inf_axis_left :
    pair ⊤ ⊥ ⊓ S = pair (S.pull biprod.inl) ⊥ := by
  rw [pair_bot_right, pair_bot_right, Subobject.push_pull, Subobject.push_top]

lemma sup_axis_left :
    pair ⊤ ⊥ ⊔ S = pair ⊤ (S.push biprod.snd) := by
  rw [pair_top_left, pair_top_left, Subobject.pull_push, Subobject.pull_bot]

lemma inf_axis_right :
    pair ⊥ ⊤ ⊓ S = pair ⊥ (S.pull biprod.inr) := by
  rw [pair_bot_left, pair_bot_left, Subobject.push_pull, Subobject.push_top]

lemma sup_axis_right :
    pair ⊥ ⊤ ⊔ S = pair (S.push biprod.fst) ⊤ := by
  rw [pair_top_right, pair_top_right, Subobject.pull_push, Subobject.pull_bot]

variable (f : X ⟶ Y)

lemma graph_pull_left : (graphSub f).pull biprod.inl = kernelSubobject f := by
  rw [FM.ext_iff]
  simp [graphSub_eq_kernel, graphProj]

lemma graph_pull_right : (graphSub f).pull biprod.inr = ⊥ := by
  rw [FM.ext_iff]
  simp [graphSub_eq_kernel, graphProj]

lemma graph_push_left : (graphSub f).push biprod.fst = ⊤ := by
  rw [graphSub_eq_image, ← Subobject.image_comp, graphIncl_fst]
  exact Subobject.image_eq_top_iff.mpr inferInstance

lemma graph_push_right : (graphSub f).push biprod.snd = imageSubobject f := by
  rw [graphSub_eq_image, ← Subobject.image_comp, graphIncl_snd]

lemma graph_after (g : Y ⟶ Z) :
    (graphSub f).push (biprod.map (𝟙 _) g) = graphSub (f ≫ g) := by
  rw [graphSub_eq_image, ← Subobject.image_comp, graphSub_eq_image]
  congr 1; ext <;> simp

lemma graph_before (g : Z ⟶ X) :
    (graphSub f).pull (biprod.map g (𝟙 _)) = graphSub (g ≫ f) := by
  rw [FM.ext_iff]
  simp [graphSub_eq_kernel, graphProj]

lemma graph_reverse (e : X ≅ Y) :
    (graphSub e.hom).push (biprod.braiding _ _).hom = graphSub e.inv := by
  have h : graphIncl e.hom ≫ (biprod.braiding _ _).hom = e.hom ≫ graphIncl e.inv := by
    ext <;> simp
  rw [graphSub_eq_image, ← Subobject.image_comp, h, graphSub_eq_image]
  rw [Subobject.image_comp, Subobject.image_eq_top_iff.mpr inferInstance, Subobject.push_top]

lemma graph_zero : graphSub (0 : X ⟶ Y) = pair ⊤ ⊥ := by
  rw [graphSub_eq_image, pair_bot_right, Subobject.push_top]
  congr 1; ext <;> simp

lemma shear_image :
    (pair ⊤ ⊥).push (Biprod.unipotentUpper f).hom = graphSub f := by
  rw [pair_bot_right, Subobject.push_top, ← Subobject.image_comp, graphSub_eq_image]
  congr 1; ext <;> simp

lemma shear_inv_image :
    (pair ⊤ ⊥).push (Biprod.unipotentUpper f).inv = graphSub (-f) := by
  rw [pair_bot_right, Subobject.push_top, ← Subobject.image_comp, graphSub_eq_image]
  congr 1; ext <;> simp

lemma sup_graph (g : X ⟶ Y) :
    pair A ⊤ ⊔ graphSub g = ⊤ := by
  have h : pair (⊥ : Subobject X) (⊤ : Subobject Y) ≤ pair A ⊤ := by
    rw [pair_bot_left, pair_eq_sup]
    exact le_sup_right
  refine top_le_iff.mp (le_trans ?_ (sup_le_sup_right h (graphSub g)))
  rw [sup_axis_right, graph_push_left, pair_top]

lemma inf_graph (g : X ⟶ Y) :
    pair A ⊤ ⊓ graphSub g = A.push (graphIncl g) := by
  have h : (pair A (⊤ : Subobject Y)).pull (graphIncl g) = A := by
    rw [pair_top_right, ← Subobject.pull_comp, graphIncl_fst, Subobject.pull_id]
  rw [graphSub_eq_image, inf_comm, ← Subobject.push_pull, h]

lemma joint (g : X ⊞ Y ⟶ Z) :
    (pair (graphSub f) ⊤ ⊓ graphSub g).push (biprod.associator _ _ _).hom =
    graphSub (biprod.lift f (graphIncl f ≫ g)) := by
  rw [inf_graph, ← Subobject.push_comp, graphSub_eq_image,
    ← Subobject.image_comp, graphSub_eq_image]
  congr 1; ext <;> simp

variable (k : X ⟶ Y ⊞ Z)

lemma project_push :
    ((graphSub k).push (biprod.associator _ _ _).inv).push biprod.fst =
    graphSub (k ≫ biprod.fst) := by
  rw [← Subobject.push_comp, ← graph_after]
  congr 2
  ext <;> simp

lemma project_pull :
    ((graphSub k).push (biprod.associator _ _ _).inv).pull biprod.inr = ⊥ := by
  rw [← Iso.symm_hom, Subobject.push_iso, ← Subobject.pull_comp]
  rw [FM.ext_iff]
  simp [graphSub_eq_kernel, graphProj]
  exact fun x => ⟨fun h => by simpa using congrArg (ap biprod.snd) h, by rintro rfl; simp [biPair]⟩

lemma graph_snd :
    (graphSub (biprod.snd ≫ f)).push (biprod.associator Z X Y).hom =
    pair ⊤ (graphSub f) := by
  rw [Subobject.push_iso, pair_top_left, FM.ext_iff]
  simp [graphSub_eq_kernel, graphProj]

variable {R : Type*} [Category* R] [Preadditive R] [HasBinaryBiproducts R]
  (F : R ⥤ G) [F.Additive]
  {X' Y' Z' W' : R}
  (i : X ⟶ F.obj X') (j : Y ⟶ F.obj Y')
  (r : Z ⟶ F.obj Z') (s : W ⟶ F.obj W')

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

def pack : X ⊞ Y ⟶ F.obj (X' ⊞ Y') :=
  biprod.desc (i ≫ F.map biprod.inl) (j ≫ F.map biprod.inr)

lemma pack_eq :
    pack F i j = biprod.map i j ≫ (F.mapBiprod _ _).inv := by
  rw [F.mapBiprod_inv]
  ext <;> simp [pack]

instance [Mono i] [Mono j] : Mono (pack F i j) := by
  rw [pack_eq]
  infer_instance

section
omit [F.Additive]
lemma push_pair_pack :
    (pair A B).push (pack F i j) =
      (A.push i).push (F.map biprod.inl) ⊔ (B.push j).push (F.map biprod.inr) := by
  simp [pair_eq_sup, Subobject.push_sup, ← Subobject.push_comp, pack]

lemma pack_swap :
    pack F i j ≫ F.map (biprod.braiding _ _).hom =
      (biprod.braiding _ _).hom ≫ pack F j i := by
  ext <;> simp [pack, ← Functor.map_comp] <;> congr 2 <;> ext <;> simp

lemma pack_assoc :
    pack F (pack F i j) r ≫ F.map (biprod.associator _ _ _).hom =
      (biprod.associator _ _ _).hom ≫ pack F i (pack F j r) := by
  ext <;> simp [pack, ← Functor.map_comp] <;> congr 2 <;> ext <;> simp

lemma pack_map (f : X ⟶ Z) (g : Y ⟶ W) (f' : X' ⟶ Z') (g' : Y' ⟶ W')
    (hf : i ≫ F.map f' = f ≫ r) (hg : j ≫ F.map g' = g ≫ s) :
    pack F i j ≫ F.map (biprod.map f' g') =
    biprod.map f g ≫ pack F r s := by
  ext <;> simp [pack, ← Functor.map_comp]
  · rw [F.map_comp, ← Category.assoc, hf, Category.assoc]
  · rw [F.map_comp, ← Category.assoc, hg, Category.assoc]

end
lemma pack_shear :
    pack F i i ≫ F.map (Biprod.unipotentUpper (𝟙 _)).hom =
    (Biprod.unipotentUpper (𝟙 _)).hom ≫ pack F i i := by
  ext <;> simp [pack, ← Functor.map_comp]
  all_goals
    symm; rw [← Category.assoc]; simp

end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
