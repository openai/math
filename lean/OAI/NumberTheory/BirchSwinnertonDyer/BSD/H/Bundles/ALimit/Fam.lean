module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CompatTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact

/-!
# Arithmetic category limit: UI families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}


abbrev U (A : I → Arith.{v}) (u : Ultrafilter I) :=
  Ultra.std (fun i => (A i).G) u

/--
Families of bundles of bounded rank and uniformly integrable slopes.
-/
structure Fam (A : I → Arith.{v}) (u : Ultrafilter I) where
  rep : ∀ i, (A i).C
  bundle : ∀ i, Bundle (rep i)
  bound : ∃ M, ∀ᶠ i in u, mass (rep i) ≤ M
  h0 : Tail u (fun i => H0 (rep i))
  h1 : Tail u (fun i => H1 (rep i))

namespace Fam

attribute [instance] bundle

/-- Generic image in rank ultralimit. -/
@[instance_reducible] def gen (X : Fam A u) : (U A u).UL :=
  ⟨fun i => (A i).η.obj (X.rep i), Ultra.std_bounded X.bound.choose_spec⟩

lemma mass_tends (X : Fam A u) :
    Tendsto (fun i => mass (X.rep i)) u (𝓝 (len X.gen)) :=
  Ultra.std_tendsto_len X.gen

@[ext] structure Hom (X Y : Fam A u) where
  rep : ∀ i, X.rep i ⟶ Y.rep i


instance : SmallCategory (Fam A u) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _⟩
  comp f g := ⟨fun i => f.rep i ≫ g.rep i⟩
  id_comp _ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => Category.assoc ..)

variable {X Y Z : Fam A u}

@[ext] lemma hom_ext {f g : X ⟶ Y} (h : ∀ i, f.rep i = g.rep i) : f = g :=
  Hom.ext (funext h)

@[simp] lemma id_rep (X : Fam A u) (i) : Hom.rep (𝟙 X) i = 𝟙 _ := rfl

@[simp] lemma comp_rep (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).rep i = f.rep i ≫ g.rep i := rfl

def homEquiv : (X ⟶ Y) ≃ ∀ i, X.rep i ⟶ Y.rep i where
  toFun := Hom.rep
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (Fam A u) where
  homGroup _ _ := homEquiv.addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => Preadditive.comp_add ..

@[simp] lemma zero_rep (X Y : Fam A u) (i) : (0 : X ⟶ Y).rep i = 0 := rfl
@[simp] lemma add_rep (f g : X ⟶ Y) (i) : (f + g).rep i = f.rep i + g.rep i := rfl
@[simp] lemma neg_rep (f : X ⟶ Y) (i) : (-f).rep i = -f.rep i := rfl

/-- Evaluation at an index. -/
@[instance_reducible] def ev (A : I → Arith.{v}) (u : Ultrafilter I) (i : I) :
    Fam A u ⥤ (A i).C where
  obj X := X.rep i
  map f := f.rep i

instance ev_additive (i) : (ev A u i).Additive where
  map_add := by intros; rfl

def iso (X Y : Fam A u) (e : ∀ i, X.rep i ≅ Y.rep i) : X ≅ Y where
  hom := ⟨fun i => (e i).hom⟩
  inv := ⟨fun i => (e i).inv⟩
  hom_inv_id := hom_ext fun _ => Iso.hom_inv_id _
  inv_hom_id := hom_ext fun _ => Iso.inv_hom_id _

@[simp] lemma iso_hom_rep (e : ∀ i, X.rep i ≅ Y.rep i) (i) :
    (iso X Y e).hom.rep i = (e i).hom := rfl

@[simp] lemma iso_inv_rep (e : ∀ i, X.rep i ≅ Y.rep i) (i) :
    (iso X Y e).inv.rep i = (e i).inv := rfl

/-- Bounded family of neutral bundles. -/
@[instance_reducible] def ofNeutral (x : ∀ i, (A i).C) [∀ i, Neutral (x i)]
    (h : ∃ M, ∀ᶠ i in u, mass (x i) ≤ M) : Fam A u where
  rep := x
  bundle _ := by infer_instance
  bound := h
  h0 := .of_zero 0 (by simp [H0_neutral])
  h1 := .of_zero 0 (by simp [H1_neutral _ le_rfl])

/-- Constant bundle family. -/
@[instance_reducible] def fixed (u : Ultrafilter I) {B : Arith.{v}} (x : B.C) [Bundle x] :
    Fam (fun _ => B) u where
  rep _ := x
  bundle _ := inferInstance
  bound := ⟨mass x, .of_forall fun _ => le_rfl⟩
  h0 := by
    intro ε hε
    obtain ⟨a, ha⟩ := ((lim_H0 x).eventually (gt_mem_nhds hε)).exists
    exact ⟨a, .of_forall fun _ => ha⟩
  h1 := by
    intro ε hε
    obtain ⟨a, ha⟩ := ((lim_H1 x).eventually (gt_mem_nhds hε)).exists
    exact ⟨a, .of_forall fun _ => ha⟩

/-- Pointwise biproduct. -/
@[instance_reducible] def sum (X Y : Fam A u) : Fam A u where
  rep i := X.rep i ⊞ Y.rep i
  bundle _ := by infer_instance
  bound := by
    obtain ⟨m,h⟩ := X.bound
    obtain ⟨n,k⟩ := Y.bound
    refine ⟨m+n, ?_⟩
    filter_upwards [h,k] with i hi ki
    rw [mass_biprod]
    exact add_le_add hi ki
  h0 := X.h0.add Y.h0 (fun a b => ⟨min a b, .of_forall fun i => by
    rw [H0_biprod]
    exact add_le_add (monotone_H0 _ (min_le_left ..)) (monotone_H0 _ (min_le_right ..))⟩)
  h1 := X.h1.add Y.h1 (fun a b => ⟨max a b, .of_forall fun i => by
    rw [H1_biprod]
    exact add_le_add (antitone_H1 _ (le_max_left ..)) (antitone_H1 _ (le_max_right ..))⟩)

def sumBicone (X Y : Fam A u) : BinaryBicone X Y where
  pt := X.sum Y
  fst := ⟨fun _ => biprod.fst⟩
  snd := ⟨fun _ => biprod.snd⟩
  inl := ⟨fun _ => biprod.inl⟩
  inr := ⟨fun _ => biprod.inr⟩
  inl_fst := hom_ext fun _ => biprod.inl_fst
  inl_snd := hom_ext fun _ => biprod.inl_snd
  inr_fst := hom_ext fun _ => biprod.inr_fst
  inr_snd := hom_ext fun _ => biprod.inr_snd

lemma sum_total (X Y : Fam A u) :
    (X.sumBicone Y).fst ≫ (X.sumBicone Y).inl +
      (X.sumBicone Y).snd ≫ (X.sumBicone Y).inr = 𝟙 _ :=
  hom_ext fun _ => biprod.total

instance : HasBinaryBiproducts (Fam A u) :=
  ⟨fun X Y => hasBinaryBiproduct_of_total _ (sum_total X Y)⟩

variable [∀ i, FrameCompat (A i)]

abbrev product (X Y : Fam A u) : Fam A u where
  rep i := X.rep i ⊗ Y.rep i
  bundle _ := by infer_instance
  bound := by
    obtain ⟨m,h⟩ := X.bound
    obtain ⟨n,k⟩ := Y.bound
    refine ⟨m*n, ?_⟩
    filter_upwards [h,k] with i hi ki
    rw [mass_tensor]
    exact mul_le_mul hi ki (mass_nonneg _) ((mass_nonneg _).trans hi)
  h0 := by
    have : ∀ i, TensorSlope (A i) := fun _ => FrameCompat.tensorSlope _
    refine (X.h0.mul (fun _ => mass_nonneg _) Y.bound).add
      (Y.h0.mul (fun _ => mass_nonneg _) X.bound) (fun a b => ⟨a+b, .of_forall fun i => ?_⟩)
    rw [mul_comm (H0 (Y.rep i) _)]
    exact H0_tensor_le ..
  h1 := by
    have : ∀ i, TensorSlope (A i) := fun _ => FrameCompat.tensorSlope _
    refine (X.h1.mul (fun _ => mass_nonneg _) Y.bound).add
      (Y.h1.mul (fun _ => mass_nonneg _) X.bound) (fun a b => ⟨a+b, .of_forall fun i => ?_⟩)
    rw [mul_comm (H1 (Y.rep i) _)]
    exact H1_tensor_le ..

instance : MonoidalCategoryStruct (Fam A u) where
  tensorObj := product
  whiskerLeft X _ _ f := ⟨fun _ => X.rep _ ◁ f.rep _⟩
  whiskerRight f X := ⟨fun _ => f.rep _ ▷ X.rep _⟩
  tensorHom f g := ⟨fun _ => f.rep _ ⊗ₘ g.rep _⟩
  tensorUnit := ofNeutral (fun i => 𝟙_ (A i).C) ⟨1, by simp⟩
  associator _ _ _ := iso _ _ (fun _ => α_ _ _ _)
  leftUnitor _ := iso _ _ (fun _ => λ_ _)
  rightUnitor _ := iso _ _ (fun _ => ρ_ _)

instance : MonoidalCategory (Fam A u) where
  tensorHom_def _ _ := hom_ext fun _ => tensorHom_def ..
  id_tensorHom_id _ _ := hom_ext fun _ => id_tensorHom_id ..
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ => tensorHom_comp_tensorHom ..
  whiskerLeft_id _ _ := hom_ext fun _ => whiskerLeft_id ..
  id_whiskerRight _ _ := hom_ext fun _ => id_whiskerRight ..
  associator_naturality _ _ _ := hom_ext fun _ => associator_naturality ..
  leftUnitor_naturality _ := hom_ext fun _ => leftUnitor_naturality ..
  rightUnitor_naturality _ := hom_ext fun _ => rightUnitor_naturality ..
  pentagon _ _ _ _ := hom_ext fun _ => pentagon ..
  triangle _ _ := hom_ext fun _ => triangle ..

open BraidedCategory in
instance : BraidedCategory (Fam A u) where
  braiding _ _ := iso _ _ (fun _ => β_ _ _)
  braiding_naturality_right _ _ _ _ := hom_ext fun _ => braiding_naturality_right ..
  braiding_naturality_left _ _ := hom_ext fun _ => braiding_naturality_left ..
  hexagon_forward _ _ _ := hom_ext fun _ => hexagon_forward ..
  hexagon_reverse _ _ _ := hom_ext fun _ => hexagon_reverse ..

open SymmetricCategory in
instance : SymmetricCategory (Fam A u) where
  symmetry _ _ := hom_ext fun _ => symmetry ..

open MonoidalPreadditive in
instance : MonoidalPreadditive (Fam A u) where
  whiskerLeft_zero := hom_ext fun _ => whiskerLeft_zero
  zero_whiskerRight := hom_ext fun _ => zero_whiskerRight
  whiskerLeft_add _ _ := hom_ext fun _ => whiskerLeft_add ..
  add_whiskerRight _ _ := hom_ext fun _ => add_whiskerRight ..

@[simp] lemma unit_rep (i) : (𝟙_ (Fam A u)).rep i = 𝟙_ _ := rfl
@[simp] lemma tensor_rep (X Y : Fam A u) (i) :
    (X ⊗ Y).rep i = X.rep i ⊗ Y.rep i := rfl

instance (i) : (ev A u i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left := by intros; simp; rfl
      μIso_hom_natural_right := by intros; simp; rfl
      associativity := by intros; simp; rfl
      left_unitality := by intros; simp; rfl
      right_unitality := by intros; simp; rfl }

open Functor.LaxMonoidal

lemma ev_ε (i) : ε (ev A u i) = 𝟙 _ := rfl
lemma ev_μ (i) (X Y : Fam A u) : μ (ev A u i) X Y = 𝟙 _ := rfl

instance (i) : (ev A u i).Braided where
  braided := by intros; simp only [ev_μ, Category.id_comp, Category.comp_id]; rfl

@[simp] lemma whiskerLeft_rep (X : Fam A u) (g : Y ⟶ Z) (i) :
    (X ◁ g).rep i = X.rep i ◁ g.rep i := rfl

@[simp] lemma whiskerRight_rep (f : X ⟶ Y) (Z : Fam A u) (i) :
    (f ▷ Z).rep i = f.rep i ▷ Z.rep i := rfl

@[simp] lemma tensorHom_rep {T : Fam A u} (f : X ⟶ Y) (g : Z ⟶ T) (i) :
    (f ⊗ₘ g).rep i = f.rep i ⊗ₘ g.rep i := rfl

@[simp] lemma associator_hom_rep (X Y Z : Fam A u) (i) :
    (α_ X Y Z).hom.rep i = (α_ (X.rep i) (Y.rep i) (Z.rep i)).hom := rfl

@[simp] lemma associator_inv_rep (X Y Z : Fam A u) (i) :
    (α_ X Y Z).inv.rep i = (α_ (X.rep i) (Y.rep i) (Z.rep i)).inv := rfl

@[simp] lemma braiding_hom_rep (X Y : Fam A u) (i) :
    (β_ X Y).hom.rep i = (β_ (X.rep i) (Y.rep i)).hom := rfl

@[simp] lemma braiding_inv_rep (X Y : Fam A u) (i) :
    (β_ X Y).inv.rep i = (β_ (X.rep i) (Y.rep i)).inv := rfl

@[simp] lemma leftUnitor_hom_rep (X : Fam A u) (i) :
    (λ_ X).hom.rep i = (λ_ (X.rep i)).hom := rfl

@[simp] lemma leftUnitor_inv_rep (X : Fam A u) (i) :
    (λ_ X).inv.rep i = (λ_ (X.rep i)).inv := rfl

@[simp] lemma rightUnitor_hom_rep (X : Fam A u) (i) :
    (ρ_ X).hom.rep i = (ρ_ (X.rep i)).hom := rfl

@[simp] lemma rightUnitor_inv_rep (X : Fam A u) (i) :
    (ρ_ X).inv.rep i = (ρ_ (X.rep i)).inv := rfl

end Fam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
