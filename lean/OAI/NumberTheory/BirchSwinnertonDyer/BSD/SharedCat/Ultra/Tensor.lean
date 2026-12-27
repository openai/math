module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.Tensor
public import Mathlib.CategoryTheory.Pi.Monoidal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Rank ultralimits: strict monoidal structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

variable [∀ i, MonoidalCategory (C i)]

open Category MonoidalCategory Functor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

/-! ### Product categories -/

instance [∀ i, TensorRightExact (C i)] : TensorRightExact (∀ i, C i) where
  leftColim X := inferInstanceAs (PreservesFiniteColimits (Functor.pi fun i => tensorLeft (X i)))
  rightColim X := inferInstanceAs (PreservesFiniteColimits (Functor.pi fun i => tensorRight (X i)))

instance [∀ i, TensorExact (C i)] : TensorExact (∀ i, C i) where
  flat X := {
    leftLim := inferInstanceAs (PreservesFiniteLimits (Functor.pi fun i => tensorLeft (X i)))
    rightLim := inferInstanceAs (PreservesFiniteLimits (Functor.pi fun i => tensorRight (X i))) }

omit [∀ i, Abelian (C i)] in
instance {J : Type*} (r : J → I) : (Pi.comap C r).Monoidal :=
  (inferInstance : (Functor.pi' fun j => Pi.eval C (r j)).Monoidal)

instance [∀ i, BraidedCategory (C i)] {J : Type*} (r : J → I) : (Pi.comap C r).Braided :=
  (inferInstance : (Functor.pi' fun j => Pi.eval C (r j)).Braided)

/-! ### Multiplicative limiting length -/

/-- Multiplicativity on bounded families. -/
class Multiplicative : Prop where
  unit : U.piLen (𝟙_ _) = 1
  tensor : ∀ {X Y : ∀ i, C i}, U.Bounded X → U.Bounded Y →
    U.piLen (X ⊗ Y) = U.piLen X * U.piLen Y

lemma multiplicative_of_eventually
    (hu : ∀ᶠ i in U.u, U.L i (𝟙_ _) = 1)
    (ht : ∀ᶠ i in U.u, ∀ X Y, U.L i (X ⊗ Y) = U.L i X * U.L i Y) : U.Multiplicative where
  unit := tendsto_nhds_unique (U.tendsto_piLen _) (tendsto_const_nhds.congr' (hu.mono fun _ h => h.symm))
  tensor {X Y} hX hY := tendsto_nhds_unique (U.tendsto_piLen _)
    ((ENNReal.Tendsto.mul (U.tendsto_piLen X) (.inr ((U.bounded_iff _).mp hY))
      (U.tendsto_piLen Y) (.inr ((U.bounded_iff _).mp hX))).congr'
      (ht.mono fun _ h => (h ..).symm))

instance [∀ i, Length (C i)] [∀ i, Length.Multiplicative (C i)] (u : Ultrafilter I) :
    (std C u).Multiplicative :=
  multiplicative_of_eventually _
    (.of_forall fun i => by rw [std_L, len_unit, ENNReal.ofReal_one])
    (.of_forall fun i X Y => by rw [std_L, std_L, std_L, len_tensor, ENNReal.ofReal_mul (len_nonneg _)])

variable [U.Multiplicative]

lemma bounded_unit : U.Bounded (𝟙_ _) :=
  (U.bounded_iff _).mpr (by rw [Multiplicative.unit]; exact ENNReal.one_ne_top)

lemma Bounded.tensor {U : Ultra C} [U.Multiplicative] {X Y} (hX : U.Bounded X) (hY : U.Bounded Y) :
    U.Bounded (X ⊗ Y) := (U.bounded_iff _).mpr (by
  rw [Multiplicative.tensor hX hY]
  exact ENNReal.mul_ne_top ((U.bounded_iff _).mp hX) ((U.bounded_iff _).mp hY))

instance : U.Bounded.IsMonoidal where
  prop_unit := U.bounded_unit
  prop_tensor _ _ := Bounded.tensor

lemma bddLen_unit : U.bddLen (𝟙_ _) = 1 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (U.bddLen.len_nonneg _) zero_le_one).mp
  rw [U.ofReal_bddLen, ENNReal.ofReal_one]
  exact Multiplicative.unit

lemma bddLen_tensor (X Y : U.Bdd) :
    U.bddLen (X ⊗ Y) = U.bddLen X * U.bddLen Y := by
  apply (ENNReal.ofReal_eq_ofReal_iff (U.bddLen.len_nonneg _)
    (mul_nonneg (U.bddLen.len_nonneg _) (U.bddLen.len_nonneg _))).mp
  simp only [ENNReal.ofReal_mul (U.bddLen.len_nonneg _), U.ofReal_bddLen]
  exact Multiplicative.tensor X.property Y.property

instance : U.bddLen.null.TensorIdeal where
  left X Y h := by
    change U.bddLen Y = 0 at h
    change U.bddLen (X ⊗ Y) = 0
    rw [U.bddLen_tensor, h, mul_zero]
  right X Y h := by
    change U.bddLen X = 0 at h
    change U.bddLen (X ⊗ Y) = 0
    rw [U.bddLen_tensor, h, zero_mul]

/-! ### Tensor on the rank ultralimit -/

/-- Object tensor is pointwise on representatives. -/
@[instance_reducible]
def strictTensor : Localization.StrictTensor U.Q where
  bij := U.Q_obj_bijective
  tensor X Y := ⟨X.rep ⊗ Y.rep, X.bounded.tensor Y.bounded⟩
  eqn _ _ := rfl

variable [∀ i, TensorExact (C i)]

instance : MonoidalCategory U.UL :=
  U.strictTensor.monoidalCategory U.bddLen.null.isoModSerre

instance : U.Q.Monoidal := U.strictTensor.monoidal U.bddLen.null.isoModSerre

instance [∀ i, BraidedCategory (C i)] : BraidedCategory U.UL :=
  U.strictTensor.braidedCategory U.bddLen.null.isoModSerre

instance [∀ i, BraidedCategory (C i)] : U.Q.Braided :=
  U.strictTensor.braided U.bddLen.null.isoModSerre

instance [∀ i, SymmetricCategory (C i)] : SymmetricCategory U.UL :=
  U.strictTensor.symmetricCategory U.bddLen.null.isoModSerre

instance : TensorExact U.UL := TensorExact.descend U.bddLen.null U.Q

instance : Length.Multiplicative U.UL where
  len_unit := (U.len_Q (𝟙_ _)).trans U.bddLen_unit
  len_tensor X Y := by
    change len (U.Q.obj (X.family ⊗ Y.family)) =
      len (U.Q.obj X.family) * len (U.Q.obj Y.family)
    rw [U.len_Q, U.len_Q, U.len_Q, U.bddLen_tensor]

@[simp] lemma rep_unit : (𝟙_ U.UL).rep = 𝟙_ _ := rfl

@[simp] lemma rep_tensor (X Y : U.UL) : (X ⊗ Y).rep = X.rep ⊗ Y.rep := rfl

lemma Q_unit : U.Q.obj (𝟙_ _) = 𝟙_ _ := rfl

lemma Q_tensor (X Y : U.Bdd) : U.Q.obj (X ⊗ Y) = U.Q.obj X ⊗ U.Q.obj Y := rfl

lemma ε_Q : ε U.Q = 𝟙 _ := rfl
lemma η_Q : η U.Q = 𝟙 _ := rfl
lemma μ_Q (X Y) : μ U.Q X Y = 𝟙 _ := rfl
lemma δ_Q (X Y) : δ U.Q X Y = 𝟙 _ := rfl

lemma Q_map_tensor {X Y Z T : U.Bdd} (f : X ⟶ Y) (g : Z ⟶ T) :
    U.Q.map (f ⊗ₘ g) = U.Q.map f ⊗ₘ U.Q.map g := by
  rw [map_tensor, U.μ_Q, U.δ_Q]
  erw [id_comp, comp_id]

lemma Q_map_whiskerLeft (X : U.Bdd) {Y Z : U.Bdd} (f : Y ⟶ Z) :
    U.Q.map (X ◁ f) = U.Q.obj X ◁ U.Q.map f := by
  erw [map_whiskerLeft, μ_Q, δ_Q, id_comp, comp_id]

lemma Q_map_whiskerRight {X Y : U.Bdd} (f : X ⟶ Y) (Z : U.Bdd) :
    U.Q.map (f ▷ Z) = U.Q.map f ▷ U.Q.obj Z := by
  erw [map_whiskerRight, μ_Q, δ_Q, id_comp, comp_id]

lemma Q_map_leftUnitor (X : U.Bdd) :
    U.Q.map (λ_ X).hom =
      (λ_ (U.Q.obj X)).hom := by
  erw [map_leftUnitor, δ_Q, η_Q, id_whiskerRight, id_comp, id_comp]

lemma Q_mapIso_leftUnitor (X : U.Bdd) :
    U.Q.mapIso (λ_ X) = λ_ (U.Q.obj X) :=
  Iso.ext (U.Q_map_leftUnitor X)

lemma Q_map_leftUnitor_inv (X : U.Bdd) :
    U.Q.map (λ_ X).inv =
      (λ_ (U.Q.obj X)).inv :=
  congrArg Iso.inv (U.Q_mapIso_leftUnitor X)

lemma Q_map_rightUnitor (X : U.Bdd) :
    U.Q.map (ρ_ X).hom =
      (ρ_ (U.Q.obj X)).hom := by
  erw [map_rightUnitor, δ_Q, η_Q, MonoidalCategory.whiskerLeft_id, id_comp, id_comp]

lemma Q_mapIso_rightUnitor (X : U.Bdd) :
    U.Q.mapIso (ρ_ X) = ρ_ (U.Q.obj X) :=
  Iso.ext (U.Q_map_rightUnitor X)

lemma Q_map_rightUnitor_inv (X : U.Bdd) :
    U.Q.map (ρ_ X).inv =
      (ρ_ (U.Q.obj X)).inv :=
  congrArg Iso.inv (U.Q_mapIso_rightUnitor X)

lemma Q_map_associator (X Y Z : U.Bdd) :
    U.Q.map (α_ X Y Z).hom =
      (α_ (U.Q.obj X) (U.Q.obj Y) (U.Q.obj Z)).hom := by
  erw [map_associator, δ_Q, δ_Q, μ_Q, μ_Q, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    id_comp, id_comp, id_comp, comp_id]

lemma Q_mapIso_associator (X Y Z : U.Bdd) :
    U.Q.mapIso (α_ X Y Z) = α_ (U.Q.obj X) (U.Q.obj Y) (U.Q.obj Z) :=
  Iso.ext (U.Q_map_associator X Y Z)

lemma Q_map_associator_inv (X Y Z : U.Bdd) :
    U.Q.map (α_ X Y Z).inv =
      (α_ (U.Q.obj X) (U.Q.obj Y) (U.Q.obj Z)).inv :=
  congrArg Iso.inv (U.Q_mapIso_associator X Y Z)

lemma Q_map_braiding [∀ i, BraidedCategory (C i)] (X Y : U.Bdd) :
    U.Q.map (β_ X Y).hom =
      (β_ (U.Q.obj X) (U.Q.obj Y)).hom := by
  erw [map_braiding, δ_Q, μ_Q, id_comp, comp_id]

lemma Q_mapIso_braiding [∀ i, BraidedCategory (C i)] (X Y : U.Bdd) :
    U.Q.mapIso (β_ X Y) = β_ (U.Q.obj X) (U.Q.obj Y) :=
  Iso.ext (U.Q_map_braiding X Y)

lemma Q_map_braiding_inv [∀ i, BraidedCategory (C i)] (X Y : U.Bdd) :
    U.Q.map (β_ X Y).inv =
      (β_ (U.Q.obj X) (U.Q.obj Y)).inv :=
  congrArg Iso.inv (U.Q_mapIso_braiding X Y)

/-! ### Arrow formulas

As for `U.arrow_comp_arrow`, we orient toward a single `U.arrow`.
-/

lemma arrow_tensor_arrow (X Y Z T : U.UL)
    (f : ∀ i, X.rep i ⟶ Y.rep i) (g : ∀ i, Z.rep i ⟶ T.rep i) :
    U.arrow X Y f ⊗ₘ U.arrow Z T g =
      U.arrow (X ⊗ Z) (Y ⊗ T) (fun i => f i ⊗ₘ g i) :=
  (U.Q_map_tensor (show X.family ⟶ Y.family from ⟨f⟩)
    (show Z.family ⟶ T.family from ⟨g⟩)).symm

lemma whiskerLeft_arrow (X Y Z : U.UL) (f : ∀ i, Y.rep i ⟶ Z.rep i) :
    X ◁ U.arrow Y Z f =
      U.arrow (X ⊗ Y) (X ⊗ Z) (fun i => X.rep i ◁ f i) :=
  (U.Q_map_whiskerLeft X.family (show Y.family ⟶ Z.family from ⟨f⟩)).symm

lemma whiskerRight_arrow (X Y Z : U.UL) (f : ∀ i, X.rep i ⟶ Y.rep i) :
    U.arrow X Y f ▷ Z =
      U.arrow (X ⊗ Z) (Y ⊗ Z) (fun i => f i ▷ Z.rep i) :=
  (U.Q_map_whiskerRight (show X.family ⟶ Y.family from ⟨f⟩) Z.family).symm

lemma leftUnitor_hom (X : U.UL) :
    (λ_ X).hom =
      U.arrow _ _ (fun i => (λ_ (X.rep i)).hom) :=
  (U.Q_map_leftUnitor X.family).symm

lemma leftUnitor_inv (X : U.UL) :
    (λ_ X).inv =
      U.arrow _ _ (fun i => (λ_ (X.rep i)).inv) :=
  (U.Q_map_leftUnitor_inv X.family).symm

lemma leftUnitor (X : U.UL) :
    λ_ X = U.iso _ _ (fun i => λ_ (X.rep i)) :=
  Iso.ext (U.leftUnitor_hom X)

lemma rightUnitor_hom (X : U.UL) :
    (ρ_ X).hom =
      U.arrow _ _ (fun i => (ρ_ (X.rep i)).hom) :=
  (U.Q_map_rightUnitor X.family).symm

lemma rightUnitor_inv (X : U.UL) :
    (ρ_ X).inv =
      U.arrow _ _ (fun i => (ρ_ (X.rep i)).inv) :=
  (U.Q_map_rightUnitor_inv X.family).symm

lemma rightUnitor (X : U.UL) :
    ρ_ X = U.iso _ _ (fun i => ρ_ (X.rep i)) :=
  Iso.ext (U.rightUnitor_hom X)

lemma associator_hom (X Y Z : U.UL) :
    (α_ X Y Z).hom =
      U.arrow _ _ (fun i => (α_ (X.rep i) (Y.rep i) (Z.rep i)).hom) :=
  (U.Q_map_associator X.family Y.family Z.family).symm

lemma associator_inv (X Y Z : U.UL) :
    (α_ X Y Z).inv =
      U.arrow _ _ (fun i => (α_ (X.rep i) (Y.rep i) (Z.rep i)).inv) :=
  (U.Q_map_associator_inv X.family Y.family Z.family).symm

lemma associator (X Y Z : U.UL) :
    α_ X Y Z = U.iso _ _ (fun i => α_ (X.rep i) (Y.rep i) (Z.rep i)) :=
  Iso.ext (U.associator_hom X Y Z)

lemma braiding_hom [∀ i, BraidedCategory (C i)] (X Y : U.UL) :
    (β_ X Y).hom =
      U.arrow _ _ (fun i => (β_ (X.rep i) (Y.rep i)).hom) :=
  (U.Q_map_braiding X.family Y.family).symm

lemma braiding_inv [∀ i, BraidedCategory (C i)] (X Y : U.UL) :
    (β_ X Y).inv =
      U.arrow _ _ (fun i => (β_ (X.rep i) (Y.rep i)).inv) :=
  (U.Q_map_braiding_inv X.family Y.family).symm

lemma braiding [∀ i, BraidedCategory (C i)] (X Y : U.UL) :
    β_ X Y = U.iso _ _ (fun i => β_ (X.rep i) (Y.rep i)) :=
  Iso.ext (U.braiding_hom X Y)

/-! ### Monoidal descent -/

variable {D : Type*} [Category* D] [MonoidalCategory D]
  (F : U.Bdd ⥤ D) (h : U.bddLen.null.isoModSerre.IsInvertedBy F)

section

variable [F.Monoidal]

@[instance_reducible]
def descComparisons : (U.desc F h).Comparisons where
  unit := εIso F
  tensor X Y := μIso F X.family Y.family

instance : (U.desc F h).Monoidal :=
  (U.descComparisons F h).monoidal (Comparisons.lawful_of_localization _ U.Q F
    (U.descIso F h) U.bddLen.null.isoModSerre U.Q_obj_bijective.surjective
    (by erw [descIso_hom_app, U.ε_Q, (U.desc F h).map_id, comp_id, comp_id]; rfl)
    (by
      intro X Y
      erw [descIso_hom_app, descIso_hom_app, descIso_hom_app, U.μ_Q, (U.desc F h).map_id,
        comp_id, comp_id, id_tensorHom_id, id_comp]
      rfl))

lemma desc_ε : ε (U.desc F h) = ε F := rfl
lemma desc_η : η (U.desc F h) = η F := rfl
lemma desc_μ (X Y) : μ (U.desc F h) X Y = μ F X.family Y.family := rfl
lemma desc_δ (X Y) : δ (U.desc F h) X Y = δ F X.family Y.family := rfl

instance : (U.descIso F h).hom.IsMonoidal where
  unit := by erw [comp_ε, descIso_hom_app, comp_id, U.ε_Q, (U.desc F h).map_id, comp_id, desc_ε]
  tensor X Y := by
    erw [comp_μ, descIso_hom_app, descIso_hom_app, descIso_hom_app, comp_id,
      id_tensorHom_id, id_comp, U.μ_Q, (U.desc F h).map_id, comp_id, desc_μ]

end

instance [∀ i, BraidedCategory (C i)] [BraidedCategory D] [F.Braided] :
    (U.desc F h).Braided where
  braided X Y := by
    obtain ⟨X, rfl⟩ := U.Q_obj_bijective.surjective X
    obtain ⟨Y, rfl⟩ := U.Q_obj_bijective.surjective Y
    erw [← U.Q_map_braiding, U.desc_map]
    exact F.braidedLaw X Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
