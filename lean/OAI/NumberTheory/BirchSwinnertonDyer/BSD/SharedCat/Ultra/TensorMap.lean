module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Bounded

/-!
# Rank ultralimits: monoidal functoriality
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

open Category MonoidalCategory
open _root_.CategoryTheory.Functor CategoryTheory.Functor
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open _root_.CategoryTheory.Functor.Monoidal CategoryTheory.Functor.Monoidal

variable [∀ i, MonoidalCategory (C i)] [U.Multiplicative] [∀ i, TensorExact (C i)]

section Into

variable {A : Type*} [Category* A] [MonoidalCategory A]
  (F : ∀ i, A ⥤ C i) (h : U.Lands F)

instance [∀ i, (F i).Monoidal] : (U.intoBdd F h).Monoidal :=
  (inferInstance : (U.Bounded.lift (Functor.pi' F) h).Monoidal)

instance [BraidedCategory A] [∀ i, BraidedCategory (C i)] [∀ i, (F i).Braided] :
    (U.intoBdd F h).Braided :=
  (inferInstance : (U.Bounded.lift (Functor.pi' F) h).Braided)

section
variable [∀ i, (F i).Monoidal]

@[instance_reducible]
def intoComparisons : (U.into F h).Comparisons where
  unit := U.iso _ _ (fun i => εIso (F i))
  tensor X Y := U.iso _ _ (fun i => μIso (F i) X Y)

lemma intoComparisons_lawful : (U.intoComparisons F h).Lawful := by
  change Comparisons.Lawful (F := U.intoBdd F h ⋙ U.Q) _
  apply Comparisons.lawful_of_monoidal
  · erw [comp_ε, U.ε_Q, id_comp]; rfl
  · intro X Y
    erw [comp_μ, U.μ_Q, id_comp]; rfl

instance : (U.into F h).Monoidal :=
  (U.intoComparisons F h).monoidal (U.intoComparisons_lawful F h)

lemma into_ε : ε (U.into F h) = U.arrow _ _ (fun i => ε (F i)) := rfl
lemma into_η : η (U.into F h) = U.arrow _ _ (fun i => η (F i)) := rfl
lemma into_μ (X Y) :
    μ (U.into F h) X Y = U.arrow _ _ (fun i => μ (F i) X Y) := rfl
lemma into_δ (X Y) :
    δ (U.into F h) X Y = U.arrow _ _ (fun i => δ (F i) X Y) := rfl

variable {U F} {G : ∀ i, A ⥤ C i} [∀ i, (G i).Monoidal] (k : U.Lands G)

instance (f : ∀ i, F i ⟶ G i) [∀ i, (f i).IsMonoidal] :
    (U.intoTrans h k f).IsMonoidal where
  unit := by
    rw [into_ε, into_ε, intoTrans_app, arrow_comp_arrow]
    exact congrArg _ (funext fun i => NatTrans.IsMonoidal.unit (τ := f i))
  tensor X Y := by
    rw [into_μ, into_μ, intoTrans_app, intoTrans_app, intoTrans_app, arrow_tensor_arrow,
      arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun i => NatTrans.IsMonoidal.tensor (τ := f i) X Y)

instance (f : ∀ i, F i ≅ G i) [∀ i, (f i).hom.IsMonoidal] :
    (U.intoIso h k f).hom.IsMonoidal :=
  inferInstanceAs (U.intoTrans h k (fun i => (f i).hom)).IsMonoidal

end

instance [BraidedCategory A] [∀ i, BraidedCategory (C i)] [∀ i, (F i).Braided] :
    (U.into F h).Braided where
  braided X Y := by
    rw [into_μ, into_μ, into_map, braiding_hom, arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun i => (F i).braidedLaw X Y)

end Into

section Diagonal

variable {A : Type*} [Category* A] [Abelian A] [MonoidalCategory A] [TensorExact A]
  [Length A] [Length.Multiplicative A] (u : Ultrafilter I)

variable (A) in
lemma diagonal_ε : ε (diagonal A u) = 𝟙 _ :=
  (const A u).arrow_id (𝟙_ _)

variable (A) in
lemma diagonal_η : η (diagonal A u) = 𝟙 _ :=
  (const A u).arrow_id (𝟙_ _)

lemma diagonal_μ (X Y : A) : μ (diagonal A u) X Y = 𝟙 _ :=
  (const A u).arrow_id ((diagonal A u).obj (X ⊗ Y))

lemma diagonal_δ (X Y : A) : δ (diagonal A u) X Y = 𝟙 _ :=
  (const A u).arrow_id ((diagonal A u).obj (X ⊗ Y))

end Diagonal

section Map

variable {J : Type*} {D : J → Type*} [∀ j, Category* (D j)] [∀ j, Abelian (D j)]
  [∀ j, MonoidalCategory (D j)] [∀ j, TensorExact (D j)]
  (V : Ultra D) [V.Multiplicative] (r : J → I) (F : ∀ j, C (r j) ⥤ D j)
  [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]
  (h : U.Respects V r F)

section
variable [∀ j, (F j).Monoidal]

@[instance_reducible]
def mapComparisons : (U.map V r F h).Comparisons where
  unit := V.iso _ _ (fun j => εIso (F j))
  tensor X Y := V.iso _ _ (fun j => μIso (F j) (X.rep _) (Y.rep _))

lemma mapComparisons_lawful : (U.mapComparisons V r F h).Lawful := by
  change Comparisons.Lawful (F := U.desc _ (U.mapPre_inverts V r F h)) _
  apply Comparisons.lawful_of_monoidal
  · rw [desc_ε]
    unfold mapPre
    rw [into_ε]
    refine congrArg _ (funext fun j => ?_)
    erw [comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id, comp_id, comp_ε,
      show ε (Pi.eval C (r j)) = 𝟙 _ from rfl, (F j).map_id, comp_id]
    rfl
  · intro X Y
    rw [desc_μ]
    unfold mapPre
    rw [into_μ]
    refine congrArg _ (funext fun j => ?_)
    have e A B : μ (Pi.eval C (r j)) A B = 𝟙 _ := rfl
    erw [comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id, comp_id, comp_μ,
      e, (F j).map_id, comp_id]
    rfl

instance : (U.map V r F h).Monoidal :=
  (U.mapComparisons V r F h).monoidal (U.mapComparisons_lawful V r F h)

lemma map_ε : ε (U.map V r F h) = V.arrow _ _ (fun j => ε (F j)) := rfl
lemma map_η : η (U.map V r F h) = V.arrow _ _ (fun j => η (F j)) := rfl
lemma map_μ (X Y) : μ (U.map V r F h) X Y =
    V.arrow _ _ (fun j => μ (F j) (X.rep _) (Y.rep _)) := rfl
lemma map_δ (X Y) : δ (U.map V r F h) X Y =
    V.arrow _ _ (fun j => δ (F j) (X.rep _) (Y.rep _)) := rfl

variable {U V r F} {G : ∀ j, C (r j) ⥤ D j} [∀ j, (G j).Monoidal]
  [∀ j, PreservesFiniteLimits (G j)] [∀ j, PreservesFiniteColimits (G j)]
  (k : U.Respects V r G)

instance (f : ∀ j, F j ⟶ G j) [∀ j, (f j).IsMonoidal] : (mapTrans h k f).IsMonoidal where
  unit := by
    rw [map_ε, map_ε, mapTrans_app, arrow_comp_arrow]
    exact congrArg _ (funext fun j => NatTrans.IsMonoidal.unit (τ := f j))
  tensor X Y := by
    rw [map_μ, map_μ, mapTrans_app, mapTrans_app, mapTrans_app, arrow_tensor_arrow,
      arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun j => NatTrans.IsMonoidal.tensor (τ := f j) (X.rep _) (Y.rep _))

end

instance [∀ i, BraidedCategory (C i)] [∀ j, BraidedCategory (D j)] [∀ j, (F j).Braided] :
    (U.map V r F h).Braided where
  braided X Y := by
    rw [map_μ, map_μ, U.braiding_hom, V.braiding_hom, map_arrow,
      arrow_comp_arrow, arrow_comp_arrow]
    exact congrArg _ (funext fun j => (F j).braidedLaw (X.rep _) (Y.rep _))

end Map

section Uniform

omit [U.Multiplicative] [∀ i, TensorExact (C i)] in
lemma uniformIsMonoidal
    (hu : ∀ i, U.L i (𝟙_ _) = 1)
    (ht : ∀ i X Y, U.L i (X ⊗ Y) = U.L i X * U.L i Y) :
    U.UniformlyBounded.IsMonoidal where
  prop_unit := ⟨1, ENNReal.one_ne_top, fun i => (hu i).le⟩
  prop_tensor X Y := by
    rintro ⟨a, ha, hX⟩ ⟨b, hb, hY⟩
    exact ⟨a*b, ENNReal.mul_ne_top ha hb,
      fun i => (ht i (X i) (Y i)).le.trans (mul_le_mul' (hX i) (hY i))⟩

instance [∀ i, Length (C i)] [∀ i, Length.Multiplicative (C i)] (u : Ultrafilter I) :
    (std C u).UniformlyBounded.IsMonoidal :=
  uniformIsMonoidal _ (fun i => by rw [std_L, len_unit, ENNReal.ofReal_one])
    (fun i X Y => by rw [std_L, std_L, std_L, len_tensor, ENNReal.ofReal_mul (len_nonneg _)])

variable [U.UniformlyBounded.IsMonoidal]

instance : U.uniformInclusion.Monoidal := by
  unfold uniformInclusion
  infer_instance

instance [∀ i, BraidedCategory (C i)] : U.uniformInclusion.Braided := by
  unfold uniformInclusion
  infer_instance

instance : U.uniformQ.Monoidal :=
  (inferInstance : (U.uniformInclusion ⋙ U.Q).Monoidal)

instance [∀ i, BraidedCategory (C i)] : U.uniformQ.Braided :=
  (inferInstance : (U.uniformInclusion ⋙ U.Q).Braided)

lemma uniformQ_ε : ε U.uniformQ = 𝟙 _ :=
  show 𝟙 _ ≫ U.Q.map (𝟙 _) = _ by rw [U.Q.map_id, id_comp]; rfl

lemma uniformQ_μ (X Y) : μ U.uniformQ X Y = 𝟙 _ :=
  show 𝟙 _ ≫ U.Q.map (𝟙 _) = _ by rw [U.Q.map_id, id_comp]; rfl

end Uniform

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra
