module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingCone.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits P5.Delta

universe v u

variable {C : Type*} [Category* C] [Preadditive C]

/-- A differential linear in a polynomial parameter. -/
structure Ink (X : ℤ → C) where
  d₀ (i : ℤ) : X i ⟶ X (i+1)
  d₁ (i : ℤ) : X i ⟶ X (i+1)
  sq₀ (i : ℤ) : d₀ i ≫ d₀ (i+1) = 0
  cross (i : ℤ) : d₀ i ≫ d₁ (i+1) + d₁ i ≫ d₀ (i+1) = 0
  sq₁ (i : ℤ) : d₁ i ≫ d₁ (i+1) = 0

variable {X : ℤ → C} {A B : C}
variable {D : Type*} [Category* D] [Preadditive D]

namespace Ink

variable (P : Ink X) (T : C ⥤ D) [T.Additive] (z : T ⟶ T)

/-- Evaluate on a natural endomorphism. -/
def step (i : ℤ) : T.obj (X i) ⟶ T.obj (X (i+1)) :=
  T.map (P.d₀ i) + T.map (P.d₁ i) ≫ z.app _

lemma step_step (i : ℤ) : P.step T z i ≫ P.step T z (i+1) = 0 := by
  unfold step
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    ← T.map_comp, sq₀, T.map_zero, zero_add]
  simp only [Category.assoc, ← z.naturality, ← z.naturality_assoc, ← T.map_comp_assoc, sq₁,
    T.map_zero, zero_comp, add_zero]
  rw [← Preadditive.add_comp, ← T.map_add, cross, T.map_zero, zero_comp]

/-- The evaluated complex. -/
@[instance_reducible]
def complex : CochainComplex D ℤ :=
  CochainComplex.of _ (P.step T z) (P.step_step T z)

lemma complex_d (i : ℤ) : (P.complex T z).d i (i+1) = P.step T z i :=
  CochainComplex.of_d _ (P.step T z) i

-- Also recommended downstream when working with sat0/sat1
/-- Evaluate at zero. -/
abbrev sat0 : CochainComplex C ℤ := P.complex (𝟭 C) 0

lemma sat0_d (i : ℤ) : P.sat0.d i (i+1) = P.d₀ i := by
  refine (complex_d P (𝟭 C) 0 i).trans ?_
  simp [step]

/-- Evaluate at one. -/
abbrev sat1 : CochainComplex C ℤ := P.complex (𝟭 C) (𝟙 _)

lemma sat1_d (i : ℤ) : P.sat1.d i (i+1) = P.d₀ i + P.d₁ i := by
  refine (complex_d P (𝟭 C) (𝟙 _) i).trans ?_
  change P.d₀ i + P.d₁ i ≫ 𝟙 _ = _
  rw [Category.comp_id]

end Ink

-- Also recommended downstream, to identify 1+1 with 2
/-- An ink complex and a map into it from a two-term model (degrees 1, 2).
The map itself doesn't involve the parameter. -/
structure Glide (X : ℤ → C) (a b : A ⟶ B) extends Ink X where
  f : A ⟶ X 1
  g : B ⟶ X 2
  comm₀ : f ≫ d₀ 1 = a ≫ g
  comm₁ : f ≫ d₁ 1 = b ≫ g
  cycle₀ : g ≫ d₀ 2 = 0
  cycle₁ : g ≫ d₁ 2 = 0

namespace Glide

/-- The differential in the two-term model, evaluated on a natural endomorphism. -/
def factor (a b : A ⟶ B) (T : C ⥤ D) (z : T ⟶ T) : T.obj A ⟶ T.obj B :=
  T.map a + T.map b ≫ z.app _

variable {a b : A ⟶ B} (P : Glide X a b)

section
variable [HasZeroObject D] (T : C ⥤ D) [T.Additive] (z : T ⟶ T)

/-- The chain map between evaluated complexes. -/
def arrow : Model (factor a b T z) ⟶ P.complex T z :=
  Model.desc _ (T.map P.f) (T.map P.g)
    (by
      change _ ≫ (P.complex T z).d 1 (1+1) = _
      rw [Ink.complex_d, Ink.step,
        Preadditive.comp_add, ← T.map_comp, ← T.map_comp_assoc, comm₀, comm₁, factor,
        Preadditive.add_comp, T.map_comp, T.map_comp, Category.assoc, Category.assoc,
        z.naturality])
    (by
      change _ ≫ (P.complex T z).d 2 (2+1) = _
      rw [Ink.complex_d, Ink.step, Preadditive.comp_add,
        ← T.map_comp, ← T.map_comp_assoc, cycle₀, cycle₁, T.map_zero, zero_comp, add_zero])

lemma arrow_one : (P.arrow T z).f 1 = T.map P.f := rfl

lemma arrow_two : (P.arrow T z).f 2 = T.map P.g := rfl

end

/-- Quasi-isomorphism even after application of an arbitrary additive functor,
with the variable evaluated at any natural endomorphism of the functor. -/
def Flows : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Abelian E] (T : C ⥤ E) [T.Additive] (z : T ⟶ T),
    QuasiIso (P.arrow T z)

/-! ## Cone as a polynomial complex -/

variable [HasZeroObject C]

/-- The coefficient (constant) of the chain map. -/
def coeff : (i : ℤ) → (modelTerm A B i ⟶ X i) :=
  placePair P.f P.g (fun _ => 0)

lemma coeff_one : P.coeff 1 = P.f := rfl
lemma coeff_two : P.coeff 2 = P.g := rfl

lemma square₀ (i : ℤ) :
    P.coeff i ≫ P.d₀ i = (Model a).d i (i+1) ≫ P.coeff (i+1) := by
  induction i using modelInd with
  | one => exact P.comm₀
  | two =>
    rw [Model.d_two, zero_comp]
    exact P.cycle₀
  | other i h k => exact (modelTerm_zero A B i h k).eq_of_src _ _

lemma square₁ (i : ℤ) :
    P.coeff i ≫ P.d₁ i = (Model b).d i (i+1) ≫ P.coeff (i+1) := by
  induction i using modelInd with
  | one => exact P.comm₁
  | two =>
    rw [Model.d_two, zero_comp]
    exact P.cycle₁
  | other i h k => exact (modelTerm_zero A B i h k).eq_of_src _ _

section
variable [HasZeroObject D] (T : C ⥤ D)

def forward (A B : C) :
    (i : ℤ) → (T.obj (modelTerm A B i) ⟶ modelTerm (T.obj A) (T.obj B) i) :=
  placePair (𝟙 _) (𝟙 _) (fun _ => 0)

omit [Preadditive C] in
lemma forward_one (A B : C) : forward T A B 1 = 𝟙 _ := rfl

omit [Preadditive C] in
lemma forward_two (A B : C) : forward T A B 2 = 𝟙 _ := rfl

variable [T.Additive] (z : T ⟶ T)

lemma forward_iso (A B : C) (i : ℤ) : IsIso (forward T A B i) := by
  induction i using modelInd with
  | one => rw [forward_one]; infer_instance
  | two => rw [forward_two]; infer_instance
  | other i h k =>
    exact (T.map_isZero (modelTerm_zero A B i h k)).isIso
      (modelTerm_zero _ _ i h k) _

lemma forward_d (a b : A ⟶ B) (i : ℤ) :
    forward T A B i ≫ (Model (factor a b T z)).d i (i+1) =
      (T.map ((Model a).d i (i+1)) + T.map ((Model b).d i (i+1)) ≫ z.app _) ≫
        forward T A B (i+1) := by
  induction i using modelInd with
  | one =>
    change 𝟙 _ ≫ factor a b T z = factor a b T z ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  | two => exact (modelTerm_zero (T.obj A) (T.obj B) (2+1) (by decide) (by decide)).eq_of_tgt _ _
  | other i h k => exact (T.map_isZero (modelTerm_zero A B i h k)).eq_of_src _ _

lemma forward_arrow (i : ℤ) :
    forward T A B i ≫ (P.arrow T z).f i = T.map (P.coeff i) := by
  induction i using modelInd with
  | one => rw [forward_one, Category.id_comp, arrow_one, coeff_one]
  | two => rw [forward_two, Category.id_comp, arrow_two, coeff_two]
  | other i h k => exact (T.map_isZero (modelTerm_zero A B i h k)).eq_of_src _ _

end

lemma blocked (a b : A ⟶ B) (i : ℤ) :
    (Model a).d i (i+1) ≫ (Model b).d (i+1) (i+1+1) = 0 := by
  by_cases h : i ≤ 0
  · exact (Model.term_zero a i (by omega) (by omega)).eq_of_src _ _
  exact (Model.term_zero b (i+1+1) (by omega) (by omega)).eq_of_tgt _ _

variable [HasBinaryBiproducts C]

abbrev sums (X : ℤ → C) (A B : C) (i : ℤ) :=
  BinSum.std (modelTerm A B (i+1)) (X i)

/-- Cone as an ink. -/
def cone : Ink (fun i => modelTerm A B (i+1) ⊞ X i) where
  d₀ i := (sums X A B i).mat (sums X A B _)
    (-((Model a).d _ _)) 0 (P.coeff (i+1)) (P.d₀ i)
  d₁ i := (sums X A B i).mat (sums X A B _)
    (-((Model b).d _ _)) 0 0 (P.d₁ i)
  sq₀ i := by
    rw [BinSum.mat_mat]
    simp [P.sq₀, P.square₀]
  cross i := by
    rw [BinSum.mat_mat, BinSum.mat_mat, ← BinSum.mat_add]
    simp [blocked, P.square₁, P.cross]
  sq₁ i := by
    rw [BinSum.mat_mat]
    simp [P.sq₁]

open _root_.CochainComplex CochainComplex mappingCone

section
variable [HasBinaryBiproducts D] {K L : CochainComplex D ℤ} (f : K ⟶ L)

/-- Matrix coordinates on a cone in degree i. -/
@[instance_reducible]
def coneSum (i : ℤ) : BinSum (K.X (i+1)) (L.X i) where
  pt := (mappingCone f).X i
  fst := fstX f i
  snd := sndX f i
  inl := inlX f i
  inr := (inr f).f i
  inl_fst := inlX_fstX ..
  inl_snd := inlX_sndX ..
  inr_fst := inr_f_fstX ..
  inr_snd := inr_f_sndX ..
  total := fstX_inlX_add ..

lemma coneSum_d (i : ℤ) : (mappingCone f).d i (i+1) =
    (coneSum f i).mat (coneSum f (i+1)) (-(K.d (i+1) (i+1+1))) 0 (f.f (i+1)) (L.d i (i+1)) := by
  apply (coneSum f (i+1)).hom_ext
  · rw [BinSum.mat_fst, BinSum.desc_left, Preadditive.comp_neg]
    exact d_fstX ..
  · rw [BinSum.mat_snd]
    exact d_sndX ..

end

section
variable (T : C ⥤ D) [T.Additive] (z : T ⟶ T)

lemma cone_step (i : ℤ) :
    P.cone.step T z i =
      ((sums X A B i).image T).mat ((sums X A B (i+1)).image T)
        (-(T.map ((Model a).d (i+1) (i+1+1)) +
          T.map ((Model b).d (i+1) (i+1+1)) ≫ z.app _))
        0 (T.map (P.coeff (i+1))) (P.step T z i) := by
  change T.map ((sums X A B i).mat _ _ _ _ _) +
    T.map ((sums X A B i).mat _ _ _ _ _) ≫ z.app (sums X A B (i+1)).pt = _
  rw [BinSum.image_mat, BinSum.image_mat, (sums X A B (i+1)).image_naturality T T z,
    BinSum.mat_map, ← BinSum.mat_add]
  simp only [Functor.map_neg, Functor.map_zero, zero_comp, add_zero, Ink.step,
    Preadditive.neg_comp, neg_add]
  rfl

variable [HasZeroObject D] [HasBinaryBiproducts D]

attribute [local instance] forward_iso

/-- Evaluating the cone gives the cone of the evaluated map. -/
def coneIso : P.cone.complex T z ≅ mappingCone (P.arrow T z) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => ((sums X A B i).image T).mapIso (coneSum (P.arrow T z) i)
      (asIso (forward T A B (i+1))) (.refl _))
    (by
      rintro i _ rfl
      rw [Ink.complex_d, coneSum_d, cone_step, BinSum.mapIso_hom, BinSum.mapIso_hom,
        BinSum.map_mat, BinSum.mat_map]
      simp only [asIso_hom, Iso.refl_hom, comp_zero, zero_comp, Category.comp_id,
        Category.id_comp, Ink.complex_d, Preadditive.comp_neg, Preadditive.neg_comp,
        forward_arrow, forward_d])

end

lemma acyclic_cone {E : Type*} [Category* E] [Abelian E] (T : C ⥤ E) [T.Additive] (z : T ⟶ T) :
    (P.cone.complex T z).Acyclic ↔ QuasiIso (P.arrow T z) := by
  rw [(les (P.arrow T z)).quasiIso_f_iff]
  let i := P.coneIso T z
  exact ⟨fun h n => (h n).of_iso i, fun h n => (h n).of_iso i.symm⟩

end Glide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
