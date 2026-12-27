module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Two-term model

Complex `A ⟶ B` in cochain degrees 1 and 2. Custom rather than `HomologicalComplex.double`
for definitional equalities in these degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Limits ZeroObject HomologicalComplex

variable {C : Type*} [Category* C] {A B : C}

section
variable [HasZeroObject C]

@[instance_reducible]
def placePair {motive : ℤ → Sort*} (one : motive 1) (two : motive 2)
    (rest : ∀ i, motive i) : (i : ℤ) → motive i
  | .ofNat (.succ .zero) => one
  | .ofNat (.succ (.succ .zero)) => two
  | i => rest i

@[instance_reducible]
def modelTerm (A B : C) : ℤ → C :=
  placePair A B (fun _ => 0)

@[elab_as_elim]
lemma modelInd {motive : ℤ → Prop} (one : motive 1) (two : motive 2)
    (other : ∀ i, i ≠ 1 → i ≠ 2 → motive i) (i : ℤ) : motive i := by
  obtain rfl | h := eq_or_ne i 1
  · exact one
  obtain rfl | h' := eq_or_ne i 2
  · exact two
  exact other i h h'

lemma modelTerm_zero (A B : C) (i : ℤ) (h : i ≠ 1) (h' : i ≠ 2) :
    IsZero (modelTerm A B i) := by
  unfold modelTerm placePair
  split
  · exact absurd rfl h
  · exact absurd rfl h'
  · exact isZero_zero _

variable [HasZeroMorphisms C]

@[instance_reducible]
def modelStep (d : A ⟶ B) :
    (i j : ℤ) → (modelTerm A B i ⟶ modelTerm A B j) :=
  placePair (placePair 0 d (fun _ => 0)) (fun _ => 0) (fun _ _ => 0)

/-- Two-term cochain complex, in degrees 1 and 2. -/
@[instance_reducible]
def Model (d : A ⟶ B) : CochainComplex C ℤ where
  X := modelTerm A B
  d := modelStep d
  shape i j h := by
    induction i using modelInd with
    | one =>
      induction j using modelInd with
      | one => rfl
      | two => exact (h rfl).elim
      | other j h₁ h₂ => exact (modelTerm_zero A B j h₁ h₂).eq_of_tgt _ _
    | two => rfl
    | other i h₁ h₂ => exact (modelTerm_zero A B i h₁ h₂).eq_of_src _ _
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    by_cases hl : i ≤ 0
    · exact (modelTerm_zero A B i (by omega) (by omega)).eq_of_src _ _
    · exact (modelTerm_zero A B k (by omega) (by omega)).eq_of_tgt _ _

namespace Model

lemma term_zero (d : A ⟶ B) (i : ℤ) (h : i ≠ 1) (h' : i ≠ 2) :
    IsZero ((Model d).X i) :=
  modelTerm_zero _ _ _ h h'

lemma d_one (d : A ⟶ B) : (Model d).d 1 2 = d := rfl

lemma d_two (d : A ⟶ B) (j) : (Model d).d 2 j = 0 := rfl

variable {d : A ⟶ B} {K : CochainComplex C ℤ}

lemma ext {f g : Model d ⟶ K} (h : f.f 1 = g.f 1) (h' : f.f 2 = g.f 2) : f = g := by
  ext i
  refine modelInd h h' ?_ i
  exact fun j a b => (term_zero d j a b).eq_of_src _ _

section
variable (d) (x : A ⟶ K.X 1) (y : B ⟶ K.X 2)
  (h : x ≫ K.d 1 2 = d ≫ y) (k : y ≫ K.d 2 3 = 0)

/-- Construct a map out of the model by its two components. -/
def desc : Model d ⟶ K := CochainComplex.ofHom
  (placePair x y (fun _ => 0)) (by
    intro i
    induction i using modelInd with
    | one => exact h
    | two =>
      rw [d_two, zero_comp]
      exact k
    | other i a b => exact (term_zero d i a b).eq_of_src _ _)

lemma desc_one : (desc d x y h k).f 1 = x := rfl

lemma desc_two : (desc d x y h k).f 2 = y := rfl

end

section
variable {A' B' : C} (d) (d' : A' ⟶ B') (x : A ⟶ A') (y : B ⟶ B')
  (h : x ≫ d' = d ≫ y)

def map : Model d ⟶ Model d' :=
  desc d x y h comp_zero

lemma map_one : (map d d' x y h).f 1 = x := rfl

lemma map_two : (map d d' x y h).f 2 = y := rfl

end

end Model

end

namespace Model

variable [Abelian C] (d : A ⟶ B)

lemma i_iso : IsIso ((Model d).homologyι 2) :=
  (Model d).isIso_homologyι _ _ rfl (d_two ..)

attribute [local instance] i_iso

/-- Canonical projection to second cohomology. -/
def q : B ⟶ (Model d).homology 2 :=
  (Model d).pOpcycles 2 ≫ inv ((Model d).homologyι 2)

@[reassoc]
lemma q_ι : q d ≫ (Model d).homologyι 2 = (Model d).pOpcycles 2 := by
  rw [q, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma epi_q : Epi (q d) := by
  unfold q
  infer_instance

lemma exact : ExactPair d (q d) := by
  rw [← exactPair_comp_mono_iff ((Model d).homologyι 2), q_ι]
  exact ⟨(Model d).d_pOpcycles 1 2, ShortComplex.exact_of_g_is_cokernel _
    ((Model d).opcyclesIsCokernel 1 2 (by simp))⟩

lemma ses (h : Mono d) : IsSES d (q d) :=
  ⟨exact d, h, epi_q d⟩

variable {d} in
lemma q_natural {A' B' : C} {d' : A' ⟶ B'} (f : Model d ⟶ Model d') :
    q d ≫ homologyMap f 2 = f.f 2 ≫ q d' := by
  rw [← cancel_mono ((Model d').homologyι 2), Category.assoc, homologyι_naturality, q_ι_assoc,
    Category.assoc, q_ι, p_opcyclesMap]

lemma exactAt_one : (Model d).ExactAt 1 ↔ Mono d := by
  rw [exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  exact ShortComplex.exact_iff_mono _ rfl

lemma vanishing (h : Mono d) (i : ℤ) (hi : i ≠ 2) : IsZero ((Model d).homology i) := by
  apply ExactAt.isZero_homology
  obtain rfl | hn := eq_or_ne i 1
  · exact (exactAt_one d).mpr h
  exact .of_isZero (term_zero d i hn hi)

lemma acyclic : (Model d).Acyclic ↔ IsIso d := by
  constructor
  · intro H
    exact (ses d ((exactAt_one d).mp (H 1))).isIso_f_iff.mpr (H 2).isZero_homology
  · intro h i
    rw [exactAt_iff_isZero_homology]
    obtain rfl | hi := eq_or_ne i 2
    · exact (ses d inferInstance).isIso_f_iff.mp h
    exact vanishing d inferInstance i hi

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
