import Mathlib.CategoryTheory.Iso
import OAI.RepresentationTheory.Graded.TensorProduct

/-!
Supercommutative graded algebras with parity-preserving morphisms and signed tensor products.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory Function

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex

section Parity
variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}

def PreservesParity (L : Grading ℂ U) (M : Grading ℂ V) (f : U →ₗ[ℂ] V) : Prop :=
  ∀ x, f (flipSign L x) = flipSign M (f x)

theorem PreservesParity.id (L : Grading ℂ U) : PreservesParity L L .id :=
  fun _ => rfl

theorem PreservesParity.of_graded {f : U →ₗ[ℂ] V} (hf : OAI.RepresentationTheory.Graded.PreservesDegree L M f) :
    PreservesParity L M f :=
  hf.scale minus

theorem PreservesParity.comp {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    (hg : PreservesParity M N g) (hf : PreservesParity L M f) :
    PreservesParity L N (g ∘ₗ f) := by
  intro x
  rw [LinearMap.comp_apply, hf, hg]
  rfl

private theorem parity_cases (i : Degree) : signElement i = 1 ∨ signElement i = minus := by
  have h2 : minus ^ (2:ℤ) = 1 := by ext <;> norm_num [minus]
  unfold signElement
  rcases Int.even_or_odd i.1 with ⟨k,h⟩|⟨k,h⟩
  · left; rw [h, ← two_mul, zpow_mul, h2, one_zpow]
  · right; rw [h, zpow_add, zpow_mul, h2, one_zpow, zpow_one, one_mul]

theorem PreservesParity.commutes_parity {f : U →ₗ[ℂ] V} (hf : PreservesParity L M f) (i : Degree)
    (x : U) :
    f (scale L (signElement i) x) = scale M (signElement i) (f x) := by
  rcases parity_cases i with h|h
  · rw [h, RepresentationTheory.Algebraic.RationalRep.one,
        RepresentationTheory.Algebraic.RationalRep.one]
  · rw [h]
    exact hf x

open BigradedDG in
/-- Homogeneous x can be moved after applying an even map. -/
theorem PreservesParity.gradedComm {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {R : AlgebraGrading A} {f : U →ₗ[ℂ] A} (hf : PreservesParity L R.toGrading f)
    (h : R.Supercommutative) {i x} (hx : x ∈ L.component i) (a : A) :
    f x * a = scale R.toGrading (signElement i) a * f x := by
  induction a using R.toGrading.induction with
  | A => simp [*, mul_add, add_mul]
  | H j a ha =>
    rw [scale_signElement ha, smul_mul_assoc, h.mul_eq_sign_swap ha, ←hf.commutes_parity,
        scale_signElement hx, map_smul, smul_mul_assoc, smul_smul,
        koszulSign_comm i j, koszulSign_sq, one_smul]

theorem PreservesParity.cross {A B C : Type} [Ring A] [_root_.Algebra ℂ A]
    [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
    {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C}
    {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C}
    (hf : PreservesParity R.toGrading T.toGrading f.toLinearMap)
    (hg : PreservesParity S.toGrading T.toGrading g.toLinearMap) (h : T.Supercommutative) :
    R.GradedCommute S f g :=
  AlgebraGrading.cross_iff.mpr fun i _ hx y =>
    (hf.gradedComm h hx _).trans (congrArg (· * _) (hg.commutes_parity i y).symm)

end Parity

structure SuperAlgebra where
  carrier : Type
  [ring : Ring carrier]
  [algebra : _root_.Algebra ℂ carrier]
  gra : AlgebraGrading carrier
  super : gra.Supercommutative

namespace SuperAlgebra

instance : CoeSort SuperAlgebra Type := ⟨carrier⟩
attribute [instance] ring algebra

variable {A B C : SuperAlgebra}

abbrev L (A : SuperAlgebra) : Grading ℂ A := A.gra.toGrading

/-- Even algebra homomorphisms. -/
structure Hom (A B : SuperAlgebra) where
  alg : A →ₐ[ℂ] B
  even : PreservesParity A.L B.L alg.toLinearMap

instance : Category SuperAlgebra where
  Hom := Hom
  id _ := ⟨.id .., .id _⟩
  comp f g := ⟨g.alg.comp f.alg, g.even.comp f.even⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Hom

theorem alg_injective : Function.Injective (fun f : A ⟶ B => f.alg)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : FunLike (A ⟶ B) A B where
  coe f := f.alg
  coe_injective _ _ h := alg_injective (DFunLike.coe_injective h)

instance : AlgHomClass (A ⟶ B) ℂ A B where
  map_zero f := map_zero f.alg
  map_add f := map_add f.alg
  map_one f := map_one f.alg
  map_mul f := map_mul f.alg
  commutes f := f.alg.commutes

theorem alg_apply (f : A ⟶ B) (a : A) : f.alg a = f a := rfl

theorem ext {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

abbrev lin (f : A ⟶ B) : A →ₗ[ℂ] B := f.alg.toLinearMap

theorem lin_apply (f : A ⟶ B) (a : A) : f.lin a = f a := rfl

theorem flip (f : A ⟶ B) (a : A) :
    f (flipSign A.L a) = flipSign B.L (f a) := f.even a

theorem commutes_parity (f : A ⟶ B) (i : Degree) (a : A) :
    f (scale A.L (signElement i) a) = scale B.L (signElement i) (f a) :=
  f.even.commutes_parity i a

theorem cross (f : A ⟶ C) (g : B ⟶ C) : A.gra.GradedCommute B.gra f.alg g.alg :=
  f.even.cross g.even C.super

/-- A regular (degree-preserving) map. -/
def Regular (f : A ⟶ B) : Prop := A.gra.PreservesGrading B.gra f.alg

theorem Regular.mem {f : A ⟶ B} (hf : f.Regular) {i x}
    (hx : x ∈ A.L.component i) : f x ∈ B.L.component i := hf hx

theorem Regular.graded {f : A ⟶ B} (hf : f.Regular) :
    OAI.RepresentationTheory.Graded.PreservesDegree A.L B.L f.lin := hf

theorem Regular.scale {f : A ⟶ B} (hf : f.Regular) (z : GradingTorus) (a : A) :
    f (scale A.L z a) = scale B.L z (f a) :=
  hf.graded.scale z a

theorem Regular.id (A : SuperAlgebra) : Regular (𝟙 A) :=
  AlgebraGrading.maps_id _

end Hom

scoped instance : MulHomClass (A ⟶ B) A B := inferInstance
scoped instance : OneHomClass (A ⟶ B) A B := inferInstance
scoped instance : AddHomClass (A ⟶ B) A B := inferInstance
scoped instance : ZeroHomClass (A ⟶ B) A B := inferInstance
scoped instance : AddMonoidHomClass (A ⟶ B) A B := inferInstance
scoped instance : MonoidHomClass (A ⟶ B) A B := inferInstance
scoped instance : LinearMapClass (A ⟶ B) ℂ A B := inferInstance
scoped instance : MulActionHomClass (A ⟶ B) ℂ A B := inferInstance

theorem id_apply (a : A) : (𝟙 A) a = a := rfl

theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (a : A) : (f ≫ g) a = g (f a) := rfl

attribute [scoped simp] id_apply comp_apply Hom.alg_apply Hom.lin_apply
attribute [scoped ext] Hom.ext

def ofMaps (f : A →ₐ[ℂ] B) (hf : A.gra.PreservesGrading B.gra f) : A ⟶ B :=
  ⟨f, PreservesParity.of_graded hf⟩

def auto (A : SuperAlgebra) (z : GradingTorus) : A ⟶ A :=
  ofMaps (A.gra.auto z) (scale_graded A.L z)

theorem auto_apply (z : GradingTorus) (a : A) : A.auto z a = scale A.L z a := rfl

theorem auto_one (A : SuperAlgebra) : A.auto 1 = 𝟙 A :=
  Hom.ext (RepresentationTheory.Algebraic.RationalRep.one (scale A.L))

theorem auto_mul (A : SuperAlgebra) (z w : GradingTorus) : A.auto (z*w) = A.auto w ≫ A.auto z :=
  Hom.ext (RepresentationTheory.Algebraic.RationalRep.mul (scale A.L) z w)

theorem regular_iff (f : A ⟶ B) :
    f.Regular ↔ ∀ z, A.auto z ≫ f = f ≫ B.auto z :=
  ⟨fun h z => Hom.ext (h.scale z),
    fun h => graded_iff.mpr fun z => DFunLike.congr_fun (h z)⟩

def isoAlg (e : A ≅ B) : A ≃ₐ[ℂ] B :=
  AlgEquiv.ofAlgHom e.hom.alg e.inv.alg
    (congrArg Hom.alg e.inv_hom_id) (congrArg Hom.alg e.hom_inv_id)

theorem bijective_iso (e : A ≅ B) : Bijective e.hom :=
  (isoAlg e).bijective

def isoOfBijective (f : A ⟶ B) (hf : Bijective f) : A ≅ B :=
  let e := AlgEquiv.ofBijective f.alg hf
  { hom := f
    inv := ⟨e.symm.toAlgHom, by
      intro y
      apply e.injective
      change e (e.symm _) = e (flipSign A.L (e.symm y))
      rw [e.apply_symm_apply]
      have h : e (flipSign A.L (e.symm y)) = flipSign B.L (e (e.symm y)) := f.flip _
      rw [h, e.apply_symm_apply]⟩
    hom_inv_id := Hom.ext e.symm_apply_apply
    inv_hom_id := Hom.ext e.apply_symm_apply }

theorem isIso_iff_bijective (f : A ⟶ B) : IsIso f ↔ Bijective f :=
  ⟨fun _ => bijective_iso (asIso f),
   fun h => inferInstanceAs (IsIso (isoOfBijective f h).hom)⟩

section Plain
variable (R : Type) [CommRing R] [_root_.Algebra ℂ R]

/-- A commutative algebra concentrated in zero degree. -/
abbrev ofCommutativeAlgebra : SuperAlgebra :=
  let G :=
    AlgebraGrading.ofAct (RepresentationTheory.Algebraic.RationalRep.trivial torusCoords R)
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  { carrier := R
    gra := G
    super := by
      change G.GradedCommute G (.id ..) (.id ..)
      apply AlgebraGrading.cross_iff.mpr
      intro i x _ y
      change x * y = scale (install _) (signElement i) y * x
      rw [scale_install]
      exact mul_comm x y }

theorem scale_plain (z : GradingTorus) (x : R) :
    scale (ofCommutativeAlgebra R).L z x = x := by
  change scale (install _) z x = x
  rw [scale_install]
  rfl

theorem degree_plain (x : R) : x ∈ (ofCommutativeAlgebra R).L.component 0 :=
  mem_degree.mpr fun _ => by rw [scale_plain, character_zero, one_smul]

theorem degree_plain_only {i} {x : R} (hx : x ∈ (ofCommutativeAlgebra R).L.component i)
    (hi : i ≠ 0) :
    x = 0 :=
  ((ofCommutativeAlgebra R).L.mem_component.mp hx).symm.trans
    ((ofCommutativeAlgebra R).L.proj_eq_zero_of_ne hi (degree_plain _ x))

end Plain

abbrev base : SuperAlgebra := ofCommutativeAlgebra ℂ

private theorem grade_scalar (A : SuperAlgebra) :
    base.gra.PreservesGrading A.gra (Algebra.ofId ℂ A) := by
  intro i x hx
  by_cases h : i = 0
  · subst i
    exact A.gra.scalar x
  · rw [degree_plain_only ℂ hx h]
    rw [map_zero]; exact Submodule.zero_mem _

def scalar (A : SuperAlgebra) : base ⟶ A :=
  ofMaps _ (grade_scalar A)

theorem scalar_apply (A : SuperAlgebra) (r : ℂ) :
    A.scalar r = algebraMap ℂ A r := rfl

theorem base_unique (f : base ⟶ A) : f = A.scalar :=
  Hom.ext fun r => f.alg.commutes r

instance : Subsingleton (base ⟶ A) :=
  ⟨fun f g => (base_unique f).trans (base_unique g).symm⟩

/-! The signed tensor product as binary coproduct. -/

def signedTensor (A B : SuperAlgebra) : SuperAlgebra where
  carrier := GradedTensor A.gra B.gra
  gra := GradedTensor.gra A.gra B.gra
  super := GradedTensor.isSuper A.super B.super

/-- Identify the underlying vector space. -/
def toTensor (A B : SuperAlgebra) : signedTensor A B ≃ₗ[ℂ] A ⊗[ℂ] B :=
  .refl _ _

/-- Pure tensor. -/
def tmul (A B : SuperAlgebra) : A →ₗ[ℂ] B →ₗ[ℂ] signedTensor A B :=
  GradedTensor.tmul A.gra B.gra

theorem scale_tmul (A B : SuperAlgebra) (z : GradingTorus) (a : A) (b : B) :
    scale (signedTensor A B).L z (tmul A B a b) =
      tmul A B (scale A.L z a) (scale B.L z b) :=
  GradedTensor.scale_tmul' A.gra B.gra z a b

theorem toTensor_tmul (A B : SuperAlgebra) (a : A) (b : B) :
    toTensor A B (tmul A B a b) = a ⊗ₜ[ℂ] b := rfl

@[elab_as_elim]
theorem signedTensor_induction (t : signedTensor A B) {motive : signedTensor A B → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (tmul : ∀ a b, motive (tmul A B a b)) : motive t :=
  GradedTensor.induction t zero add tmul

def left (A B : SuperAlgebra) : A ⟶ signedTensor A B :=
  ofMaps _ (GradedTensor.left_grade _ _)

def right (A B : SuperAlgebra) : B ⟶ signedTensor A B :=
  ofMaps _ (GradedTensor.right_grade _ _)

theorem regular_left (A B : SuperAlgebra) : (left A B).Regular :=
  GradedTensor.left_grade _ _

theorem regular_right (A B : SuperAlgebra) : (right A B).Regular :=
  GradedTensor.right_grade _ _

theorem left_apply (A B : SuperAlgebra) (a : A) :
    left A B a = tmul A B a 1 := rfl

theorem right_apply (A B : SuperAlgebra) (b : B) :
    right A B b = tmul A B 1 b := rfl

theorem left_right (A B : SuperAlgebra) (a : A) (b : B) :
    left A B a * right A B b = tmul A B a b :=
  GradedTensor.left_right a b

theorem tmul_mul {i} {b : B} (hb : b ∈ B.L.component i) (a a' : A) (b' : B) :
    tmul A B a b * tmul A B a' b' =
      tmul A B (a * scale A.L (signElement i) a') (b * b') :=
  GradedTensor.tmul_mul hb a a' b'

theorem signedTensor_ext {f g : signedTensor A B ⟶ C}
    (hl : left A B ≫ f = left A B ≫ g)
    (hr : right A B ≫ f = right A B ≫ g) : f = g :=
  Hom.alg_injective <|
    GradedTensor.ext (DFunLike.congr_fun hl) (DFunLike.congr_fun hr)

section Pair
variable (f : A ⟶ C) (g : B ⟶ C)

private def pairAlg : signedTensor A B →ₐ[ℂ] C :=
  GradedTensor.desc _ _ (f.cross g)

private theorem pairAlg_tmul (a : A) (b : B) :
    pairAlg f g (tmul A B a b) = f a * g b := rfl

def pair : signedTensor A B ⟶ C where
  alg := pairAlg f g
  even t := by
    change pairAlg f g (scale _ _ t) = scale _ _ (pairAlg f g t)
    induction t using signedTensor_induction with
    | zero => simp
    | add => simp [*]
    | tmul a b =>
      rw [SuperAlgebra.scale_tmul, pairAlg_tmul, pairAlg_tmul, C.gra.scale_mul]
      exact congrArg₂ (· * ·) (f.flip a) (g.flip b)

theorem pair_tmul (a : A) (b : B) :
    pair f g (tmul A B a b) = f a * g b := pairAlg_tmul f g a b

theorem left_pair : left A B ≫ pair f g = f :=
  Hom.alg_injective (GradedTensor.desc_comp_left _ _ (f.cross g))

theorem right_pair : right A B ≫ pair f g = g :=
  Hom.alg_injective (GradedTensor.desc_comp_right _ _ (f.cross g))

theorem pair_left (a : A) : pair f g (left A B a) = f a :=
  DFunLike.congr_fun (left_pair f g) a

theorem pair_right (b : B) : pair f g (right A B b) = g b :=
  DFunLike.congr_fun (right_pair f g) b

theorem pair_comp {D : SuperAlgebra} (h : C ⟶ D) :
    pair f g ≫ h = pair (f ≫ h) (g ≫ h) :=
  signedTensor_ext (by rw [← Category.assoc, left_pair, left_pair])
          (by rw [← Category.assoc, right_pair, right_pair])

end Pair

attribute [scoped simp] left_pair right_pair pair_left pair_right

variable {D : SuperAlgebra}

def signedTensorMap (f : A ⟶ C) (g : B ⟶ D) : signedTensor A B ⟶ signedTensor C D :=
  pair (f ≫ left _ _) (g ≫ right _ _)

theorem left_signedTensorMap (f : A ⟶ C) (g : B ⟶ D) :
    left A B ≫ signedTensorMap f g = f ≫ left C D := left_pair _ _

theorem right_signedTensorMap (f : A ⟶ C) (g : B ⟶ D) :
    right A B ≫ signedTensorMap f g = g ≫ right C D := right_pair _ _

theorem signedTensorMap_tmul (f : A ⟶ C) (g : B ⟶ D) (a : A) (b : B) :
    signedTensorMap f g (tmul A B a b) = tmul C D (f a) (g b) := by
  rw [signedTensorMap, SuperAlgebra.pair_tmul, comp_apply, comp_apply, left_right]

theorem signedTensorMap_id (A B : SuperAlgebra) : signedTensorMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply signedTensor_ext
  · rw [left_signedTensorMap, Category.id_comp, Category.comp_id]
  · rw [right_signedTensorMap, Category.id_comp, Category.comp_id]

theorem signedTensorMap_pair {E : SuperAlgebra} (f : A ⟶ C) (g : B ⟶ D)
    (u : C ⟶ E) (v : D ⟶ E) :
    signedTensorMap f g ≫ pair u v = pair (f ≫ u) (g ≫ v) := by
  rw [signedTensorMap, pair_comp, Category.assoc, Category.assoc, left_pair, right_pair]

attribute [scoped simp] left_signedTensorMap right_signedTensorMap signedTensorMap_id

end SuperAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients
