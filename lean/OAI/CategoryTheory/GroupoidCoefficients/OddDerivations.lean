import OAI.CategoryTheory.GroupoidCoefficients.SuperAlgebras

/-!
Square-zero extensions and odd dual numbers encode odd derivations along a homomorphism.
-/

/-! Square zero extension of ℂ by a graded vector space. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct
open _root_.CategoryTheory Function

open OAI.RepresentationTheory.Graded OAI.Algebra.BigradedComplex

namespace SuperAlgebra

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ U) (M : Grading ℂ V) (N : Grading ℂ W)

section Raw
open TrivSqZeroExt

private def squareZeroAct :
    RepresentationTheory.Algebraic.RationalRep torusCoords (TrivSqZeroExt ℂ U) :=
  (RepresentationTheory.Algebraic.RationalRep.trivial torusCoords ℂ).prod (scale L)

private theorem squareZeroAct_fst (z x) : (squareZeroAct L z x).fst = x.fst := rfl

private theorem squareZeroAct_snd (z x) : (squareZeroAct L z x).snd = scale L z x.snd := rfl

local instance : Module ℂᵐᵒᵖ U :=
  Module.compHom U (RingEquiv.toOpposite ℂ).symm.toRingHom

local instance : IsCentralScalar ℂ U :=
  ⟨fun _ _ => rfl⟩

private def squareZeroGra : AlgebraGrading (TrivSqZeroExt ℂ U) :=
  .ofAct (squareZeroAct L) {
    one z := ext rfl (by rw [squareZeroAct_snd, snd_one, map_zero])
    mul z x y := ext rfl (by
      rw [squareZeroAct_snd, snd_mul, snd_mul, squareZeroAct_snd, squareZeroAct_snd,
          squareZeroAct_fst, squareZeroAct_fst]
      rw [op_smul_eq_smul, op_smul_eq_smul, map_add, map_smul, map_smul])
  }

private theorem squareZeroFst_grade :
    (squareZeroGra L).PreservesGrading base.gra (fstHom ℂ ℂ U) := by
  apply graded_iff.mpr
  intro z x
  change (scale (install (squareZeroAct L)) z x).fst = scale base.L z x.fst
  rw [scale_install, scale_plain, squareZeroAct_fst]

private theorem squareZeroSuper : (squareZeroGra L).Supercommutative := by
  change (squareZeroGra L).GradedCommute (squareZeroGra L) (.id ..) (.id ..)
  refine AlgebraGrading.cross_iff.mpr ?_
  intro i x hx y
  change x * y = scale (install (squareZeroAct L)) (signElement i) y * x
  by_cases hi : i = 0
  · subst i; rw [signElement_zero, RepresentationTheory.Algebraic.RationalRep.one, mul_comm]
  · have h : x.fst = 0 := degree_plain_only ℂ (squareZeroFst_grade L hx) hi
    rw [scale_install, mul_comm _ x]
    exact ext rfl (by simp [snd_mul, squareZeroAct_fst, h])

/-- Square-zero algebra ℂ ⊕ U. -/
def squareZero : SuperAlgebra where
  carrier := TrivSqZeroExt ℂ U
  gra := squareZeroGra L
  super := squareZeroSuper L

namespace SquareZero

def aug : squareZero L ⟶ base :=
  ofMaps _ (squareZeroFst_grade L)

def coeff : squareZero L →ₗ[ℂ] U := sndHom ℂ U

def put : U →ₗ[ℂ] squareZero L := inrHom ℂ U

theorem grade_coeff : OAI.RepresentationTheory.Graded.PreservesDegree (squareZero L).L L (coeff L) := by
  refine graded_iff.mpr fun z x => ?_
  change (scale (install (squareZeroAct L)) z x).snd = _
  erw [scale_install, squareZeroAct_snd]
  rfl

theorem grade_put : OAI.RepresentationTheory.Graded.PreservesDegree L (squareZero L).L (put L) := by
  refine graded_iff.mpr fun z u => ?_
  change _ = scale (install (squareZeroAct L)) z (put L u)
  rw [scale_install]
  rfl

theorem aug_put (u : U) : aug L (put L u) = 0 := rfl

theorem coeff_put (u : U) : coeff L (put L u) = u := rfl

theorem coeff_one : coeff L 1 = 0 := rfl

theorem coeff_mul (x y : squareZero L) :
    coeff L (x*y) = aug L x • coeff L y + aug L y • coeff L x := rfl

theorem ext {x y : squareZero L}
    (h : aug L x = aug L y) (h' : coeff L x = coeff L y) : x = y :=
  TrivSqZeroExt.ext h h'

end SquareZero
end Raw

namespace SquareZero

theorem aug_scalar (c : ℂ) :
    aug L ((squareZero L).scalar c) = c := rfl

theorem coeff_scalar (c : ℂ) :
    coeff L ((squareZero L).scalar c) = 0 := rfl

theorem decomp (x : squareZero L) :
    (squareZero L).scalar (aug L x) + put L (coeff L x) = x :=
  ext L
    (by rw [map_add, aug_scalar, aug_put, add_zero])
    (by rw [map_add, coeff_scalar, coeff_put, zero_add])

theorem put_sq (u v : U) : put L u * put L v = 0 :=
  ext L (by rw [map_mul, aug_put, zero_mul, map_zero]) (by simp [coeff_mul, aug_put])

@[elab_as_elim]
theorem induction (x : squareZero L) {motive : squareZero L → Prop}
    (scalar : ∀ c, motive ((squareZero L).scalar c))
    (put : ∀ u, motive (put L u))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← decomp L x]
  exact add _ _ (scalar _) (put _)

variable {A : SuperAlgebra}

section Desc
variable (f : U →ₗ[ℂ] A)

private def extension : squareZero L →ₗ[ℂ] A :=
  (aug L ≫ A.scalar).lin + f ∘ₗ coeff L

private theorem extension_apply (x : squareZero L) :
    extension L f x = A.scalar (aug L x) + f (coeff L x) := rfl

def desc (hf : PreservesParity L A.L f) (sq : ∀ u v, f u * f v = 0) :
    squareZero L ⟶ A where
  alg := AlgHom.ofLinearMap (extension L f)
    (by rw [extension_apply, coeff_one, map_one, map_one, map_zero, add_zero])
    (by
      intro x y
      rw [extension_apply, extension_apply, extension_apply, coeff_mul,
        map_add f, map_smul, map_smul, map_mul, map_mul,
        add_mul, mul_add, mul_add, sq, add_zero, add_assoc,
        scalar_apply, scalar_apply, Algebra.smul_def, Algebra.smul_def,
        Algebra.commutes (aug L y) (f _)])
  even x := by
    change extension L f _ = flipSign A.L (extension L f _)
    rw [extension_apply, extension_apply, map_add,
        (aug L).flip, A.scalar.flip,
        (grade_coeff L).scale, hf]

variable (hf : PreservesParity L A.L f) (sq : ∀ u v, f u * f v = 0)

theorem desc_apply (x : squareZero L) :
    desc L f hf sq x = A.scalar (aug L x) + f (coeff L x) := rfl

theorem desc_put (u : U) :
    desc L f hf sq (put L u) = f u := by
  rw [desc_apply, aug_put, coeff_put, map_zero, zero_add]

end Desc

def map (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f) : squareZero L ⟶ squareZero M :=
  desc L (put M ∘ₗ f) ((PreservesParity.of_graded (grade_put M)).comp hf) (fun _ _ => put_sq M ..)

variable (f : U →ₗ[ℂ] V) (hf : PreservesParity L M f)

theorem map_put (u : U) :
    map L M f hf (put L u) = put M (f u) := by
  rw [map, desc_put, LinearMap.comp_apply]

theorem aug_map (x : squareZero L) :
    aug M (map L M f hf x) = aug L x := by
  rw [map, desc_apply, map_add, aug_scalar, LinearMap.comp_apply, aug_put, add_zero]

theorem coeff_map (x : squareZero L) :
    coeff M (map L M f hf x) = f (coeff L x) := by
  rw [map, desc_apply, map_add, coeff_scalar, LinearMap.comp_apply, coeff_put, zero_add]

end SquareZero

attribute [scoped simp] SquareZero.aug_put SquareZero.coeff_put SquareZero.coeff_one SquareZero.aug_scalar
  SquareZero.coeff_scalar SquareZero.desc_put SquareZero.map_put SquareZero.aug_map SquareZero.coeff_map

/-!
## Odd dual numbers

`dual A` adjoins η of degree -step.
-/

section Dual

variable {A B C : SuperAlgebra}

/-- One-dimensional space in degree -step. -/
def oddLine : Grading ℂ ℂ where
  proj i := if i = -step then LinearMap.id else 0
  proj_idempotent i x := by split <;> rfl
  proj_orthogonal i j x h := by
    by_cases hj : j = -step
    · subst j; rw [ite_eq_right h]; rfl
    · rw [ite_eq_right hj, LinearMap.zero_apply, map_zero]
  spans _ _ h x := h (-step) x (by rw [ite_eq_left rfl]; rfl)

theorem oddLine_degree (c : ℂ) : c ∈ oddLine.component (-step) := by
  rw [Grading.mem_component]
  simp [oddLine]

abbrev dual (A : SuperAlgebra) : SuperAlgebra := signedTensor (squareZero oddLine) A

namespace Dual
variable (A)

private theorem parity_neg_step : signElement (-step) = minus := by
  apply mul_right_cancel (b := signElement step)
  rw [← signElement_add, neg_add_cancel, signElement_zero, ← signElement_step, signElement_sq]

private theorem eps_neg_step : sign ℂ (-step) = -1 := by
  rw [← signElement_val, parity_neg_step]
  simp [minus]

def eta : dual A := left _ _ (SquareZero.put oddLine 1)

def incl : A ⟶ dual A := right _ _

/-- Augmentation (set η = 0). -/
def body : dual A ⟶ A := pair (SquareZero.aug _ ≫ A.scalar) (𝟙 _)

/-- Linear coefficient of η, positioned on the left. -/
def tangent : dual A →ₗ[ℂ] A :=
  TensorProduct.lift ((LinearMap.lsmul ℂ A).comp (SquareZero.coeff oddLine))

theorem tangent_tmul (r : squareZero oddLine) (a : A) :
    tangent A (tmul _ _ r a) = SquareZero.coeff oddLine r • a := rfl

theorem regular_incl : (incl A).Regular := regular_right _ _

theorem body_incl (a : A) : body A (incl A a) = a := pair_right _ _ _

theorem body_eta : body A (eta A) = 0 := by
  rw [body, eta, pair_left, comp_apply, SquareZero.aug_put, map_zero]

theorem tangent_incl (a : A) : tangent A (incl A a) = 0 := by
  rw [incl, right_apply, tangent_tmul, SquareZero.coeff_one, zero_smul]

theorem tangent_eta_incl (a : A) :
    tangent A (eta A * incl A a) = a := by
  rw [eta, incl, left_right, tangent_tmul, SquareZero.coeff_put, one_smul]

theorem tangent_eta : tangent A (eta A) = 1 := by
  simpa using tangent_eta_incl A 1

theorem tangent_one : tangent A 1 = 0 := by
  simpa using tangent_incl A 1

theorem eta_degree : eta A ∈ (dual A).L.component (-step) :=
  regular_left _ _ (SquareZero.grade_put _ (oddLine_degree 1))

theorem eta_sq : eta A * eta A = 0 := by
  rw [eta, ← map_mul, SquareZero.put_sq, map_zero]

theorem flip_eta : flipSign (dual A).L (eta A) = -eta A := by
  rw [flipSign_on (eta_degree A), eps_neg_step, neg_one_smul]

theorem mul_eta (x : dual A) :
    x * eta A = eta A * flipSign (dual A).L x := by
  rw [(dual A).super.mul_eq_sign_swap (eta_degree _), parity_neg_step]
  exact congrArg (· * eta A) (flipSign_flipSign (dual A).L x).symm

theorem left_put (c : ℂ) :
    left _ A (SquareZero.put oddLine c) = c • eta A := by
  rw [eta, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

@[elab_as_elim]
theorem induction (x : dual A) {motive : dual A → Prop}
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (pure : ∀ a, motive (incl A a))
    (nil : ∀ a, motive (eta A * incl A a)) :
    motive x := by
  induction x using signedTensor_induction with
  | zero => simpa using pure 0
  | add => exact add _ _ ‹_› ‹_›
  | tmul r a =>
    rw [←left_right]
    change motive (_ * incl A a)
    induction r using SquareZero.induction with
    | add => rw [map_add, add_mul]; exact add _ _ ‹_› ‹_›
    | scalar c =>
      rw [scalar_apply, AlgHomClass.commutes, ← Algebra.smul_def, ← map_smul]
      exact pure _
    | put c =>
      rw [left_put, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
      exact nil _

theorem decomp (x : dual A) :
    incl A (body A x) + eta A * incl A (tangent A x) = x := by
  induction x using induction A with
  | pure => simp [body_incl, tangent_incl]
  | nil => simp [body_eta, tangent_eta_incl]
  | add x y h h' =>
    rw [map_add, map_add, map_add, map_add, mul_add, add_add_add_comm, h, h']

theorem ext {x y : dual A} (hb : body A x = body A y)
    (ht : tangent A x = tangent A y) : x = y :=
  (decomp A x).symm.trans (by rw [hb, ht, decomp])

theorem tangent_mul (x y : dual A) :
    tangent A (x*y) = tangent A x * body A y + flipSign A.L (body A x) * tangent A y := by
  induction x using induction A with
  | add =>
    simp only [add_mul, map_add, *]
    abel
  | pure a =>
    rw [body_incl, tangent_incl, zero_mul, zero_add]
    induction y using induction A with
    | add => simp [mul_add, *]
    | pure => rw [← map_mul, tangent_incl, tangent_incl, mul_zero]
    | nil =>
      rw [← mul_assoc, mul_eta, ← (incl A).flip, mul_assoc, ← map_mul,
        tangent_eta_incl, tangent_eta_incl]
  | nil a =>
    rw [map_mul (body A), body_eta, zero_mul, map_zero, zero_mul,
        add_zero, tangent_eta_incl]
    induction y using induction A with
    | add => simp [mul_add, *]
    | pure => rw [mul_assoc, ← map_mul, tangent_eta_incl, body_incl]
    | nil =>
      rw [map_mul (body A), body_eta, ← mul_assoc (eta A * _),
          mul_assoc (eta A), mul_eta, ← mul_assoc (eta A), eta_sq]
      simp

theorem shift_tangent : Shift (dual A).L A.L step (tangent A) := by
  refine shift_iff.mpr fun z x => ?_
  induction x using induction A with
  | add => simp [*, smul_add]
  | pure =>
    rw [tangent_incl, ← (regular_incl A).scale, tangent_incl, map_zero, smul_zero]
  | nil =>
    rw [tangent_eta_incl, (dual A).gra.scale_mul, scale_on (eta_degree A),
      ← (regular_incl A).scale, smul_mul_assoc, map_smul, tangent_eta_incl, smul_smul,
      ← character_add, add_neg_cancel, character_zero, one_smul]

theorem tangent_flip (x : dual A) :
    tangent A (flipSign (dual A).L x) = - flipSign A.L (tangent A x) := by
  unfold flipSign
  rw [shift_iff.mp (shift_tangent _), character_minus,
      sign_step, neg_one_smul, neg_neg]

variable {A}

/-- Even map and odd tangent along it. -/
structure OddDerivation (f : A ⟶ B) (d : A →ₗ[ℂ] B) : Prop where
  odd (x) : d (flipSign A.L x) = - flipSign B.L (d x)
  mul (x y : A) : d (x*y) = d x * f y + flipSign B.L (f x) * d y

def velocity (h : A ⟶ dual B) : A →ₗ[ℂ] B :=
  tangent B ∘ₗ h.lin

theorem vector (h : A ⟶ dual B) : OddDerivation (h ≫ body B) (velocity h) where
  odd x := by
    change tangent _ (h _) = _
    rw [h.flip, tangent_flip]; rfl
  mul x y := by
    change tangent _ (h _) = _
    rw [map_mul, tangent_mul]; rfl

namespace OddDerivation
variable {f : A ⟶ B} {d : A →ₗ[ℂ] B}

theorem unit (h : OddDerivation f d) : d 1 = 0 := by
  have e := h.mul 1 1
  unfold flipSign at e
  rwa [map_one f, B.gra.scale_unit, mul_one, one_mul, mul_one, left_eq_add] at e

private def sum (f : A ⟶ B) (d : A →ₗ[ℂ] B) : A →ₗ[ℂ] dual B :=
  (f ≫ incl B).lin + LinearMap.mul ℂ _ (eta B) ∘ₗ (incl B).lin ∘ₗ d

private theorem sum_apply (x : A) :
    sum f d x = incl B (f x) + eta B * incl B (d x) := rfl

private theorem body_sum (x : A) : body B (sum f d x) = f x := by
  simp [sum_apply, body_eta, body_incl]

private theorem tangent_sum (x : A) : tangent B (sum f d x) = d x := by
  simp [sum_apply, tangent_incl, tangent_eta_incl]

def lift (h : OddDerivation f d) : A ⟶ dual B where
  alg := AlgHom.ofLinearMap (sum f d)
    (by simp [sum_apply, h.unit])
    (fun x y => ext _
      (by simp [body_sum]) (by simp [tangent_sum, tangent_mul, body_sum, h.mul]))
  even x := by
    change sum f d _ = flipSign _ (sum f d _)
    exact ext _
      (by rw [body_sum, (body B).flip, body_sum, f.flip])
      (by rw [tangent_sum, tangent_flip, tangent_sum, h.odd])

theorem body_lift (h : OddDerivation f d) (x : A) :
    body B (h.lift x) = f x :=
  body_sum (f := f) (d := d) x

theorem tangent_lift (h : OddDerivation f d) (x : A) :
    tangent B (h.lift x) = d x :=
  tangent_sum (f := f) (d := d) x

end OddDerivation

private theorem vector_map (c : ℂ) (f : A ⟶ B) :
    OddDerivation (body A ≫ f) (c • (f.lin ∘ₗ tangent A)) where
  odd x := by
    simp [tangent_flip, f.flip]
  mul x y := by
    simp [tangent_mul, f.flip, smul_add]

/-- Extend an even map, sending η to cη. -/
def map (c : ℂ) (f : A ⟶ B) : dual A ⟶ dual B :=
  (vector_map c f).lift

variable (c : ℂ) (f : A ⟶ B)

theorem body_map (x : dual A) : body B (map c f x) = f (body A x) :=
  (vector_map c f).body_lift x

theorem tangent_map (x : dual A) : tangent B (map c f x) = c • f (tangent A x) :=
  (vector_map c f).tangent_lift x

theorem map_incl (a : A) : map c f (incl A a) = incl B (f a) :=
  ext _ (by simp [body_map, body_incl]) (by simp [tangent_map, tangent_incl])

theorem map_eta : map c f (eta A) = c • eta B :=
  ext _ (by simp [body_map, body_eta]) (by simp [tangent_map, tangent_eta])

end Dual
end Dual

attribute [scoped simp] Dual.body_incl Dual.body_eta
  Dual.tangent_incl Dual.tangent_eta_incl Dual.tangent_eta Dual.tangent_one
  Dual.OddDerivation.body_lift Dual.OddDerivation.tangent_lift
  Dual.body_map Dual.tangent_map Dual.map_incl Dual.map_eta

end SuperAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients
