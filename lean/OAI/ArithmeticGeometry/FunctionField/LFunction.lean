module

public import Mathlib.Analysis.Meromorphic.Order
public import OAI.ArithmeticGeometry.FunctionField.EtaleCohomology
public import OAI.ArithmeticGeometry.FunctionField.NeronTateHeight
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure


@[expose] public section
noncomputable section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
namespace OAI.ArithmeticGeometry.FunctionField

variable {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Reduction (ℓ : ℕ) (n : ℕ) :
    small (ZMod (ℓ^(n+1))) ⟶ small (ZMod (ℓ^n)) :=
  AddCommGrpCat.uliftFunctor.map (X := AddCommGrpCat.of (ZMod (ℓ^(n+1))))
    (Y := AddCommGrpCat.of (ZMod (ℓ^n))) (AddCommGrpCat.ofHom
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n))).toAddMonoidHom)

/-- Adic H¹ (untwisted). -/
structure AdicOne (ℓ : ℕ) [Fact ℓ.Prime] extends Adic ℓ 1 where
  iso (X : Scheme.{0}) (n : ℕ) :
    (Const X).obj (small (ZMod (ℓ^n))) ≅ F X n
  transition (X : Scheme.{0}) (n : ℕ) :
    (iso X (n+1)).hom ≫ lower X n = (Const X).map (Reduction ℓ n) ≫ (iso X n).hom
  canonical {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) :
    (invImage f).star.map (iso Y n).hom ≫ coeff f n =
    ((invImage f).constant _).hom ≫ (iso X n).hom

variable {B : Curve} [B.Generic] [B.Completions]

namespace Curve.Place

variable (v : B.Place)

abbrev closure := AlgebraicClosure v.K

abbrev G := v.closure ≃ₐ[v.K] v.closure

abbrev integers := integralClosure v.Ohat v.closure

/-- σ^* on the residue field is an inverse to raising to m
(we use m=1 or q_v). Written using the maximal ideal in the local ring. -/
def ResidueAction (m : ℕ) (σ : v.G) : Prop :=
  ∀ x : v.integers, ∃ y : v.integers, y.val = σ x.val ∧ ¬ IsUnit (y^m - x)

def Inertia (σ : v.G) := v.ResidueAction 1 σ

def Geometric (σ : v.G) := v.ResidueAction v.q σ

scoped instance : Algebra B.K v.K := v.localization.toAlgebra

/-- Algebraic closure of K in the chosen local algebraic closure. -/
abbrev bar : Type := ↥(algebraicClosure B.K v.closure)

def onBar (σ : v.G) : v.bar ≃ₐ[B.K] v.bar :=
  algebraicClosure.algEquivOfAlgEquiv (σ.restrictScalars B.K)

variable (A : AV B.K)

abbrev geom :=
  pullback A.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap B.K v.bar)))

/-- id × Spec σ -/
def semi (σ : v.G) : v.geom A ⟶ v.geom A :=
  pullback.map _ _ _ _ (𝟙 _)
    (Spec.map (CommRingCat.ofHom (v.onBar σ).toRingEquiv.toRingHom))
    (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext x
      exact congrArg Subtype.val ((v.onBar σ).commutes x).symm)

def act (T : AdicOne ℓ) (σ : v.G) : Module.End ℚ_[ℓ] (T.HQ (v.geom A)) :=
  T.pullQ (v.semi A σ)

/-- Inertia invariants on geometric H¹. -/
def invSpace (T : AdicOne ℓ) : Submodule ℚ_[ℓ] (T.HQ (v.geom A)) where
  carrier := {x | ∀ σ, v.Inertia σ → v.act A T σ x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' c _ hx σ h := by rw [map_smul, hx σ h]

structure Setup : Prop where
  isAlgClosure : IsAlgClosure B.K v.bar
  localRing : IsLocalRing v.integers
  frobenius : ∃ σ, v.Geometric σ

/-- Local polynomial in rational coefficients with shifted variable.
For geometric Frobenius Φ on inertia invariants, it is det(1 - t/q_v Φ). -/
structure LocalPolynomial (T : AdicOne ℓ) (P : Polynomial ℚ) : Prop where
  finite : Module.Finite ℚ_[ℓ] (T.HQ (v.geom A))
  determinant (σ : v.G) (hσ : v.Geometric σ) :
    ∃ hs : ∀ x ∈ v.invSpace A T, v.act A T σ x ∈ v.invSpace A T,
      ∀ t : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval t =
        LinearMap.det (1 - (t/(v.q : ℚ_[ℓ])) • (v.act A T σ).restrict hs)

end Curve.Place

abbrev AllPrimes := ∀ (ℓ : ℕ) [Fact ℓ.Prime], AdicOne ℓ

def LocalPolynomials (T : AllPrimes) (A : AV B.K) (P : B.Place → Polynomial ℚ) : Prop :=
  ∀ (v : B.Place) (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : B.K) ≠ 0 →
    v.LocalPolynomial A (T ℓ) (P v)

/-- Evaluate at q^{1-s}. -/
def atShift (q : ℕ) (P : Polynomial ℚ) (s : ℂ) : ℂ :=
  (P.map (algebraMap ℚ ℂ)).eval (Complex.exp ((1-s) * (Real.log q : ℂ)))

/-- L-function represented as a quotient. We only care about meromorphic
germs (values at zeros of the denominator are immaterial). -/
def L (B : Curve) (num den : Polynomial ℚ) (s : ℂ) : ℂ :=
  atShift B.q num s / atShift B.q den s

def Continuation (P : B.Place → Polynomial ℚ) (num den : Polynomial ℚ) : Prop :=
  den ≠ 0 ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    (∀ v, atShift v.q (P v) s ≠ 0) ∧
    atShift B.q den s ≠ 0 ∧
    L B num den s ≠ 0 ∧
    HasProd (fun v => (atShift v.q (P v) s)⁻¹) (L B num den s)

open Filter Topology

/-- Meromorphic, order r at 1 and leading coefficient c. -/
def Leading (f : ℂ → ℂ) (r : ℕ) (c : ℂ) : Prop :=
  Meromorphic f ∧
  meromorphicOrderAt f 1 = r ∧
  c ≠ 0 ∧ Tendsto (fun s => f s / (s-1)^r) (𝓝[≠] 1) (𝓝 c)

end OAI.ArithmeticGeometry.FunctionField
