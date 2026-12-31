module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Rep
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Geometric and small models of the rational cohomology

Calculus of linear intertwinings. Cohomology and its small-`Type` model
(`realization`), extended coefficients (`bar`, agreeing with
`rep` in characteristic zero); compatibility for traces including
a commuting endomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

section Linear

variable {R : Type*} [CommRing R]
  {V : Type*} {W : Type*} {T : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
  [Module R V] [Module R W] [Module R T]

/-- Similarity through the specified linear equivalence. -/
def Matches (e : V ≃ₗ[R] W) (a : Module.End R V) (b : Module.End R W) : Prop :=
  ∀ x, e (a x) = b (e x)

namespace Matches

variable {e : V ≃ₗ[R] W} {a a' : Module.End R V} {b b' : Module.End R W}
  {f : W ≃ₗ[R] T} {c : Module.End R T}

lemma trans (h : Matches e a b) (k : Matches f b c) : Matches (e.trans f) a c := by
  intro x
  exact (congrArg f (h x)).trans (k _)

lemma symm (h : Matches e a b) : Matches e.symm b a := by
  intro x
  apply e.injective
  rw [h, e.apply_symm_apply, e.apply_symm_apply]

lemma eq (h : Matches e a b) : e.toLinearMap ∘ₗ a = b ∘ₗ e.toLinearMap :=
  LinearMap.ext h

lemma base (h : Matches e a b) (A : Type*) [CommRing A] [Algebra R A] :
    Matches (e.baseChange R A _ _) (a.baseChange A) (b.baseChange A) := by
  have ht := congrArg (LinearMap.baseChange A) h.eq
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at ht
  exact LinearMap.congr_fun ht

lemma mul (h : Matches e a b) (k : Matches e a' b') :
    Matches e (a*a') (b*b') := by
  intro x
  exact (h (a' x)).trans (congrArg b (k x))

lemma pow (h : Matches e a b) (n : ℕ) : Matches e (a^n) (b^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact fun _ => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

lemma eq_conj (h : Matches e a b) : b = e.conj a := by
  ext x
  change b x = e (a (e.symm x))
  rw [h, e.apply_symm_apply]

lemma trace (h : Matches e a b) :
    LinearMap.trace _ _ a = LinearMap.trace _ _ b := by
  rw [h.eq_conj, LinearMap.trace_conj']

lemma charpoly [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]
    (h : Matches e a b) : a.charpoly = b.charpoly := by
  rw [h.eq_conj, LinearEquiv.charpoly_conj]

end Matches

end Linear

open CategoryTheory NumberTheory.Langlands.AG

variable [Cohomology]

namespace Cohomology

variable (l : ℕ) [Fact l.Prime] (i : ℕ)
variable {U V W : Space ℤ}

/-- Pullback on actual cohomology. -/
abbrev act (f : U ⟶ V) : space l i V →ₗ[ℚ_[l]] space l i U :=
  ((H l i).map f.op).hom

lemma act_comp (f : U ⟶ V) (g : V ⟶ W) :
    act l i (f ≫ g) = act l i f ∘ₗ act l i g := by
  unfold act
  rw [op_comp, Functor.map_comp]
  rfl

lemma act_pull [FiniteDimensional ℚ_[l] (space l i U)] (g : U ⟶ U) :
    Matches (iso l i U) (pull l i g) (act l i g) :=
  iso_pull l i g

end Cohomology

namespace Var

open NumberTheory.Langlands

open Cohomology (act space)

variable [FiniteDimensionality]

attribute [local instance] FiniteDimensionality.finite

variable {R : Type} [CommRing R] (X : Var R)
variable (l : ℕ) [Fact l.Prime] (i : ℕ)
variable (K : Type) [Field K] [Algebra R K] [IsAlgClosed K] [NeZero (l : K)]

def actual : X.realization l i K ≃ₗ[ℚ_[l]] space l i (X.fiber K) :=
  Cohomology.iso l i _

lemma actual_pull (g : End X.obj) :
    Matches (X.actual l i K) (pull l i K g).toLinearMap (act l i (fiberMap K g)) :=
  Cohomology.act_pull l i _

lemma actual_gal (σ : K ≃ₐ[R] K) :
    Matches (X.actual l i K) ((X.realization l i K).ρ σ) (act l i (X.galMap σ)) :=
  Cohomology.act_pull l i _

/-- Extended coefficients. -/
def bar : FRep (QpBar l) (K ≃ₐ[R] K) := (X.realization l i K).baseChange _

def barMap (g : End X.obj) : Module.End (QpBar l) (X.bar l i K) :=
  (pull l i K g).toLinearMap.baseChange _

def barActual :
    X.bar l i K ≃ₗ[QpBar l] TensorProduct ℚ_[l] (QpBar l) (space l i (X.fiber K)) :=
  (X.actual l i K).baseChange _ _ _ _

lemma barActual_map (g : End X.obj) :
    Matches (X.barActual l i K) (X.barMap l i K g)
      ((act l i (fiberMap K g)).baseChange (QpBar l)) :=
  (X.actual_pull l i K g).base _

lemma barActual_gal (σ : K ≃ₐ[R] K) :
    Matches (X.barActual l i K) ((X.bar l i K).ρ σ)
      ((act l i (X.galMap σ)).baseChange (QpBar l)) :=
  (X.actual_gal l i K σ).base _

/-- Twisted trace on the geometric cohomology. -/
def twistTrace (g : End X.obj) (σ : K ≃ₐ[R] K) : QpBar l :=
  LinearMap.trace _ _ (X.barMap l i K g * (X.bar l i K).ρ σ)

lemma twistTrace_eq (g : End X.obj) (σ : K ≃ₐ[R] K) :
    X.twistTrace l i K g σ =
      algebraMap ℚ_[l] (QpBar l)
        (LinearMap.trace _ _ (act l i (fiberMap K g ≫ X.galMap σ))) := by
  rw [← LinearMap.trace_baseChange, Cohomology.act_comp, LinearMap.baseChange_comp]
  exact ((X.barActual_map l i K g).mul (X.barActual_gal l i K σ)).trace

end Var

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
