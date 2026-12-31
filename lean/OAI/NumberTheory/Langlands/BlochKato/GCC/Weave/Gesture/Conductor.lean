module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Timbre
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Impulse
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Exponential

/-!
# Implementers along an adjoint action
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  {T : SubTor G} {C : T.Chamber}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open LieAlg (Ad)
open NormedSpace

namespace Gesture
variable (d : Gesture G V)

def Conducts (g : G) (r : V ≃ₗ[ℂ] V) : Prop :=
  ∀ x v, r (d x v) = d (Ad g x) (r v)

theorem conducts_one : d.Conducts 1 1 := by
  intro x v; rw [LieAlg.Ad_one]; rfl

variable {d} {g h : G} {r s : V ≃ₗ[ℂ] V}

theorem Conducts.mul (hr : d.Conducts g r) (hs : d.Conducts h s) :
    d.Conducts (g*h) (r*s) := by
  intro x v
  change r (s _) = _
  rw [hs,hr,LieAlg.Ad_mul]
  rfl

omit [IsMatrixLie G] in
theorem scalar (sch : Schur d) (hr : d.Conducts g r) (hs : d.Conducts g s) :
    ∃ c : ℂ, ∀ v, r v = c • s v := by
  have k : ∀ x v, (s.symm*r) (d x v) = d x ((s.symm*r) v) := by
    intro x v
    apply s.injective
    rw [hs]
    simpa using hr x v
  obtain ⟨c,hc⟩ := sch (s.symm*r).toLinearMap k
  refine ⟨c,fun v => ?_⟩
  have : s.symm (r v) = c • v := LinearMap.congr_fun hc v
  simpa using congrArg s this

omit [IsMatrixLie G] in
theorem unique_conj (sch : Schur d) (hr : d.Conducts g r) (hs : d.Conducts g s) :
    r.conjAlgEquiv ℂ = s.conjAlgEquiv ℂ := by
  obtain ⟨c,hc⟩ := scalar sch hr hs
  refine AlgEquiv.ext fun f => LinearMap.ext fun v => ?_
  obtain ⟨w,rfl⟩ := r.surjective v
  change r (f (r.symm _)) = s (f (s.symm _))
  rw [LinearEquiv.symm_apply_apply,hc,hc w,map_smul,LinearEquiv.symm_apply_apply,map_smul,map_smul]

omit [IsMatrixLie G] in
theorem Conducts.congr (hr : d.Conducts g r)
    (eq : s.conjAlgEquiv ℂ = r.conjAlgEquiv ℂ) : d.Conducts g s := by
  intro x v
  have h : s (d x (s.symm (s v))) = r (d x (r.symm (s v))) :=
    congrArg (fun e : Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V =>
      e (d x).toLinearMap (s v)) eq
  rwa [LinearEquiv.symm_apply_apply,hr,LinearEquiv.apply_symm_apply] at h

variable [FiniteDimensional ℂ V]

def play (d : Gesture G V) (x : LieAlg G) : V ≃ₗ[ℂ] V where
  toLinearMap := (exp (d x)).toLinearMap
  invFun v := exp (-d x) v
  left_inv v := by
    let := FiniteDimensional.complete ℂ V
    change (exp (-d x) * exp (d x)) v = _
    rw [show exp (-d x) * exp (d x) = 1 by simpa using exp_mul_neg (-d x)]
    rfl
  right_inv v := by
    let := FiniteDimensional.complete ℂ V
    change (exp (d x) * exp (-d x)) v = _
    rw [exp_mul_neg]
    rfl

theorem play_conducts (d : Gesture G V) (x : LieAlg G) :
    d.Conducts (LieAlg.exp x) (d.play x) := by
  let := FiniteDimensional.complete ℂ V
  intro y v
  exact congrArg (fun A : V →L[ℂ] V => A v) (exp_covariant d x y)

omit [IsMatrixLie G] in
theorem Conducts.play (hr : d.Conducts g r) (x : LieAlg G) (v) :
    r (d.play x v) = d.play (Ad g x) (r v) :=
  exp_intertwine r.toLinearMap _ _ (hr x) v

end Gesture
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
