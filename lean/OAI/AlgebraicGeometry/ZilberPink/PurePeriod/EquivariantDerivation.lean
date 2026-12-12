module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Regularization
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularizationHecke
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularizationPairing
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Compactify
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Rigidity

/-!
# Equivariant regularization of wild derivatives

Via infinitesimal trace rigidity.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I] {δ : CDer} {β : s.D → Mat s.n} {e : C.T → Mat s.n}

/-- Equivariant regularization. -/
structure EquivariantDerivation (C : SNCModel V) (δ : CDer) where
  bright : HasHeckeForms V
  β : s.D → Mat s.n
  regularizedAt (d) : C.RegularizedAt δ β d
  eqvt (g) : g ∈ s.H → ∀ d, β (g • d) * s.r g = s.r g * β d
  skew (d) : (β d)ᵀ * s.B.Q + s.B.Q * β d = 0

private lemma adjust (B : HasHeckeForms V) (h : ∀ d, C.RegularizedAt δ β d) :
    ∃ X : Mat s.n, ∀ g ∈ s.H, ∀ d, (β (g • d) - X) * s.r g = s.r g * (β d - X) := by
  let E (g : s.G) d := β (g • d) * s.r g - s.r g * β d
  let F (g : s.H) := E g s.o * s.r (g.val⁻¹)
  have eq (g : s.H) (d) : F g * s.r g = E g d := by
    obtain ⟨H⟩ := B.hecke g g.property
    obtain ⟨r⟩ := C.knot H
    unfold F
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    exact r.independent B h _ _
  have coc (g k : s.H) : F (g*k) = F g + s.r g * F k * s.r (g.val⁻¹) := by
    apply (s.runit (g*k : s.H)).mul_left_inj.mp
    rw [eq (g*k) s.o,add_mul,mul_assoc (s.r g * F k),← map_mul,Subgroup.coe_mul,
      inv_mul_cancel_left,map_mul,← mul_assoc,eq g (k.val • s.o),
      mul_assoc (s.r g) (F k),eq k s.o]
    simp only [E,map_mul,mul_smul,sub_mul,mul_sub,mul_assoc]
    abel
  have tr : ∃ g : s.H, ∀ᶠ k in 𝓝 g, trace (F k * s.r k) = 0 := by
    obtain ⟨g,hg⟩ := s.elliptic
    refine ⟨g,hg.mono ?_⟩
    rintro k ⟨q,hq⟩
    rw [eq k q]
    unfold E
    rw [hq,trace_sub,trace_mul_comm,sub_self]
  obtain ⟨X,hX⟩ := Jacobi.Trace.rigid _ _ (connectedComponent 1) _ _ F
    mem_connectedComponent isPreconnected_connectedComponent s.dense s.powers
    s.continuous s.span coc tr
  refine ⟨X, fun g hg d => ?_⟩
  have p := eq ⟨g,hg⟩ d
  rw [hX,sub_mul,mul_assoc (s.r _ * X),← map_mul,inv_mul_cancel,map_one,mul_one] at p
  change X * s.r g - s.r g * X = β (g • d) * s.r g - s.r g * β d at p
  rw [sub_mul,mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mpr p.symm

lemma vane (C : SNCModel V) (B : HasHeckeForms V) (δ : CDer) : Nonempty (C.EquivariantDerivation δ) := by
  obtain ⟨f,h⟩ := C.exists_regularizedAt B δ
  obtain ⟨X,p⟩ := adjust B h
  let β d := f d - X
  have hb (d) : C.RegularizedAt δ β d := RegularizedAt.shift (h d) (-X) (.of_forall fun _ => sub_eq_add_neg ..)
  obtain ⟨c,hc⟩ := sym_scalar B hb p
  refine ⟨B,fun d => β d - (c/2) • 1, fun d =>
    RegularizedAt.shift (hb d) _ (.of_forall fun _ => sub_eq_add_neg ..),?_,?_⟩
  · intro g hg d
    rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,p g hg d]
  · intro d
    rw [transpose_sub,transpose_smul,transpose_one,sub_mul,mul_sub,
        Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,sub_add_sub_comm,hc,
        ← add_smul,add_halves,sub_self]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
