module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Regularization
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover

/-!
# Polarization compatibility up to scalar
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
variable [DecidableEq I] {δ : CDer} {β : s.D → Mat s.n} {d : s.D} {e : C.T → Mat s.n}

lemma calm_B (B : HasHeckeForms V) (h : C.RegularizedAt δ β d) (hz : EtaleCoord z (C.p d)) :
    MatrixCompatible (z ∘ C.p) δ (fun q => -(β q)ᵀ) β (fun _ => s.B.Q) d := by
  obtain ⟨e,he⟩ := C.af B (C.p d)
  have w := isoD hz
  have k := h hz he
  have t : MatrixCompatible (z ∘ C.p) δ 0 (fun q => -(β q)ᵀ) (fun q => (C.mark e q)ᵀ) d := by
    simpa using! k.transpose w
  apply k.cancel_right w he.frame.mark_unit regAt_const
  refine ((t.minv w ((isUnit_transpose _).mpr he.frame.mark_unit)).matmul
    (calmMD hz he.gram δ) w).congr w ?_
  filter_upwards [ev_p he.eventually] with q hq
  rw [Function.comp_apply,← C.gram_mark,mul_assoc _ s.B.Q,
      ← mul_assoc,mat_inv_mul ((isUnit_transpose _).mpr hq.frame.mark_unit),one_mul]

lemma sym_const (B : HasHeckeForms V) (h : ∀ q, C.RegularizedAt δ β q) (d d') :
    (β d)ᵀ * s.B.Q + s.B.Q * β d = (β d')ᵀ * s.B.Q + s.B.Q * β d' := by
  classical
  have a : IsLocallyConstant (fun q => (ms δ (-(β q)ᵀ) (β q)).act s.B.Q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    obtain ⟨I,_,z,_,hz⟩ := C.snc (C.p q)
    exact fixed_of_calm (isoD hz.coord)
      ((ev_p hz.coord.eventually).mono fun _ hy => calm_B B (h _) hy)
  simpa only [ms_act,neg_mul,← sub_eq_add_neg,sub_sub,sub_right_inj]
    using a.apply_eq_of_preconnectedSpace d d'

lemma scalar (B : HasHeckeForms V) {A : Mat s.n} (h : ∀ g ∈ V.Γ, A * s.r g = s.r g * A) :
    ∃ c : ℂ, A = c • 1 := by
  have e : LinearMap.mulLeft ℂ A = LinearMap.mulRight ℂ A :=
    LinearMap.ext_on B.span (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)
  obtain ⟨c,hc⟩ := mem_range_scalar_of_commute_single (M := A)
    (fun i j _ => (DFunLike.congr_fun e (single i j 1)).symm)
  exact ⟨c,by rw [← hc,scalar_apply,smul_one_eq_diagonal]⟩

lemma scalarQ (B : HasHeckeForms V) {Q : Mat s.n}
    (h : ∀ g ∈ V.Γ, (s.r g)ᵀ * Q * s.r g = Q) :
    ∃ c : ℂ, Q = c • s.B.Q := by
  let A := s.B.Q⁻¹ * Q
  have e : s.B.Q * A = Q := mir s.B.isUnit _
  have k (g) (hg : g ∈ V.Γ) : A * s.r g = s.r g * A := by
    have u := ((isUnit_transpose _).mpr (s.runit g)).mul s.B.isUnit
    apply u.mul_right_inj.mp
    rw [← mul_assoc _ (s.r g),s.isom_rat (V.rat hg),
      ← mul_assoc,mul_assoc _ s.B.Q A,e,h _ hg]
  obtain ⟨c,hc⟩ := scalar B k
  exact ⟨c,by rw [← e,hc,Matrix.mul_smul,Matrix.mul_one]⟩

lemma sym_scalar (B : HasHeckeForms V) (h : ∀ q, C.RegularizedAt δ β q)
    (eqvt : ∀ g ∈ s.H, ∀ d, β (g • d) * s.r g = s.r g * β d) :
    ∃ c : ℂ, ∀ d, (β d)ᵀ * s.B.Q + s.B.Q * β d = c • s.B.Q := by
  have p : ∃ c : ℂ, (β s.o)ᵀ * s.B.Q + s.B.Q * β s.o = c • s.B.Q := by
    apply scalarQ B
    intro g hg
    conv => lhs; rw [sym_const B h s.o (g • s.o)]
    rw [mul_add,add_mul,← mul_assoc,← transpose_mul,eqvt g (V.rat hg),
        transpose_mul,mul_assoc _ _ s.B.Q,mul_assoc (β s.o)ᵀ,s.isom_rat (V.rat hg),
        ← mul_assoc _ s.B.Q (β (g • s.o)),mul_assoc _ (β (g • s.o)),eqvt g (V.rat hg),
        ← mul_assoc _ (s.r g),s.isom_rat (V.rat hg)]
  obtain ⟨c,hc⟩ := p
  exact ⟨c,fun d => (sym_const B h d s.o).trans hc⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
