module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.EquivariantDerivationGrowth
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.CoefficientDerivationVec
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover

/-!
# Gusts of sections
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

section

variable {n : Type} [Fintype n] {a : s.D → Matrix n n ℂ} {u : s.D → n → ℂ}

omit [DecidableEq I] in
lemma coefficientDeriv_coeff (hz : EtaleCoord z x) {E : s.D → Matrix n n ℂ}
    (he : ∀ᶠ d in C.above x, HolAt E d)
    (h : ∃ K, HolAt K x ∧ matrixDeriv (z ∘ C.p) δ a 0 E =ᶠ[C.above x]
      fun d => E d * K (C.p d))
    (hu : ∃ v, MorphAt v x ∧ u =ᶠ[C.above x] fun d => E d *ᵥ v (C.p d)) :
    ∃ v, HolAt v x ∧ vectorDeriv (z ∘ C.p) δ a u =ᶠ[C.above x]
      fun d => E d *ᵥ v (C.p d) := by
  classical
  obtain ⟨K,hK,eq⟩ := h
  obtain ⟨v,hv,p⟩ := hu
  refine ⟨fun y => K y *ᵥ v y + vectorDeriv z δ 0 v y, (hK.lit_mulVec hv.holAt).add
    (DerivationCompatible.of_apply hz.holIsoAt (fun i => calm_reg hz (hv.apply i) δ)).good,?_⟩
  filter_upwards [he,eq,above_eventually p,(C.tendsto_above x).eventually
    (hz.holIsoAt.eventually.and hv.holAt.eventually)] with d e k pv q
  have w := q.1.comp (C.holIsoAt d)
  have j : vectorDeriv (z ∘ C.p) δ 0 (v ∘ C.p) d = vectorDeriv z δ 0 v (C.p d) :=
    coefficientDeriv_pull (C.holIsoAt d) q.1 (vecS δ (0 : C.T → Matrix n n ℂ)) v
  refine (coefficientDeriv_congr w pv _).trans
    ((coefficientDeriv_mulVec w e (q.2.comp (C.holIsoAt d).holAt) δ a 0).trans ?_)
  rw [k,j,mulVec_add,mulVec_mulVec,Function.comp_apply]

end

namespace EquivariantDerivation

variable (W : C.EquivariantDerivation δ) {v : C.T → s.n → ℂ}

lemma calm_markSection (hz : EtaleCoord z (C.p d)) (hv : C.AV v (C.p d)) :
    VectorCompatible (z ∘ C.p) δ W.β (C.markSection v) d := by
  obtain ⟨e,he⟩ := C.af W.bright (C.p d)
  let f (y) : Matrix s.n Unit ℂ := .of fun i _ => ((e y)⁻¹ *ᵥ v y) i
  have hf : MorphAt f (C.p d) := morphAt_matrix_iff.mpr fun i _ => (he.coord hv).apply i
  have w := isoD hz
  refine (((W.regularizedAt d hz he).matmul (calmMD hz hf δ) w).col w ()).congr w ?_
  filter_upwards [ev_p he.eventually] with q hq
  change C.mark e q *ᵥ (e (C.p q))⁻¹ *ᵥ v (C.p q) = _
  rw [mark,← mulVec_mulVec,miv hq.unit,markSection]

omit [DecidableEq I] in
lemma sails (hz : C.Chart z b x) (hv : C.AV v x) :
    ∃ t, C.HV t x ∧ vectorDeriv (z ∘ C.p) δ W.β (C.markSection v) =ᶠ[C.above x] C.markSection t := by
  classical
  obtain ⟨e,he⟩ := C.af W.bright x
  obtain ⟨w,hw,eq⟩ := coefficientDeriv_coeff (u := C.markSection v) hz.coord he.frame.boundaryFrame.hol
    (W.coefficient hz he) ⟨_,he.coord hv,
      ((C.tendsto_above x).eventually he.frame.eventually).mono fun d p => by
        dsimp only
        rw [mark,← mulVec_mulVec,miv p.unit,markSection]⟩
  exact ⟨_,he.frame.mulVec hw,eq.mono fun _ p => by rw [p]; dsimp only; rw [mark,markSection,mulVec_mulVec]⟩

end EquivariantDerivation
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
