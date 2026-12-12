module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.EquivariantDerivationAct
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleForm
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineAlg

/-!
# Growth of gusts in FlagLine marking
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
variable {δ : CDer} {β : s.D → Mat s.n} {d : s.D} {e : C.T → Mat s.n}

namespace EquivariantDerivation
variable (W : C.EquivariantDerivation δ) (L : FlagLine s)

/-- FourierGates in FlagLine marking. -/
def lineDeriv (z : C.T → I → ℂ) :=
  coefficientDeriv (z ∘ C.p) (W.rays L)

lemma beaming (hz : C.Chart z b x) (he : C.AF e x)
    {v : C.T → ℂ} (hv : MorphAt (fun y => v y • L.ray (e y)) x) :
    Soft (C.above x) s.radius (W.lineDeriv L z (C.beam L v)) ∧
    ∀ᶠ d in C.above x, HolAt (W.lineDeriv L z (C.beam L v)) d := by
  classical
  obtain ⟨K,hK,h⟩ := W.coefficient hz he
  have eq : matrixDeriv (z ∘ C.p) δ (L.lie ∘ W.β) 0 (L.R ∘ C.mark e) =ᶠ[C.above x]
      fun d => L.R (C.mark e d) * L.lie (K (C.p d)) := by
    filter_upwards [he.frame.boundaryFrame.hol,(C.tendsto_above x).eventually hz.sncChart.eventually,h]
      with d hd iz t
    rw [L.coefficientDeriv iz.isoD hd,← L.dright,← t]
    rfl
  have a := he.frame.boundaryFrame.hol.mono fun d hd => (L.hol _).comp hd
  obtain ⟨u,hu,k⟩ := coefficientDeriv_coeff hz.coord a ⟨_,hK.lit_clm L.lie,eq⟩
    ⟨_,hv,he.frame.beam L v⟩
  refine ⟨((he.frame.boundaryFrame.soft.lamp L).mulVec
    (.of_tendsto (hu.continuousAt.tendsto.comp (C.tendsto_above x)))).congr k.symm,?_⟩
  filter_upwards [a,(C.tendsto_above x).eventually hu.eventually,above_eventually k.symm]
    with d hd t p
  exact (hd.lit_mulVec (t.comp (C.holIsoAt d).holAt)).congr p

variable {L}

lemma coefficientDeriv_form (hz : C.Chart z b x) {f} (hf : L.Form V.Γ f) :
    Soft (C.above x) s.radius (W.lineDeriv L z f) ∧
    ∀ᶠ d in C.above x, HolAt (W.lineDeriv L z f) d := by
  obtain ⟨_,he⟩ := C.af W.bright x
  rw [← C.beam_extendSection hf]
  exact W.beaming L hz he (he.lamp (C.hl_extendSection hf))

lemma hol_form (hz : EtaleCoord z (C.p d)) {f} (hf : L.Form V.Γ f) :
    HolAt (W.lineDeriv L z f) d :=
  C.self_above (W.coefficientDeriv_form (chart_empty hz) hf).2

variable (L)

/-- A torch: holomorphic generator with good bounds. -/
lemma torch (hz : C.Chart z b x) :
    ∃ f : s.D → L.m → ℂ,
      (∀ d, f d ∈ L.line d) ∧
      Soft (C.above x) s.radius (fun d => ‖f d‖⁻¹) ∧
      Soft (C.above x) s.radius (W.lineDeriv L z f) ∧
      ∀ᶠ d in C.above x, f d ≠ 0 ∧ HolAt f d ∧ HolAt (W.lineDeriv L z f) d := by
  obtain ⟨e,he⟩ := C.af W.bright x
  obtain ⟨v,n,hv⟩ := he.light L
  obtain ⟨bnd,g⟩ := W.beaming L hz he hv
  have hl := he.frame.hl hv.holAt
  have t := C.tendsto_above x
  have ev := t.eventually (hl.eventually_ne n)
  refine ⟨_,C.beam_mem L v,?_,bnd,?_⟩
  · have p := (hv.holAt.continuousAt.norm.inv₀
      (norm_ne_zero_iff.mpr (smul_ne_zero n (L.ray_ne he.unit)))).tendsto.comp t
    apply ((he.frame.boundaryFrame.soft_inv.lamp L).norm.mul (.of_tendsto p)).of_le
    filter_upwards [ev,t.eventually he.frame.eventually] with d hd te
    rw [Real.norm_of_nonneg (by positivity),Function.comp_apply,Pi.inv_apply,← div_eq_mul_inv,
      le_div_iff₀ (norm_pos_iff.mpr (smul_ne_zero hd (L.ray_ne te.unit))),
      inv_mul_le_iff₀ (norm_pos_iff.mpr (mt (C.beam_zero_iff L v d).mp hd)),
      ← C.beam_inv,mul_comm ‖C.beam L v d‖]
    exact linfty_opNorm_mulVec _ _
  · filter_upwards [ev,t.eventually hl.eventually,g] with d hd h k
    exact ⟨mt (C.beam_zero_iff ..).mp hd,h.hol,k⟩

end EquivariantDerivation
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
