module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectionGerms
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Lower
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ResidueKernel
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LowerPropagation

/-!
# Evaluation of regular sections

The evaluation image is stable by residues. If it were proper,
extract a nonzero annihilator invariant under all residues.
Apply scalar propagation to observations via this annihilator.
But this would annihilate even our nonzero seed section on an open,
in the interior, by a nonzero covector constant in marking —
contradicting irreducibility.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

private def evalSpace (U : Set C.T) (e : C.T → Mat s.n) (x : C.T) :
    Submodule ℂ (s.n → ℂ) where
  carrier := {t | ∃ v, (∀ y ∈ U, C.AV v y) ∧ rel e v x = t}
  zero_mem' := ⟨_,fun _ _ => .zero,mulVec_zero _⟩
  add_mem' := by
    rintro _ _ ⟨_,hv,rfl⟩ ⟨_,hw,rfl⟩
    exact ⟨_, fun _ h => (hv _ h).add (hw _ h), mulVec_add ..⟩
  smul_mem' := by
    rintro c _ ⟨_,hv,rfl⟩
    exact ⟨_, fun _ h => (hv _ h).const_smul c, mulVec_smul ..⟩

variable {I : Type} [Fintype I] [DecidableEq I] {z : C.T → I → ℂ} {b : Finset I}
    {e : C.T → Mat s.n} {N : I → Mat s.n}

private lemma proper_eval {U : Set C.T} (D : C.Del z b e N x)
    (hx : U ∈ 𝓝 x) (hz : ∀ y ∈ U, C.Chart z b y) (hb : ∀ i ∈ b, z x i = 0)
    (h : evalSpace U e x ≠ ⊤) :
    ∃ (ℓ : (s.n → ℂ) →L[ℂ] ℂ) (p : s.D), ℓ ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, C.p q ∈ U ∧
        ∀ v, (∀ y ∈ U, C.AV v y) → ℓ (C.markSection v q) = 0 := by
  let P v := ∀ y ∈ U, C.AV v y
  have nop i v (hv : P v) : P (C.nab z b i v) :=
    fun y hy => (hv y hy).nab (hz y hy) i
  have st i : ∀ t ∈ evalSpace U e x, N i *ᵥ t ∈ evalSpace U e x := by
    by_cases hi : i ∈ b
    · rintro _ ⟨v,hv,rfl⟩
      refine ⟨_,nop i v hv,?_⟩
      rw [(D.spec (hv _ (mem_of_mem_nhds hx)).hv i).2,
        wheel,spoke,ite_eq_left hi,hb i hi,zero_smul,add_zero]
    · intro t _
      rw [D.zero i hi,zero_mulVec]
      exact Submodule.zero_mem _
  obtain ⟨ℓ,ne,van,fix⟩ := fixedRow D.nil D.comm st h
  have step : ∀ᶠ y in 𝓝 x, ∀ v, P v → ℓ (rel e v y) = 0 := by
    refine propagate D.sncChart.iso b _ (C.lower z b) (Fintype.card s.n)
      nop (fun i v hv y hy => (hv y hy).lower (hz y hy) i) ?_
      (fun v hv => van _ ⟨_,hv,rfl⟩)
    filter_upwards [hx,D.eventually] with y hy Dy v hv
    have hv' := (hv y hy).hv
    have hr : HolAt (rel e v) y := hv' Dy.frame
    refine ⟨hr.lit_clm ℓ, fun i => ⟨?_,?_⟩⟩
    · rw [(Dy.spec hv' i).2,map_add,fix,zero_add,wheel_clm Dy.sncChart.iso hr ℓ]
    · rw [← smul_eq_mul, ← map_smul,rel, ← mulVec_smul,(hv'.lower Dy.sncChart i).2]
  obtain ⟨p,hp⟩ := ((C.tendsto_above x).eventually
    ((D.eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ U from hx)).and step).eventually_nhds).exists
  have Dp := hp.self_of_nhds.1.1
  refine ⟨_,p,pullRow_ne ne (mat_inv_unit (C.self_above Dp.frame.boundaryFrame.unit)),?_⟩
  filter_upwards [C.continuous.continuousAt.eventually hp,Dp.flatRow fix] with q hq eq
  refine ⟨hq.1.2,fun v hv => ?_⟩
  rw [← eq]
  change ℓ (_ *ᵥ _) = _
  rw [C.inv_mark_markSection]
  exact hq.2 v hv

lemma eval_all {d v} (B : HasHeckeForms V) (hv : v ∈ C.VO d) (hn : v ≠ 0) (x : C.T) (t) :
    ∃ w, C.AV w x ∧ w x = t := by
  classical
  obtain ⟨i,hi⟩ := C.projModel.some x
  obtain ⟨J,inst,z,b₀,h⟩ := C.snc x
  obtain ⟨b,hz,hb⟩ := h.through
  obtain ⟨e,N,D⟩ := hz.sncChart.exists_del
  let U := {y | C.Chart z b y ∧ C.projModel.v y i ≠ 0}
  have hx : U ∈ 𝓝 x := (hz.eventually.filter_mono nhds_le_znhds).and (C.projModel.open_v hi)
  have top : evalSpace U e x = ⊤ := by
    by_contra h
    obtain ⟨ℓ,p,hℓ,eq⟩ := proper_eval D hx (fun _ h => h.1) hb h
    apply hn
    refine vo_visibility (p := p) B hv hℓ ?_
    filter_upwards [eq] with q hq
    have e := hq.2 (C.strip d i v) (fun _ h => av_strip hv h.2)
    simpa [C.markSection_strip,hq.1.2] using e
  obtain ⟨w,hw,eq⟩ : (e x)⁻¹ *ᵥ t ∈ evalSpace U e x := by rw [top]; trivial
  exact ⟨w,hw x ⟨hz,hi⟩,mulVec_injective_iff_isUnit.mpr (mat_inv_unit D.frame.unit) eq⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
