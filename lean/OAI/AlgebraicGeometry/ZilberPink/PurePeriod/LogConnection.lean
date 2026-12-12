module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleSections
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeMatrix

/-!
# Logarithmic connection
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
variable [DecidableEq I] {e : C.T → Mat s.n} {N : I → Mat s.n} {v : C.T → s.n → ℂ}

omit [DecidableEq I] [Fintype I] in
lemma SNCChart.isoD {d} (h : C.SNCChart z b (C.p d)) : HolIsoAt (z ∘ C.p) d :=
  h.iso.comp (C.holIsoAt d)

omit [Fintype I] in
lemma SNCChart.spoke_ne (h : C.SNCChart z b x) (hx : x ∈ range C.u) (i) :
    spoke b i (z x) ≠ 0 := by
  unfold spoke
  split_ifs with hi
  · exact h.base.self_of_nhds.mp hx i hi
  · exact one_ne_zero

/-- Deligne frame. -/
structure Del (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I)
    (e : C.T → Mat s.n) (N : I → Mat s.n) (x : C.T) : Prop extends
    C.ConstantLog z b (C.mark e) N x where
  sncChart : C.SNCChart z b x
  frame : C.Frame e x

lemma SNCChart.exists_del (h : C.SNCChart z b x) : ∃ e N, C.Del z b e N x := by
  obtain ⟨e,N,he,hN⟩ := h.del
  refine ⟨_,N,⟨hN.nil,hN.comm,hN.zero,?_⟩,h,he.frame⟩
  filter_upwards [above_eventually he.mark_frameChange,hN.wheel_eq,
    (C.tendsto_above x).eventually h.eventually] with d hd eq hz i
  rw [wheel_congr hz.isoD hd,eq,hd.self_of_nhds]

/-- Covariant derivative along a log coordinate vector. -/
def nab (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I) (i : I)
    (v : C.T → s.n → ℂ) : C.T → s.n → ℂ :=
  C.sew (wheel (z ∘ C.p) b i (C.markSection v))

abbrev rel (e : C.T → Mat s.n) (v : C.T → s.n → ℂ) (x : C.T) :=
  (e x)⁻¹ *ᵥ v x

namespace Del

lemma eventually (h : C.Del z b e N x) :
    ∀ᶠ y in 𝓝 x, C.Del z b e N y := by
  filter_upwards [C.eventually_eventually h.wheel_eq,h.sncChart.eventually,h.frame.eventually]
    with y a g f
  exact ⟨⟨h.nil,h.comm,h.zero,a⟩,g,f⟩

lemma interior {d} (h : C.Del z b e N (C.p d)) (hv : C.HV v (C.p d)) (i) :
    wheel (z ∘ C.p) b i (C.markSection v) d =
    C.mark e d *ᵥ (N i *ᵥ rel e v (C.p d) + wheel z b i (rel e v) (C.p d)) := by
  have eq : C.markSection v =ᶠ[𝓝 d] (fun a => C.mark e a *ᵥ (rel e v ∘ C.p) a) := by
    filter_upwards [C.continuous.continuousAt.eventually h.frame.eventually] with a ha
    rw [mark,markSection,← mulVec_mulVec,Function.comp_apply,rel,miv ha.unit]
  have hol : HolAt (rel e v ∘ C.p) d := (hv h.frame).comp (C.holIsoAt d).holAt
  rw [wheel_congr h.sncChart.isoD eq, wheel_mulVec h.sncChart.isoD
    (C.self_above h.frame.boundaryFrame.hol) hol, C.self_above h.wheel_eq,
    wheel_pull (C.holIsoAt d) h.sncChart.iso, mulVec_add, mulVec_mulVec, Function.comp_apply]

lemma spec (h : C.Del z b e N x) (hv : C.HV v x) (i) :
    C.HV (C.nab z b i v) x ∧
    rel e (C.nab z b i v) x =
      N i *ᵥ rel e v x + wheel z b i (rel e v) x := by
  let f y := N i *ᵥ rel e v y + wheel z b i (rel e v) y
  have hf : HolAt f x := (regAt_const.lit_mulVec (hv h.frame)).add
    (wheel_hol h.sncChart.iso (hv h.frame) b i)
  have eq : C.nab z b i v =ᶠ[𝓝 x] fun y => e y *ᵥ f y :=
    h.frame.sew_eq hf (((C.tendsto_above x).eventually (h.eventually.and hv.eventually)).mono
      fun _ hy => hy.1.interior hy.2 i)
  refine ⟨(h.frame.mulVec hf).congr eq.symm, ?_⟩
  rw [rel, eq.self_of_nhds, imv h.frame.unit]

end Del

lemma HV.nab (hv : C.HV v x) (h : C.SNCChart z b x) (i) : C.HV (C.nab z b i v) x :=
  let ⟨_,_,D⟩ := h.exists_del
  (D.spec hv i).1

lemma markSection_nab {d} (h : C.SNCChart z b (C.p d)) (hv : C.HV v (C.p d)) (i) :
    C.markSection (C.nab z b i v) d = wheel (z ∘ C.p) b i (C.markSection v) d := by
  obtain ⟨_,_,D⟩ := h.exists_del
  rw [D.interior hv, ← (D.spec hv i).2, markSection, mark, ← mulVec_mulVec, rel,
    miv D.frame.unit]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
