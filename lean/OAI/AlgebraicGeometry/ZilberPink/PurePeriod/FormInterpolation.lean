module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationOnLine
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagCoordinatesGrowth

/-!
# Interpolation on Forms

Define Δ on Forms by interpolation on all points where
the wild derivation preserves the line (including CM).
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

/-- Where the wild derivation preserves the line. -/
def steady : Set s.D :=
  {d | ∀ v ∈ L.line d, (W.rays L d).act v ∈ L.line d}

lemma cm_steady : s.cm ⊆ W.steady L :=
  fun _ hd _ hv => W.act_line L hd hv

lemma dense_steady : Dense (W.steady L) :=
  s.dense_cm.mono (W.cm_steady L)

def delta (q : s.D → L.m → ℂ) (d) :=
  limUnder (𝓝[W.steady L] d) (fun y => (W.rays L y).act (q y))

include W in
lemma lens (d) : ∃ τ, L.Lens τ d := by
  obtain ⟨_,_,_,_,hz⟩ := C.snc (C.p d)
  obtain ⟨_,hm,-,-,h⟩ := W.torch L hz
  obtain ⟨n,f,-⟩ := C.self_above h
  exact FlagLine.lens_of_generator hz.sncChart.isoD f n hm

variable {L} {q : s.D → L.m → ℂ}

private lemma local_formula (hq : L.Form V.Γ q)
    (hz : EtaleCoord z (C.p d))
    {f : s.D → L.m → ℂ} (hm : ∀ y, f y ∈ L.line y)
    (hf : f d ≠ 0 ∧ HolAt f d ∧ HolAt (W.lineDeriv L z f) d)
    {τ} (hτ : L.Lens τ d) :
    W.delta L q d = W.lineDeriv L z q d -
        fderiv ℂ (q ∘ τ) (f d) (W.lineDeriv L z f d) ∧
    HolAt (W.delta L q) d ∧
    (d ∈ W.steady L → W.delta L q d = (W.rays L d).act (q d)) := by
  let k y := W.lineDeriv L z q y - fderiv ℂ (q ∘ τ) (f y) (W.lineDeriv L z f y)
  have a : HolAt k d := (W.hol_form hz hq).sub
    (hτ.hol_readout hf.2.1 (hm _) hf.1 (hq.hol _) hf.2.2)
  have ev : ∀ᶠ y in 𝓝 d, y ∈ W.steady L → k y = (W.rays L y).act (q y) := by
    filter_upwards [hτ.eventually,(chart_empty hz).sncChart.isoD.eventually,
      hf.2.1.eventually,hf.2.1.continuousAt.eventually_ne hf.1] with y hy iso h n m
    have p := hy.predict iso h hm n (m _ (hm y)) (hq.hol y)
    dsimp only [k,lineDeriv]
    rw [coefficientDeriv,p,sub_neg_eq_add,add_sub_cancel_right]
  have eq : k =ᶠ[𝓝 d] W.delta L q := by
    filter_upwards [a.eventually,ev.eventually_nhds] with y hy e
    symm
    have := mem_closure_iff_nhdsWithin_neBot.mp (W.dense_steady L y)
    exact (hy.continuousAt.continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_iff.mpr e)).limUnder_eq
  rw [← eq.self_of_nhds]
  exact ⟨rfl,a.congr eq,ev.self_of_nhds⟩

private lemma delta_props (hq : L.Form V.Γ q) (d) :
    HolAt (W.delta L q) d ∧
    (d ∈ W.steady L → W.delta L q d = (W.rays L d).act (q d)) := by
  obtain ⟨_,_,_,_,hz⟩ := C.snc (C.p d)
  obtain ⟨_,hm,-,-,h⟩ := W.torch L hz
  obtain ⟨_,ht⟩ := W.lens L d
  exact (W.local_formula hq hz.coord hm (C.self_above h) ht).2

lemma delta_eq (hq : L.Form V.Γ q) (hd : d ∈ W.steady L) :
    W.delta L q d = (W.rays L d).act (q d) :=
  (W.delta_props hq d).2 hd

lemma delta_cm (hq : L.Form V.Γ q) (hd : d ∈ s.cm) :
    W.delta L q d = (W.rays L d).act (q d) :=
  W.delta_eq hq (W.cm_steady L hd)

private lemma delta_soft (hq : L.Form V.Γ q) (x : C.T) :
    Soft (C.above x) s.radius (W.delta L q) := by
  obtain ⟨_,_,z,_,hz⟩ := C.snc x
  obtain ⟨_,hm,b,k,h⟩ := W.torch L hz
  obtain ⟨_,ht⟩ := W.lens L s.o
  obtain ⟨_,e,r⟩ := ht.estimate hq.hol hq.moderate
    (h.mono fun d hd => ⟨hm d,hd.1⟩) b k
  refine ((W.coefficientDeriv_form hz hq).1.sub r).congr ?_
  filter_upwards [h,e,(C.tendsto_above x).eventually
    (hz.coord.eventually.filter_mono nhds_le_znhds)] with d hd a t
  exact (W.local_formula hq t hm hd a).1.symm

end EquivariantDerivation
end SNCModel

lemma PureDomain.eq_cm {E : Type*} [TopologicalSpace E] [T2Space E]
    (s : PureDomain) {d} {f g : s.D → E}
    (hf : ContinuousAt f d) (hg : ContinuousAt g d)
    (h : ∀ᶠ y in 𝓝 d, y ∈ s.cm → f y = g y) : f d = g d := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (s.dense_cm d)
  exact tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt
    (eventually_nhdsWithin_iff.mpr h)

namespace SNCModel.EquivariantDerivation
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {δ : CDer} (W : C.EquivariantDerivation δ)
    {L : FlagLine s} {q : s.D → L.m → ℂ}

lemma delta_form (hq : L.Form V.Γ q) : L.Form V.Γ (W.delta L q) where
  mem d := by
    obtain ⟨_,_,_,_,hz⟩ := C.snc (C.p d)
    obtain ⟨f,hm,-,-,h⟩ := W.torch L hz
    obtain ⟨n,hf,-⟩ := C.self_above h
    obtain ⟨i,hi⟩ : ∃ i, f d i ≠ 0 := by by_contra! p; exact n (funext p)
    have a := (W.delta_props hq d).1
    suffices W.delta L q d = (W.delta L q d i / f d i) • f d by
      rw [this]; exact Submodule.smul_mem _ _ (hm _)
    apply s.eq_cm a.continuousAt (((a.apply i).div (hf.apply i) hi).smul hf).continuousAt
    filter_upwards [hf.continuousAt.eventually_ne n,(hf.apply i).continuousAt.eventually_ne hi]
      with y hn hne hy
    obtain ⟨c,e⟩ := L.line_mul (hm y) hn (W.act_line L hy (hq.mem _))
    rw [W.delta_cm hq hy,← e,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hne]
  eqvt g hg d := by
    have h : HolAt (fun y => L.R (s.r g) *ᵥ W.delta L q y) d :=
      regAt_const.lit_mulVec (W.delta_props hq d).1
    apply s.eq_cm ((W.delta_props hq _).1.comp (s.hol g d)).continuousAt h.continuousAt
    exact .of_forall fun y hy => by
      rw [Function.comp_apply,W.delta_cm hq (s.cm_stable _ (V.rat hg) hy),
        W.delta_cm hq hy,hq.eqvt g hg,W.act_rays L (V.rat hg)]
  hol d := (W.delta_props hq d).1
  moderate := s.mod_iff.mpr (Soft.compact C.p fun x => (W.delta_soft hq x).mono inf_le_right)

end SNCModel.EquivariantDerivation
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
