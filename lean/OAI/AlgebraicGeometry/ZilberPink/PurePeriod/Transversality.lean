module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Conn
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Adapt
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Griffiths transversality
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
open IteratedPeriods (standardFiltration)
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {I : Type} [Fintype I] [DecidableEq I] {b : Finset I}

lemma wheel_lowers {z : s.D → I → ℂ} {v : s.D → s.n → ℂ} {p : ℤ} {d : s.D}
    (hz : HolIsoAt z d) (hv : HolAt v d)
    (h : ∀ᶠ y in 𝓝 d, v y ∈ s.F y p) (i : I) :
    wheel z b i v d ∈ s.F d (p - 1) := by
  let g := localInv z d
  have e : g (z d) = d := localInv_apply hz
  have k : HolAt g (z d) := (holIsoAt_localInv hz).holAt
  obtain ⟨W,a,o,dW⟩ := mem_nhds_iff.mp k.eventually
  have t : H.VHS.IsSection (s.F ∘ g) (z d) p (v ∘ g) :=
    ⟨holAt_iff.mp ((show HolAt v (g (z d)) by rwa [e]).comp k),
      (show Tendsto g (𝓝 (z d)) (𝓝 d) by simpa only [e] using k.continuousAt.tendsto).eventually h⟩
  have w := Pairing.section_lowers o dW (fun _ _ => s.positive _) (fun _ hy => s.horiz g _ (a hy)) t
  rw [e] at w
  rw [wheel_eq]
  exact w _

namespace SNCModel
variable {z : C.T → I → ℂ} {e : C.T → Mat s.n} {p : s.n → ℤ}

lemma AF.griff (he : C.AF e x) (hz : C.Chart z b x)
    (h : ∀ᶠ d in C.above x, push (C.mark e d) (standardFiltration p) = s.F d)
    (i j k) (lt : p j < p k - 1) :
    C.conn z b e i x j k = 0 := by
  have t := ((he.conn hz i).entry j k).holAt.continuousAt.tendsto.comp (C.tendsto_above x)
  refine tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds ?_
  have u := he.frame.boundaryFrame.unit
  filter_upwards [h,(C.tendsto_above x).eventually
    (he.frame.eventually.and (hz.sncChart.eventually.and (C.eventually_eventually (h.and u))))]
      with d hd ⟨f,c,a⟩
  have m : (wheel (z ∘ C.p) b i (C.mark e) d).col k ∈ s.F d (p k - 1) := by
    rw [← wheel_col c.isoD f.mark_hol]
    apply wheel_lowers c.isoD (f.mark_hol.lit_col k)
    exact (a.filter_mono (C.nhds_le d)).mono fun d' h' => h'.1 ▸ std_col h'.2 p k
  rw [f.wheel_mark c,← hd] at m
  have v := (mulVec_mem_push_iff f.mark_unit (x := (C.conn z b e i (C.p d)).col k)).mp m
  exact v j lt

lemma Frame.curve {c : ℂ → s.D}
    (h : C.Frame e (C.p (c 0))) (hz : C.SNCChart z b (C.p (c 0))) (hc : HolAt c 0) :
    HasDerivAt (fun t => C.mark e (c t)) (C.mark e (c 0) * ∑ i,
      (deriv (fun t => z (C.p (c t)) i) 0 / spoke b i (z (C.p (c 0)))) •
        C.conn z b e i (C.p (c 0))) 0 := by
  have d : HasDerivAt (fun t => z (C.p (c t)))
      (fun i => deriv (fun t => z (C.p (c t)) i) 0) 0 :=
    hasDerivAt_pi.mpr fun i =>
      (holAt_iff.mp ((hz.isoD.holAt.comp hc).apply i)).differentiableAt.hasDerivAt
  have v := along hz.isoD hc d h.mark_hol
  rw [chart_wheel (z := z ∘ C.p) (x := c 0) b (fun i => hz.spoke_ne (C.p_mem _) i)] at v
  rw [Finset.mul_sum]
  simp only [h.wheel_mark hz,Matrix.mul_smul] at v ⊢
  exact v

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
