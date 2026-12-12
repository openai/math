module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LogConnection
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartMove
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeMer
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleDeriv

/-!
# Algebraicity of the connection

For meromorphicity around y (possibly not even in the chart we're
differentiating in) use a Deligne frame at y and change vector field,
using regularity of Jacobian entries on overlaps.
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

section
variable {J : Type} [Fintype J] [DecidableEq J] {w : C.T → J → ℂ} {a : Finset J}

lemma nab_change (hx : x ∈ range C.u) (hz : C.SNCChart z b x) (hw : C.SNCChart w a x)
    (hv : C.HV v x) (i) :
    C.nab z b i v x =
    ∑ j, (wheel z b i w x j / spoke a j (w x)) • C.nab w a j v x := by
  obtain ⟨d,rfl⟩ := (C.range_p.symm ▸ hx : x ∈ range C.p)
  have e : wheel (z ∘ C.p) b i (C.markSection v) d =
      chartDeriv (w ∘ C.p) (C.markSection v) d (wheel z b i w (C.p d)) := by
    rw [← wheel_pull (C.holIsoAt d) hz.iso,wheel_eq,wheel_eq]
    exact chart_change hz.isoD hw.isoD hv.hol _
  rw [chart_wheel a (z := w ∘ C.p) (hw.spoke_ne hx), ← markSection_nab hz hv] at e
  simp only [← markSection_nab hw hv,Function.comp_apply] at e
  have eq := congrArg ((C.gauge d)⁻¹ *ᵥ ·) e
  simpa only [markSection,mulVec_sum,mulVec_smul,imv (C.gauge_unit d)] using eq

private lemma mer_coeff {y} (hz : C.Chart z b x) (hw : C.Chart w a y) (i j) :
    Mer (fun t => wheel z b i w t j / spoke a j (w t)) y := by
  obtain ⟨s,h,k⟩ := ((C.projModel.frequent hz.eventually y).and_eventually
    (hw.eventually.filter_mono nhds_le_znhds)).exists
  apply Mer.div _ (C.projModel.mer_of (k.spoke_morph j) y)
  apply C.projModel.mer_of (x := s)
  have d := h.coord.morphAt_chartDeriv (k.coord.morphAt.apply j)
    (.const (Pi.single i 1))
  apply ((h.spoke_morph i).mul d).congr
  filter_upwards [h.eventually,k.eventually] with t a b
  rw [chart_apply a.sncChart.iso b.sncChart.iso.holAt]
  rfl

end

lemma AV.nab (hv : C.AV v x) (hz : C.Chart z b x) (i) :
    C.AV (C.nab z b i v) x where
  hol := (hv.hol.and hz.eventually).mono fun _ hy => hy.1.nab hy.2.sncChart i
  mer y := by
    obtain ⟨J,inst,w,a,hw⟩ := C.snc y
    classical
    obtain ⟨e,N,D⟩ := hw.sncChart.exists_del
    apply D.frame.mv
    have m := hv.mer y D.frame
    have term (j) := (mer_coeff hz hw i j).smul
      ((Mer.mulVec (.const (v := N j)) m).add (m.wh D.sncChart.iso a j))
    obtain ⟨_,ha,k⟩ := avoid_in (hz.eventually.and hv.hol) y
    apply (Mer.sum (s := Finset.univ) fun j _ => term j).congr_off ha
    filter_upwards [D.eventually] with t Dt ht
    obtain ⟨hx,hzt,hvt⟩ := k t ht
    rw [nab_change hx hzt.sncChart Dt.sncChart hvt,mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul]
    exact congrArg (_ • ·) (Dt.spec hvt j).2.symm

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
