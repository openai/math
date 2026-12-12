module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Periods

/-!
# Tangential period derivative
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

private lemma tendsto_partial {W V Z : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {w : ℂ → W} {x : W}
    (aw : AnalyticAt ℂ w 0) (w0 : w 0 = x)
    {q : Z → ℂ} {l : Filter Z} [NeBot l] (tq : Tendsto q l (𝓝 0))
    {F : W × ℂ → V} (a : AnalyticAt ℂ F (x,0))
    {v : Z → V} {v₀} (tv : Tendsto v l (𝓝 v₀))
    (h : ∀ᶠ z in l, HasDerivAt (fun t => F (w t,q z)) (v z) 0) :
    HasDerivAt (fun t => F (w t,0)) v₀ 0 := by
  subst x
  let r (p : W × ℂ) := fderiv ℂ F p (deriv w 0,0)
  have c : ContinuousAt r (w 0,0) :=
    a.fderiv.continuousAt.clm_apply continuousAt_const
  have t := tendsto_const_nhds (x := w 0) |>.prodMk_nhds tq
  have at_y {y} (a : AnalyticAt ℂ F (w 0,y)) :
      HasDerivAt (fun t => F (w t,y)) (r (w 0,y)) 0 :=
    a.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      (aw.differentiableAt.hasDerivAt.prodMk (hasDerivAt_const ..))
  convert at_y a using 1
  refine tendsto_nhds_unique tv ((c.tendsto.comp t).congr' ?_)
  filter_upwards [t.eventually a.eventually_analyticAt,h] with z a b
  exact (at_y a).unique b

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}


namespace Spot

variable {d : Spot sng k} {c : k.Sheets → k.C.T} {f : k.Sheets → B.dom}

variable {F : k.Sheets → B.P.Mat} (p : d.StateSpace c f F) {w : ℂ → k.W}
  (aw : AnalyticAt ℂ w 0) (w0 : w 0 = d.w)

include p aw w0

lemma StateSpace.stroke :
    HasDerivAt (fun t => F (w t,0)) (d.note *
      ∑ i, deriv (fun t => w t i) 0 • k.ink d.v d.w i) 0 := by
  have td : Tendsto (fun z => (d.w,e z)) high (𝓝 (d.w,0)) :=
    tendsto_const_nhds.prodMk_nhds (high_e.mono_right nhdsWithin_le_nhds)
  rw [p.note]
  have ti (i) : Tendsto (fun z => k.ink (c (d.w,e z)) d.w i) high
      (𝓝 (k.ink d.v d.w i)) := by
    have ct := (p.tent.tends.comp td).prodMk_nhds (tendsto_const_nhds (x := d.w))
    have u := (k.qink d.side.mem d.side.unit i).morphAt.holAt.continuousAt.tendsto
    have := u.comp ct
    simp only [Function.comp_def] at this
    exact this
  have left := (p.analytic.continuousAt.tendsto.comp td).mul
    (tendsto_finsetSum Finset.univ fun i _ => (ti i).const_smul (deriv (fun t => w t i) 0))
  refine tendsto_partial aw w0 (high_e.mono_right nhdsWithin_le_nhds) p.analytic left ?_
  filter_upwards [sky_const.eventually (sky_eventually p.log),
    sky_const.eventually (p.fly.station p.tent), sky_const.eventually p.fly.lies]
    with z l t eq
  simp only [Function.comp_apply] at *
  have hd := (show k.Station f (w 0,z) from by rw [w0]; exact t).lateral aw
  rw [w0,eq,l.self_of_nhds,mul_assoc] at hd
  have he := hd.const_mul (sng.E.f z)⁻¹.val
  rw [← mul_assoc,Units.inv_mul,one_mul] at he
  refine he.congr_of_eventuallyEq ?_
  have wt := aw.continuousAt.tendsto
  rw [w0] at wt
  filter_upwards [(wt.prodMk_nhds tendsto_const_nhds).eventually l] with t lt
  rw [lt,← mul_assoc,Units.inv_mul,one_mul]
  rfl

omit p aw w0

theorem stroke {d : ℂ → Spot sng k}
    (x : ContinuousAt (fun t => (d t).x) 0)
    (w : AnalyticAt ℂ (fun t => (d t).w) 0) :
    HasDerivAt (fun t => (d t).play.P.val)
      ((d 0).play.P.val * ∑ i, deriv (fun t => (d t).w i) 0 • k.ink (d 0).v (d 0).w i) 0 := by
  obtain ⟨_,_,_,p⟩ := (d 0).pad
  exact (p.stroke w rfl).congr_of_eventuallyEq
    ((p.near x w.continuousAt).mono fun _ q => q.note)

end Spot
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
