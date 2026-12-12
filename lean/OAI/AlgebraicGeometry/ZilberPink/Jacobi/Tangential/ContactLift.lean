module

import OAI.NumberTheory.Transcendence.Curves.PathTopology
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Coordinates
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift

/-!
# Lift germ with contact fixed by the arc
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}

lemma GeometricPeriods.patch (k : GeometricPeriods B) {Y : Type*} [TopologicalSpace Y] {l : Filter Y}
    (h : ∀ u ∈ l, ∃ t ∈ l, IsPreconnected t ∧ t ⊆ u)
    {a b : Y → B.dom} (ha : ∀ᶠ y in l, ContinuousAt a y)
    (hb : ∀ᶠ y in l, ContinuousAt b y)
    (eq : k.C.p ∘ a =ᶠ[l] k.C.p ∘ b) :
    ∃ g ∈ B.Γ, B.act g ∘ a =ᶠ[l] b := by
  obtain ⟨_,m,p,e⟩ := h _ (ha.and (hb.and eq))
  obtain ⟨g,hg,t⟩ := B.venue.eqOn p
    (fun _ i => (e i).1.continuousWithinAt)
    (fun _ i => (e i).2.1.continuousWithinAt)
    (fun _ i => k.C.openImm.imm.injective (e i).2.2)
  exact ⟨g.val,hg,eventually_of_mem m fun _ i => t i⟩

namespace GeometricPeriods

def chart (k : GeometricPeriods B) (sng : JacobiPresentation s J S B) (y : J.dom × ℂ) : k.Sheets :=
  (fun i => k.P.z (k.C.p (sng.arc y)) i / e y.2 ^ k.rate i, y.2)

lemma down {g} (hg : g ∈ B.Γ) (y : B.dom) :
    k.C.p (B.act g y) = k.C.p y :=
  ((k.C.fiber _ _).mpr ⟨⟨g,B.Gamma_moves _ hg⟩,hg,rfl⟩).symm

end GeometricPeriods

namespace Spot
variable (d : Spot sng k)

lemma track : Tendsto (k.chart sng) (sky d.x) (sky d.w) :=
  (tendsto_pi_nhds.mpr d.awaits.lead).prodMk tendsto_snd

structure Cap (c : k.Sheets → k.C.T) (f : k.Sheets → B.dom) : Prop where
  tent : k.Tent d.v d.w c
  fly : k.Fly d.w c f
  fits : f ∘ k.chart sng =ᶠ[sky d.x] sng.arc

theorem cap : ∃ c f, d.Cap c f := by
  obtain ⟨c,h⟩ := GeometricPeriods.tent d.side
  obtain ⟨f,hf⟩ := h.fly
  have e : k.C.p ∘ (f ∘ k.chart sng) =ᶠ[sky d.x] k.C.p ∘ sng.arc := by
    refine (hf.lies.comp_tendsto d.track).trans
      (h.eq (sky_clear.comp d.track) d.awaits.center (.of_forall fun _ _ => ?_))
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (e_ne _))).symm
  have a : ∀ᶠ y in sky d.x, ContinuousAt sng.arc y :=
    eventually_of_mem (sng.through d.x) fun _ m =>
      sng.arc_cont.continuousAt (sng.arc_open.mem_nhds m)
  have cont : ∀ᶠ y in sky d.x, ContinuousAt (k.chart sng) y := by
    filter_upwards [a,d.awaits.center (k.P.zo.isOpen.mem_nhds d.side.mem)] with y ha m
    exact ((continuousAt_pi.mpr fun i =>
      (((k.P.chart m).coord.holIsoAt.holAt.apply i).continuousAt.comp
        (k.C.continuous.continuousAt.comp ha)).div
      ((analyticAt_e.continuousAt.comp continuousAt_snd).pow _)
      (pow_ne_zero _ (e_ne _)))).prodMk continuousAt_snd
  have := DomainLaws.manifold J
  have := CManifold.lpc J.dom
  obtain ⟨g,m,fits⟩ := k.patch (fun _ => sky_connected)
    (((d.track.eventually hf.hol).and cont).mono fun _ a => a.1.continuousAt.comp a.2)
    a e
  exact ⟨c,B.act g ∘ f,h,⟨hf.hol.mono (fun _ h => (DomainLaws.hol_act B.toPointedDomain g _).comp h),
    hf.lies.mono (fun _ h => (GeometricPeriods.down m _).trans h)⟩,fits⟩

variable {d}

lemma Cap.same {c f} (h : d.Cap c f) {g}
    (cont : ∀ᶠ y in sky d.w, ContinuousAt g y)
    (e : k.C.p ∘ f =ᶠ[sky d.w] k.C.p ∘ g)
    (touch : (f ∘ k.chart sng) =ᶠ[sky d.x] g ∘ k.chart sng) :
    f =ᶠ[sky d.w] g := by
  obtain ⟨a,m,p⟩ := k.patch (fun _ => sky_connected)
    (h.fly.hol.mono fun _ h => h.continuousAt) cont e
  obtain ⟨y,t,q⟩ := (touch.and (d.track.eventually p)).exists
  obtain rfl := DomainLaws.free B.dress.crisp m (q.trans t.symm)
  exact p.mono fun _ h => (B.act_one _).symm.trans h

lemma Cap.unique {c f a g} (h : d.Cap c f) (t : d.Cap a g) : f =ᶠ[sky d.w] g :=
  h.same (t.fly.hol.mono fun _ g => g.continuousAt)
    (h.fly.lies.trans (((h.tent.unique t.tent).comp_tendsto sky_clear).trans t.fly.lies.symm))
    (h.fits.trans t.fits.symm)

lemma Cap.near {c f} (h : d.Cap c f) {α : Type*} {l : Filter α} {y : α → Spot sng k}
    (x : Tendsto (fun z => (y z).x) l (𝓝 d.x))
    (w : Tendsto (fun z => (y z).w) l (𝓝 d.w)) :
    ∀ᶠ z in l, (y z).Cap c f := by
  have t := w.prodMk_nhds (tendsto_const_nhds (x := (0:ℂ)))
  filter_upwards [t.eventually h.tent.hol.eventually,t.eventually h.tent.atNear.eventually_nhds,
    w.eventually (sky_near h.fly.hol),w.eventually (sky_near h.fly.lies),
    x.eventually (sky_near h.fits)]
    with z a n b e g
  refine ⟨⟨a,?_,n⟩,⟨b,e⟩,g⟩
  exact tendsto_nhds_unique ((a.continuousAt.tendsto.comp (sky_clear.comp (y z).track)).congr'
    ((EventuallyEq.symm e).comp_tendsto (y z).track))
    ((y z).awaits.center.congr' ((EventuallyEq.symm g).fun_comp k.C.p))

end Spot
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
