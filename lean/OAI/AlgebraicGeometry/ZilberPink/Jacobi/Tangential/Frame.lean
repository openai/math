module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Equivariance
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Connection
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.JointExtension
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Rates

/-!
# Log frame in a contact lift
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}


namespace Spot

variable {d : Spot sng k} {c : k.Sheets → k.C.T} {f : k.Sheets → B.dom}

variable (d) in
structure StateSpace (c : k.Sheets → k.C.T) (f : k.Sheets → B.dom)
    (F : k.Sheets → B.P.Mat) : Prop extends d.Cap c f where
  analytic : AnalyticAt ℂ F (d.w,0)
  unit : IsUnit (F (d.w,0))
  log : ∀ᶠ y in sky d.w, k.P.e (f y) = (sng.E.f y.2).val * F (skyDown y)

namespace Cap
variable (h : d.Cap c f)
include h

lemma moves_log :
    ∀ᶠ y in sky d.w, AnalyticAt ℂ (k.P.e ∘ f) y ∧ IsUnit (k.P.e (f y)) ∧
      k.P.e (f (y.1,y.2+1)) = (sng.E.f 1).val * k.P.e (f y) := by
  filter_upwards [h.fly.station h.tent,h.turn] with y t e
  rw [e]
  exact ⟨t.analytic,k.P.unit t.mem,k.eqvt t.mem sng.insert⟩

lemma leaves :
    ∀ᶠ w in 𝓝 d.w, ∃ G, sng.E.Seal (fun z => k.P.e (f (w,z))) G ∧
      sng.E.N * G 0 = tatePeriod • (G 0 * k.res (c (w,0))) := by
  obtain ⟨T,t⟩ := B.Gamma_rat _ sng.insert
  have u : Tendsto (fun w => (w,(0:ℂ))) (𝓝 d.w) (𝓝 (d.w,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [u.eventually h.tent.hol.eventually,u.eventually h.tent.atNear,
    sky_near ((h.fly.station h.tent).and h.fly.lies),sky_near h.moves_log]
    with w a b sl ml
  exact sng.E.close T (congrArg Units.val t) (A := fun q => k.res (c (w,q)))
    (holAt_iff.mp (((k.qres b.1).morphAt.holAt.comp a).comp (regAt_const.prodMk regAt_id)))
    (k.nil ⟨b.1,b.2.1,b.2.2⟩)
    ((sky_const.eventually sl).mono fun z v =>
      ⟨k.P.unit v.1.mem,
        (show k.C.p (f (w,z)) = c (w,e z) from v.2) ▸ v.1.vertical⟩)
    ((sky_const.eventually ml).mono fun _ v => v.2.2)

lemma pad : ∃ F, d.StateSpace c f F := by
  obtain ⟨F,a,u,l⟩ := Stream.gather h.moves_log (h.leaves.mono fun _ t =>
    t.imp (fun _ h => h.1))
  exact ⟨F,h,a,u,l⟩

end Cap

variable {F : k.Sheets → B.P.Mat}

lemma StateSpace.limit (p : d.StateSpace c f F) :
    Tendsto (fun y => (sng.E.f (-y.2)).val * k.P.e (f y))
      (sky d.w) (𝓝 (F (d.w,0))) := by
  refine (p.analytic.continuousAt.tendsto.comp sky_clear).congr' ?_
  filter_upwards [p.log] with y h
  rw [h,Stream.neg,← mul_assoc,Units.inv_mul,one_mul]
  rfl

lemma StateSpace.res (p : d.StateSpace c f F) :
    sng.E.N * F (d.w,0) = tatePeriod • (F (d.w,0) * k.res d.v) := by
  obtain ⟨G,s,e⟩ := p.toCap.leaves.self_of_nhds
  rwa [p.tent.center,← tendsto_nhds_unique (p.limit.comp sky_const) s.lim] at e

lemma StateSpace.near {α : Type*} {l : Filter α} {y : α → Spot sng k}
    (h : d.StateSpace c f F)
    (x : Tendsto (fun z => (y z).x) l (𝓝 d.x))
    (w : Tendsto (fun z => (y z).w) l (𝓝 d.w)) :
    ∀ᶠ z in l, (y z).StateSpace c f F := by
  have t := w.prodMk_nhds (tendsto_const_nhds (x := (0:ℂ)))
  filter_upwards [h.toCap.near x w,t.eventually h.analytic.eventually_analyticAt,
    t (h.analytic.continuousAt (Units.isOpen.mem_nhds h.unit)),
    w.eventually (sky_near h.log)]
    with z a b u d
  exact ⟨a,b,u,d⟩

end Spot
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
