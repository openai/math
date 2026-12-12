module

import OAI.AlgebraicGeometry.ZilberPink.AG.Local
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.BoundaryInput
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Descent
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SNCModelBasic
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLift
import Mathlib.Analysis.Convex.Contractible

/-!
# Normal coordinates for a marked tangential point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}

abbrev GeometricPeriods.W (k : GeometricPeriods B) := k.P.I → ℂ
abbrev GeometricPeriods.Sheets (k : GeometricPeriods B) := k.W × ℂ

structure Spot (sng : JacobiPresentation s J S B) (k : GeometricPeriods B) where
  x : J.dom
  v : k.C.T
  w : k.W
  side : k.Side v w
  awaits : k.Awaits sng x v w

namespace GeometricPeriods

structure Tent (k : GeometricPeriods B) (x : k.C.T) (w : k.W) (c : k.Sheets → k.C.T) : Prop where
  hol : HolAt c (w,0)
  center : c (w,0) = x
  atNear : ∀ᶠ y in 𝓝 (w,(0:ℂ)), c y ∈ k.P.U ∧ (∀ i ∈ k.P.b, y.1 i ≠ 0) ∧
    ∀ i, k.P.z (c y) i = y.2 ^ k.rate i * y.1 i

variable {x : k.C.T} {w : k.W}

lemma tent (h : k.Side x w) : ∃ c, k.Tent x w c := by
  obtain ⟨-,g,hg,e,r⟩ := (k.P.chart h.mem).coord.holIsoAt
  let f (y : k.Sheets) i := y.2 ^ k.rate i * y.1 i
  have e' : k.P.z x = f (w,0) := funext h.coord
  have hf : HolAt f (w,0) := RegAt.pi fun i =>
    (regAt_snd.pow _).mul (regAt_fst.apply i)
  have a : ∀ᶠ y in 𝓝 (w,(0:ℂ)), ∀ i ∈ k.P.b, y.1 i ≠ 0 := by
    simp only [eventually_all]
    exact fun i m => ((continuous_apply i).comp continuous_fst).continuousAt.eventually_ne
      (h.unit i m)
  have ex : g (f (w,0)) = x := e'.symm ▸ e.self_of_nhds
  rw [e'] at hg r
  have q := (hg.comp hf).continuousAt.tendsto
  rw [Function.comp_apply,ex] at q
  refine ⟨_, hg.comp hf, ex, ?_⟩
  filter_upwards [q (k.P.zo.isOpen.mem_nhds h.mem),a,hf.continuousAt.eventually r]
    with y m b eq
  exact ⟨m,b,congrFun eq⟩

structure Fly (k : GeometricPeriods B) (w : k.W) (c : k.Sheets → k.C.T) (f : k.Sheets → B.dom) :
    Prop where
  hol : ∀ᶠ y in sky w, HolAt f y
  lies : k.C.p ∘ f =ᶠ[sky w] c ∘ skyDown

lemma Tent.fly {c} (h : k.Tent x w c) : ∃ f, k.Fly w c f := by
  let : Nonempty B.venue.X := ⟨B.π B.pt⟩
  let g := Function.invFun k.C.u ∘ (c ∘ skyDown)
  have eq : k.C.u ∘ g =ᶠ[sky w] c ∘ skyDown := by
    filter_upwards [sky_clear.eventually h.atNear] with y a
    apply Function.invFun_eq
    apply (self_of_znhds (k.P.chart a.1).mem).mpr
    intro i m
    rw [a.2.2]
    exact mul_ne_zero (pow_ne_zero _ (e_ne _)) (a.2.1 i m)
  have hg : ∀ᶠ y in sky w, HolAt g y := by
    filter_upwards [sky_clear.eventually h.hol.eventually,sky_eventually eq] with y a ey
    have sd : HolAt skyDown y :=
      regAt_fst.prodMk ((holAt_of_analyticAt analyticAt_e).comp regAt_snd)
    exact k.C.openImm.imm.regAt_comp_iff.mp ((a.comp sd).congr (EventuallyEq.symm ey))
  obtain ⟨U,m,o,t,sub⟩ := sky_convex hg
  have := t.contractibleSpace (Filter.nonempty_of_mem m)
  have := o.locallyPathConnectedSpace
  obtain ⟨f,hf,ef⟩ := B.venue.lift o (fun _ b => sub b)
  exact ⟨f,eventually_of_mem m hf,(show _ =ᶠ[sky w] k.C.u ∘ g from
    (eventually_of_mem m fun _ b => congrArg k.C.u (ef b))).trans eq⟩

lemma Tent.tends {c} (h : k.Tent x w c) :
    Tendsto c (𝓝 (w,0)) (𝓝 x) := h.center ▸ h.hol.continuousAt.tendsto

lemma Tent.eq {c} (h : k.Tent x w c) {α : Type*} {l : Filter α}
    {y : α → k.Sheets} {v : α → k.C.T} (sy : Tendsto y l (𝓝 (w,0)))
    (sv : Tendsto v l (𝓝 x))
    (eq : ∀ᶠ a in l, ∀ i, k.P.z (v a) i = (y a).2 ^ k.rate i * (y a).1 i) :
    c ∘ y =ᶠ[l] v := by
  obtain ⟨U,m,t⟩ := (k.P.chart (h.center ▸ h.atNear.self_of_nhds.1)).coord.holIsoAt
    |>.holImmersionAt.injOn
  filter_upwards [(h.tends.comp sy) m,sv m,eq,sy.eventually h.atNear] with _ sc s e r
  exact t sc s (funext fun i => (r.2.2 i).trans (e i).symm)

lemma Tent.unique {c d} (h : k.Tent x w c) (t : k.Tent x w d) :
    c =ᶠ[𝓝 (w,0)] d := h.eq tendsto_id t.tends (t.atNear.mono fun _ a => a.2.2)

end GeometricPeriods
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
