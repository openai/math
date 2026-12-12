module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.DeRham
import Mathlib.Analysis.Complex.IsIntegral
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Realization
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Connectedness
import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen

/-!
# Obtaining a common scene
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {sng k} [HodgeRealization] (u : Passage sng k) (c : IntegralCoordinates sng.toScore)

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] in
lemma reflect_qpt {X Y : Type} [Var X] [Var Y] [QForm X] [QForm Y]
    {f : X → Y} (m : QMorph f) (i : Function.Injective f)
    {x : X} (q : QPt (f x)) : QPt x :=
  fun σ => i (((qmorph_iff.mp m).2 σ x).symm.trans (q σ))

include u

lemma scene : ∃ (b : Fieldlet) (r : Scene b.E sng k), Nonempty (Tune r c) := by
  obtain ⟨p⟩ := prep u c
  obtain ⟨l,⟨M⟩⟩ := (eventually_model (qmodel p.x.T)).exists
  obtain ⟨n,⟨N⟩⟩ := (eventually_model (qmodel p.w.T)).exists

  have I : Complex.I ∈ qbar := Complex.isIntegral_I ℚ
  suffices (∀ᶠ b : Fieldlet in atTop, ∃ r : Scene b.E sng k, Nonempty (Tune r c)) from this.exists
  filter_upwards [Fieldlet.mem_eventually I, eventually_ge_atTop l, eventually_ge_atTop n,
    M.ev_display,N.ev_display,
    M.ev_painted S.shell.M (u.qr.comp p.x.map),
    M.ev_vec (u.qw.comp p.x.map),
    M.ev_vec p.x.qz,
    M.ev_map N p.qv, ev_leaf k _ p.mem N,
    p.ev_tune M]
  intro b m hl hn d e paint hw hz hv leaf tune
  obtain ⟨D⟩ := d hl
  obtain ⟨C⟩ := e hn
  obtain ⟨L,g,cw,eg⟩ := leaf hn C
  obtain ⟨Δ⟩ := cw.delta k.P.b k.rate

  obtain ⟨w,ew⟩ := hw hl D
  obtain ⟨ξ,ex⟩ := hz hl D
  have cx : Charted b.E ξ := by
    refine charted_hall D.U.H fun x => ?_
    rw [funext ex]
    exact (D.openImm.etaleCoord_iff.mpr (p.x.chart _)).holIsoAt

  let a := p.x.j ∘ D.map
  have qa : QMorph a := p.x.map.comp D.qmorph
  have oa : OpenImm a := p.x.op.comp D.openImm
  obtain ⟨f,ef⟩ := hv hl hn D C
  let v := g.comp f
  have ash (x) : L.canvas (v.pt x) = u.v (a x) :=
    ((eg _).trans (congrArg p.w.j (ef _))).trans (p.ash _)
  let r : Scene b.E sng k := ⟨m,L,Δ,D.U, ⟨_,inferInstance,ξ,cx⟩,
    u.j ∘ a,u.openImm.comp oa,
    fun x h => reflect_qpt qa oa.imm.injective (u.cm _ h),
    u.r ∘ a,u.qr.comp qa,u.hits,paint hl D,v,w,
    fun x => by rw [ash,ew]; exact u.side _,
    fun h => by rw [ash,ew]; exact u.awaits h⟩
  exact ⟨r,tune hl D r (Hom.id D.U.H) ash ew⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
