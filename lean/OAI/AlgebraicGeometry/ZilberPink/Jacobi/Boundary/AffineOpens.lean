module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics
import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Localization
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Connection
import OAI.AlgebraicGeometry.ZilberPink.AG.QDescent

/-!
# The affine opens and stencil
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

structure Prep where
  cut : c.toRateQuotient.Stencil
  w : Snip k.C.T
  x : Snip u.X
  good (p) : cut.Open (tone k.P.grade) (twin (k.res (u.v (x.j p))))
  mem (p) : w.j p ∈ k.P.U
  v : x.T → w.T
  qv : QMorph v
  ash (p) : w.j (v p) = u.v (x.j p)

omit [HodgeRealization] in
lemma Passage.qres : QMorph (k.res ∘ u.v) :=
  .of_qmorphAt fun x => (k.qres (u.side x).mem).comp (u.qv.qmorphAt x)

private lemma at_stencil :
    ∃ (i : c.toRateQuotient.Stencil) (x : u.X),
      ∀ᶠ y in qnhds x, i.Open (tone k.P.grade) (twin (k.res (u.v y))) := by
  choose f e using fun x => DomainLaws.proj_surj J s sng.K (u.j x)
  let d (x) : Spot sng k :=
    ⟨f x,u.v x,u.w x,u.side x,u.awaits (e x)⟩
  obtain ⟨i,⟨x,n⟩,h⟩ := c.toRateQuotient.stencil fun x => (d x).play
  let r (x) := (i.gate (twin (k.res (u.v x)))).det
  have q : QMorph r := (i.qm_gate (qm_twin u.qres)).det
  have t : {0}ᶜ ∈ qnhds (r x) :=
    zc_singleton.compl.mem_qnhds
      (defined_singleton.mpr (qpt_complex.mpr (zero_mem _))).compl
      (((Matrix.isUnit_iff_isUnit_det _).mp n).ne_zero)
  refine ⟨i,x,?_⟩
  filter_upwards [(q.qmorphAt x).tendsto t] with y hy
  exact h y ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))

lemma prep : Nonempty (Prep u c) := by
  have : ConnectedSpace B.X := (DomainLaws.zi B.toPointedDomain s B.K).connectedSpace
  have : ConnectedSpace k.C.T := by
    rw [connectedSpace_iff_univ, ← k.C.dense.closure_range]
    exact (isConnected_range k.C.openImm.morph.continuous).closure
  have := k.C.smooth

  obtain ⟨i,a,h⟩ := at_stencil u c
  obtain ⟨w,through,m⟩ := snip _ (zi_univ_of_smooth inferInstance)
    (eventually_mem_set.mpr (k.P.zo.mem_qnhds k.P.defined (u.side a).mem))
  have hv : ∀ᶠ y in qnhds a, u.v y ∈ range w.j :=
    (u.qv.qmorphAt a).tendsto
      (w.op.zo_range.mem_qnhds w.map.defined_range through)
  have zi : ZI (univ : Set u.X) := u.openImm.zi_preimage (DomainLaws.zi _ _ _) univ_nonempty
  have := u.openImm.smooth (DomainLaws.smooth sng.crisp s)
  obtain ⟨x,_,hx⟩ := snip _ zi (hv.and h)
  choose v e using fun p => (hx p).1
  exact ⟨⟨i,w,x,fun p => (hx p).2,m,v,
    (w.op.imm.qmorph_comp_iff w.map).mp
      ((u.qv.comp x.map).congr (fun p => (e p).symm)), e⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
