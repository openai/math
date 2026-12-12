module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLaws
import OAI.AlgebraicGeometry.ZilberPink.Pink.NeatQuotient
import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientMap
import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
import OAI.AlgebraicGeometry.ZilberPink.Pink.CMGerms
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective

/-!
# Supply DomainLaws
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

theorem domainLaws : DomainLaws where
  align_iff := Hodge.align_iff
  align_map f _ _ _ e := e.map f
  align_inj := Hodge.align_inj
  continuous_h := Datum.continuous_h
  h_inj := Datum.h_inj
  t2 := PointedDomain.t2
  second := PointedDomain.second
  manifold := PointedDomain.manifold
  flag_chart := PointedDomain.flag_chart
  flag_open := PointedDomain.flag_open
  continuous_act := PointedDomain.continuous_act
  hol_act := PointedDomain.hol_act
  moves_iff := PointedDomain.moves_iff
  moves_conn := PointedDomain.moves_conn
  zdense := PointedDomain.zdense
  arithmetic := PointedDomain.arithmetic
  proj_surj := PointedDomain.proj_surj
  proj_fiber := PointedDomain.proj_fiber
  proj_hol := PointedDomain.proj_hol
  zi := PointedDomain.zi
  transitive _ := PointedDomain.transitive
  hom_mk := PointedDomain.Hom.of_injective
  hom_hol := PointedDomain.Hom.hol
  hom_surj := PointedDomain.Hom.surj
  hom_section := PointedDomain.Hom.local_section
  hom_act r _ hg := ⟨r.moves hg,r.act hg⟩
  hom_level := PointedDomain.Hom.level
  qp m s K := imm_val.quasiProjective (s.S m.D K).qp
  cm_proj m s K x := by
    refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
    rintro ⟨y,e,h⟩
    obtain ⟨g,hg,rfl⟩ := (m.proj_fiber ..).mp e
    exact (PointedDomain.toric_act y (m.Gamma_moves K hg) (m.Gamma_rat K hg)).mp h
  cm_dense m s K := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := m.proj_surj s K y
    by_contra h
    obtain ⟨z,t,n⟩ := PointedDomain.reach_toric (m.proj_hol s K) zc_zcl.compl ⟨x,h⟩
    exact n (subset_zcl ⟨z,rfl,t⟩)
  smooth := PointedDomain.IntegralNeat.smooth
  cover := PointedDomain.IntegralNeat.cover
  inv := PointedDomain.IntegralNeat.inv
  free := PointedDomain.IntegralNeat.free
