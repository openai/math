module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightLayers
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CentralTorus

/-!
# Package of Hodge axioms

This is what remains after removing the homogeneous space itself.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R : QGrp} {T S U : G.QSub} {j : ℤ} {h : Hodge G} {q : G.Hom R}

structure Hodge.HodgeLaws (h : Hodge G) (U : G.QSub) : Prop where
  varnish : h.WeightReality U
  frost : h.Frost
  throughU : G.Through U.sub ⊥
  throughV : G.Through G.W U.sub

lemma Datum.stock (D : Datum) (x) : (D.h x).HodgeLaws D.stain :=
  ⟨D.varnish x,D.frost x,D.throughU,D.throughV⟩

lemma QGrp.RadLayer.leafy (l : RadLayer U T S j) (p : LieSubquotient T S) (v : h.WeightReality U) :
    p.RadicalTrivial :=
  ⟨(l.drop v.drop).1,(l.slab v).kernel p v⟩

namespace Hodge.HodgeLaws

lemma good (s : h.HodgeLaws U) : h.Good U.sub := s.varnish.good s.frost

lemma through (s : h.HodgeLaws U) (l : RadLayer U T S j) : G.Through T.sub S.sub := by
  cases l
  · exact s.throughV
  · exact s.throughU

lemma coreMixed (s : h.HodgeLaws U) (l : Layer U T S j)
    (p : LieSubquotient T S) (hq : q.RQ) {r : R.Rep p.n} (hr : r.comp q = p.rep) :
    r.CoreMixed := by
  cases l with
  | rad l => exact ((l.leafy p s.varnish).through_iff hq hr).mp (s.through l)
  | head =>
    refine r.coreMixed_of_trivial fun z => ?_
    obtain ⟨g,hg⟩ := hq.1 (R.core.inc z)
    have hz : q g ∈ Subgroup.center R := by rw [hg,← core_inside]; exact R.core.inc_mem z
    rw [← hg,← Hom.comp_apply,hr,p.rep_eq_one]
    intro X _
    rw [← sub_eq_zero, ← map_sub]
    apply p.π_zero
    rw [← hq.d_eq_zero,map_sub,sub_eq_zero,q.d_ad]
    exact (center_iff (q.conn hq.1 s.varnish.conn) _).mp hz _

/-- Criterion using one reductive quotient. -/
lemma of_coreMixed (v : h.WeightReality U) (f : h.Frost) (hq : q.RQ)
    (c : ∀ {T S j}, RadLayer U T S j →
      ∀ (p : LieSubquotient T S) (r : R.Rep p.n), r.comp q = p.rep → r.CoreMixed) :
    h.HodgeLaws U := by
  have all {T S j} (l : RadLayer U T S j) : G.Through T.sub S.sub := by
    obtain ⟨p⟩ := l.plate v.drop
    obtain ⟨r,hr⟩ := (l.slab v).descend p v hq
    exact ((l.leafy p v).through_iff hq hr).mpr (c l p r hr)
  exact ⟨v,f,all .low,all .mid⟩

lemma of_core (v : h.WeightReality U) (f : h.Frost) (hq : q.RQ) (c : R.core.group.MixedTorus) :
    h.HodgeLaws U :=
  of_coreMixed v f hq fun _ _ r _ => r.coreMixed_of_core c

end Hodge.HodgeLaws

lemma Hodge.PureWeights.stock (s : h.PureWeights) (f : h.Frost) : h.HodgeLaws ⊥ := by
  refine HodgeLaws.of_coreMixed s.varnish f (rq_id s.red) ?_
  intro T S j l p r hr
  have ht : T = ⊥ := eq_bot_of_drop s.red (l.drop s.varnish.drop).1
  have e : r = p.rep := (Hom.ext_fun (g := r.comp G.id) (fun _ => rfl)).trans hr
  refine r.coreMixed_of_trivial fun z => ?_
  rw [e,p.rep_eq_one]
  intro X hX
  rw [ht,QSub.skin_bot,Submodule.mem_bot] at hX
  rw [hX,map_zero]
