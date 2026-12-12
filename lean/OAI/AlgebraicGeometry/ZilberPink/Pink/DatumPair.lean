module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DatumLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightRealityPair
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientCross

/-!
# Product data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Topology Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge.HodgeLaws
variable {G H : QGrp} {U T S : G.QSub} {V T' S' : H.QSub} {j : ℤ}
variable {h : Hodge G} {k : Hodge H} (s : h.HodgeLaws U) (t : k.HodgeLaws V)
include s t

lemma through_pair (l : RadLayer U T S j) (l' : RadLayer V T' S' j) :
    (G.pair H).Through (T.cross T').sub (S.cross S').sub := by
  obtain ⟨p⟩ := l.plate s.varnish.drop
  obtain ⟨q⟩ := l'.plate t.varnish.drop
  exact (l.leafy p s.varnish).cross_through (l'.leafy q t.varnish)
    (s.through l) (t.through l')

lemma pair : (h.pair k).HodgeLaws (U.cross V) where
  varnish := s.varnish.pair t.varnish
  frost := s.frost.pair t.frost s.varnish.conn t.varnish.conn
  throughU := by
    have ht := s.through_pair t .low .low
    rw [QSub.cross_bot] at ht
    exact ht
  throughV := by
    change (G.pair H).Through (G.pair H).unipRad.sub _
    rw [rind_pair]
    exact s.through_pair t .mid .mid

end Hodge.HodgeLaws

namespace Datum
variable (D E : Datum)

/-- Nonempty. -/
lemma nonempty : Nonempty D.X := let ⟨x,_⟩ := D.good; ⟨x⟩

lemma orbit_open (x : D.X) :
    IsOpenQuotientMap (fun g : D.plus => g • x) := by
  have q := D.quotient x
  refine ⟨q.surjective,q.continuous,fun U hU => q.isOpen_preimage.mp ?_⟩
  rw [isOpen_iff_forall_mem_open]
  rintro g ⟨h,hh,e⟩
  let k := g⁻¹*h
  have hk : k • x = x := by
    change h • x = g • x at e
    rw [show k = _ from rfl,mul_smul,e,inv_smul_smul]
  refine ⟨(· * k) ⁻¹' U, fun z hz => ⟨z*k,hz,?_⟩,
    hU.preimage (continuous_id.mul continuous_const),?_⟩
  · exact (mul_smul ..).trans (by rw [hk])
  · change g * (g⁻¹*h) ∈ U
    rwa [mul_inv_cancel_left]

abbrev joint := D.stain.cross E.stain

lemma stock_pair (x y) : ((D.h x).pair (E.h y)).HodgeLaws (D.joint E) :=
  (D.stock x).pair (E.stock y)

def plusFst : (D.joint E).plus →* D.plus :=
  (fst.hom.comp (D.joint E).plus.subtype).codRestrict _
    fun g => ((D.drop.plus_cross E.drop _).mp g.property).1

def plusSnd : (D.joint E).plus →* E.plus :=
  (snd.hom.comp (D.joint E).plus.subtype).codRestrict _
    fun g => ((D.drop.plus_cross E.drop _).mp g.property).2

def plusBoth (x : D.plus) (y : E.plus) : (D.joint E).plus :=
  ⟨both x.val y.val,(D.drop.plus_cross E.drop _).mpr
    (by rw [fst_both,snd_both]; exact ⟨x.property,y.property⟩)⟩

def plusEquiv : (D.joint E).plus ≃ₜ D.plus × E.plus where
  toFun g := (D.plusFst E g,D.plusSnd E g)
  invFun p := D.plusBoth E p.1 p.2
  left_inv g := Subtype.ext (both_unpair g.val)
  right_inv p := Prod.ext (Subtype.ext (fst_both p.1.val p.2.val)) (Subtype.ext (snd_both p.1.val p.2.val))
  continuous_toFun :=
    ((fst.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      ((snd.continuous.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := ((continuous_duo _ _).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

local instance pairAction : MulAction (D.joint E).plus (D.X × E.X) where
  smul g p := (D.plusFst E g • p.1, D.plusSnd E g • p.2)
  one_smul p := by
    change (D.plusFst E 1 • p.1,D.plusSnd E 1 • p.2) = p
    simp
  mul_smul g h p := by
    change (D.plusFst E (g*h) • p.1,D.plusSnd E (g*h) • p.2) = _
    rw [map_mul,map_mul,mul_smul,mul_smul]; rfl

lemma pair_quotient (p : D.X × E.X) :
    IsQuotientMap (fun g : (D.joint E).plus => g • p) :=
  ((D.orbit_open p.1).prodMap (E.orbit_open p.2)).isQuotientMap.comp
    (D.plusEquiv E).isQuotientMap

lemma pair_finite (h : Hodge (D.P.pair E.P)) :
    ((fun x : D.X × E.X => (D.h x.1).pair (E.h x.2)) ⁻¹' {h}).Finite := by
  refine ((D.finite (h.map fst)).prod (E.finite (h.map snd))).subset ?_
  rintro ⟨x,y⟩ (rfl : (D.h x).pair (E.h y) = h)
  exact ⟨Hodge.ext (MonoidHom.ext (Hodge.pair_fst _ _)),Hodge.ext (MonoidHom.ext (Hodge.pair_snd _ _))⟩

/-- Product datum.

The space reduces to product space. Careful not to conflate its
datum plots instance with product plots by reduction: not definitionally
equal in general. -/
@[implicit_reducible] def pair : Datum where
  P := D.P.pair E.P
  conn := conn_pair _ _ D.conn E.conn
  U := (D.joint E).sub
  closedU := (D.joint E).closed
  ratU := (D.joint E).rational
  normalU := (D.drop.cross E.drop).normal
  leU := (D.drop.cross E.drop).leW
  X := D.X × E.X
  act := pairAction D E
  transitive p := (pair_quotient D E p).surjective
  h p := (D.h p.1).pair (E.h p.2)
  equivariant g p t := by
    apply pair_ext
    · rw [Hodge.pair_apply,fst_both,map_mul,map_mul,map_inv,Hodge.pair_apply,fst_both]
      exact D.equivariant (D.plusFst E g) p.1 t
    · rw [Hodge.pair_apply,snd_both,map_mul,map_mul,map_inv,Hodge.pair_apply,snd_both]
      exact E.equivariant (D.plusSnd E g) p.2 t
  finite := pair_finite D E
  good := ⟨(D.nonempty.some,E.nonempty.some), (stock_pair D E _ _).good⟩
  throughU := (stock_pair D E D.nonempty.some E.nonempty.some).throughU
  throughV := (stock_pair D E D.nonempty.some E.nonempty.some).throughV
  quotient := pair_quotient D E

def left : (D.pair E).Hom D where
  φ := fst
  plus_mem g := (D.plusFst E g).property
  map := Prod.fst
  equivariant _ _ := rfl
  compat x := Hodge.pair_fst (D.h x.1) (E.h x.2)

def right : (D.pair E).Hom E where
  φ := snd
  plus_mem g := (D.plusSnd E g).property
  map := Prod.snd
  equivariant _ _ := rfl
  compat x := Hodge.pair_snd (D.h x.1) (E.h x.2)
