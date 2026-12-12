module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupAxioms

/-!
# Lifting to a subdatum with group exactly MT

Assembly and quotient step adapt `Boundary.Orbit`, allowing full labels.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain

variable {m : PointedDomain}

theorem shoot_more (x : m.dom) (S : m.P.QSub) (p : (m.h x).mumfordTate ≤ S)
    (U : S.group.QSub) (k : ((m.h x).into S p).HodgeLaws U) :
    ∃ (b : PointedDomain) (f : b.Hom m), f.Emb ∧ f.φ.im = S ∧ f.onDom b.pt = x := by
  have pl (g : U.plus) : S.inc g.val ∈ m.D.plus :=
    k.varnish.plus_mono (m.D.varnish x.val) S.inc (fun _ => rfl) g.property
  let j := (S.inc.hom.comp U.plus.subtype).codRestrict m.D.plus pl
  let := MulAction.compHom m.D.X j
  let X := MulAction.orbit U.plus x.val
  have prop (y : X) : (m.D.h y.val).mumfordTate ≤ S := by
    rcases y with ⟨_,g,rfl⟩
    rw [Hodge.pigment_le]
    intro t
    change m.D.h (j g • x.val) t ∈ _
    rw [m.D.equivariant]
    exact mul_mem (mul_mem (S.inc_mem g.val)
      (((m.h x).pigment_le S).mp p _)) (inv_mem (S.inc_mem g.val))
  let H (y : X) := (m.D.h y.val).into S (prop y)
  let base : X := ⟨x.val,MulAction.mem_orbit_self _⟩
  let := TopologicalSpace.coinduced (fun g : U.plus => g • base) inferInstance
  let D : Datum := {
    P := S.group, U := U.sub, X := X
    conn := k.varnish.conn, closedU := U.closed, ratU := U.rational
    normalU := k.varnish.drop.normal, leU := k.varnish.drop.leW
    transitive := MulAction.exists_smul_eq _
    h := H
    equivariant g y t := S.injective (m.D.equivariant (j g) y.val t)
    finite h := by
      refine ((m.D.finite (h.map S.inc)).preimage Subtype.val_injective.injOn).subset ?_
      intro y e
      change H y = h at e
      subst h
      exact Hodge.ext_fun fun t => rfl
    good := ⟨base,k.good⟩
    throughU := k.throughU
    throughV := k.throughV
    quotient y := by
      have q : IsQuotientMap (fun g : U.plus => g • base) :=
        ⟨⟨rfl⟩, fun y => MulAction.exists_smul_eq _ _ y⟩
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq U.plus base y
      simp only [← mul_smul]
      exact q.comp (Homeomorph.mulRight g).isQuotientMap
  }
  let b := PointedDomain.mk D base
  let u : b.D.Hom m.D :=
    ⟨S.inc, pl, Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨b,u.toPointedDomain b.pt x.property, ⟨S.injective,Subtype.val_injective⟩,
    S.inc.im.ext_mem S (fun g => (S.inc.mem_im g).trans (S.mem_iff g).symm), Subtype.ext rfl⟩

lemma shoot (x : m.dom) :
    ∃ (b : PointedDomain) (f : b.Hom m), f.Emb ∧ f.φ.im = (m.h x).mumfordTate ∧ f.onDom b.pt = x :=
  shoot_more x _ le_rfl _ (m.D.stock x.val).localize

/-- The smallest leaf through a point. -/
abbrev spot (x : m.dom) := m.leaf (m.h x).mumfordTate x

lemma spot_subset (x) (S : m.P.QSub) (hx : x ∈ m.grove S) :
    spot x ⊆ m.leaf S x := m.leaf_mono hx x

namespace Hom

variable {n : PointedDomain} (f : m.Hom n)

lemma spot_subset_range (x) : spot (f.onDom x) ⊆ range f.onDom := by
  rw [f.range_eq x]
  exact spot_subset _ _ (f.mem_grove x)

lemma image_spot (x) : f.onDom '' spot x = spot (f.onDom x) := by
  obtain ⟨b,g,-,e,rfl⟩ := shoot x
  have a : spot (g.onDom b.pt) = range g.onDom := by rw [spot,← e,← g.range_eq]
  rw [a, ← range_comp]
  change range (f.comp g).onDom = _
  rw [(f.comp g).range_eq b.pt]
  change n.leaf (f.φ.comp g.φ).im _ = _
  rw [QGrp.Hom.im_comp,e,f.mumfordTate]
  rfl
