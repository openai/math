module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealFormDensity
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedGroup
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.FixedPoints

/-!
# Real inner twists and fixed subgroups on normal subgroups.
Compactness on derived vs adjoint reuses OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum.Adjoint
(fixed_compact_iff, via rational restriction API here, compare
their cartan_iff).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open Boundary
open scoped RealApproximation Matrix.Norms.Operator

variable {G H : QGrp} {S : G.QSub} {j : G}

abbrev chill (j : G) := (invol j).eqLocus (.id _)

abbrev QSub.chill (S : G.QSub) (j : G) :=
  (QGrp.chill j).comap S.inc.hom

lemma closed_chill (j : G) : IsClosed (SetLike.coe (chill j)) :=
  isClosed_eq (invol_cont j) continuous_id

lemma QSub.closed_chill (S : G.QSub) (j : G) : IsClosed (SetLike.coe (S.chill j)) :=
  (QGrp.closed_chill j).preimage S.inc.continuous

lemma Hom.chill_mem (f : G.Hom H) {x} (hx : x ∈ chill j) :
    f x ∈ chill (f j) := by
  change invol (f j) (f x) = _
  exact (invol_map ..).symm.trans (congrArg _ hx)

def mistCc (j : G) : G.lie →ₗ⋆[ℂ] G.lie :=
  (G.ad j).comp G.lieCc

lemma steam_chill (j : G) : AnalyticSubgroup (chill j) (RealApproximation.fix (mistCc j)) := by
  apply AnalyticSubgroup.fix
  intro X
  rw [show mistCc j X = G.ad j (G.lieCc X) from rfl, ex_ad, ← cc_ex]
  rfl

structure RealTwist (j : G) : Prop where
  real : G.gal cc j = j
  center : j * j ∈ Subgroup.center G
lemma lieCc_ad (G : QGrp) (j : G) (X) :
    G.lieCc (G.ad j X) = G.ad (G.gal cc j) (G.lieCc X) :=
  G.lieGal_ad cc j X

namespace RealTwist

lemma involutive (c : RealTwist j) (hc : G.Conn) : Function.Involutive (mistCc j) := by
  intro X
  change G.ad j (G.lieCc (G.ad j (G.lieCc X))) = _
  rw [lieCc_ad, c.real, G.lieCc_invol, ← Module.End.mul_apply, ← map_mul]
  exact (center_iff hc _).mp c.center X

lemma dense (c : RealTwist j) (hc : G.Conn) (hs : S.Conn) (hn : S.Normal) :
    zClosure (SetLike.coe (S.chill j)) = univ := by
  apply ((steam_chill j).comap S.inc).dense hs
  have r {X} (hx : X ∈ S.skin) : RealApproximation.re (mistCc j) X ∈ S.skin := by
    rw [RealApproximation.re_eq]
    exact S.skin.smul_mem _ (add_mem hx ((hn.ad_skin ..).mpr ((S.gal_skin ..).mpr hx)))
  refine top_unique fun X _ => ?_
  obtain ⟨Y,e⟩ := (S.mem_skin _).mp (r (S.d_mem X))
  obtain ⟨Z,f⟩ := (S.mem_skin _).mp (r (S.skin.smul_mem (-Complex.I) (S.d_mem X)))
  have eq : Y + Complex.I • Z = X := by
    apply S.inc.inj_d S.injective
    rw [map_add,map_smul,e,f,RealApproximation.re_split]
  rw [← eq]
  exact add_mem (Submodule.subset_span (show S.inc.d Y ∈ RealApproximation.fix (mistCc j) from
    e.symm ▸ RealApproximation.re_mem _ (c.involutive hc) _))
    (Submodule.smul_mem _ _ (Submodule.subset_span (show S.inc.d Z ∈ RealApproximation.fix (mistCc j) from
    f.symm ▸ RealApproximation.re_mem _ (c.involutive hc) _)))

end RealTwist

/-- Compactness of fixed points on derived. -/
def CompactTwist (hc : G.Conn) (j : G) :=
  IsCompact (SetLike.coe ((G.der hc).chill j))

lemma RealTwist.cartan {a : G.Hom H} (c : RealTwist j) (hc : G.Conn) (hr : G.Red) (ha : a.Adjoint) :
    H.Cartan (a j) ↔ CompactTwist hc j := by
  let D := G.der hc
  obtain ⟨p,hp⟩ := ha.surj_der hc hr (a j)
  have z : (D.inc p)⁻¹ * j ∈ Subgroup.center G :=
    (ha.2 _).mp (by
      change a (D.inc p) = a j at hp
      rw [map_mul,map_inv,hp,inv_mul_cancel])
  have e : D.chill j = chill p := by
    ext x
    change invol j (D.inc x) = D.inc x ↔ invol p x = x
    rw [← D.injective.eq_iff (a := invol p x),invol_map]
    suffices h : invol j (D.inc x) = invol (D.inc p) (D.inc x) from h ▸ Iff.rfl
    let y := G.gal cc (D.inc x)
    change j * y * j⁻¹ = D.inc p * y * (D.inc p)⁻¹
    rw [mul_inv_eq_iff_eq_mul,mul_assoc _ _ j,mul_assoc _ y, Subgroup.mem_center_iff.mp z y]
    group
  change (_ ∧ Compact (a j)) ↔ IsCompact (SetLike.coe (D.chill j))
  have k := compact_iff _ (ha.finite_der hc hr) (ha.surj_der hc hr) p
  rw [hp] at k
  rw [e, ← k, and_iff_right (by rw [← map_mul]; exact a.mem_center ha.1 c.center)]
  rfl

lemma Hom.der_mem (f : G.Hom H) (hg : G.Conn) (hh : H.Conn)
    {x} (hx : x ∈ (G.der hg).inside) :
    f x ∈ (H.der hh).inside := by
  rw [inside_der] at hx ⊢
  have h : (commutator G).map f.hom ≤ commutator H := by
    rw [map_commutator_eq]
    exact Subgroup.commutator_mono le_top le_top
  exact h ⟨x,hx,rfl⟩

lemma CompactTwist.pull {hg : G.Conn} {hh : H.Conn} (f : G.Hom H)
    (hf : Function.Injective f) (c : CompactTwist hh (f j)) : CompactTwist hg j := by
  let D := G.der hg
  let E := H.der hh
  have k := ((f.comp D.inc).closedEmbedding (hf.comp D.injective)).isProperMap
  unfold CompactTwist at *
  refine (k.isCompact_preimage (c.image E.inc.continuous)).of_isClosed_subset
    (D.closed_chill j) ?_
  intro x hx
  obtain ⟨y,e⟩ := (E.mem_iff _).mp (f.der_mem hg hh (D.inc_mem x))
  refine ⟨y, show E.inc y ∈ chill (f j) from ?_,e⟩
  rw [e]
  exact f.chill_mem hx
