module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.Group.Incidence

/-!
# Subgroup components and intersections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp} {S T : G.QSub}

namespace QSub

lemma closed_inside (S : G.QSub) : ZClosed (S.inside : Set G) :=
  S.closed.subgroupOf _

lemma conn_inside (hc : S.Conn) : ZConnected (S.inside : Set G) := by
  rw [← S.range,← image_univ]
  exact (ZConnected.univ_subgroup hc).image S.inc.regular

lemma irred_inside (hc : S.Conn) : ZIrreducible (S.inside : Set G) :=
  (conn_inside hc).zIrreducible_subgroup

lemma eq_bot (hc : S.Conn) (hf : (S.inside : Set G).Finite) : S = ⊥ :=
  bot_unique fun _ hx => (mem_bot _).mpr ((irred_inside hc).finite_subsingleton hf hx S.inside.one_mem)

lemma skin_eq_iff (hs : S.Conn) (ht : T.Conn) :
    S.skin = T.skin ↔ S = T := by
  rw [le_antisymm_iff,skin_le _ _ hs,skin_le _ _ ht,← le_antisymm_iff]

lemma le_component (hc : S.Conn) : S ≤ T.component ↔ S ≤ T := by
  rw [← S.skin_le _ hc,T.skin_component,S.skin_le _ hc]

lemma component_eq (hc : S.Conn) : S.component = S :=
  le_antisymm S.component_le ((le_component hc).mpr le_rfl)

lemma Normal.component (hn : S.Normal) : S.component.Normal :=
  hn.trans (normalizer_le_normalizer_zIdentityComponent _)

variable {ι : Sort*} (U : ι → G.QSub)

/-- Intersection. -/
def cap : G.QSub where
  sub := G.sub ⊓ ⨅ i, (U i).sub
  closed := G.closed.inf (zClosed_iInf fun _ => (U _).closed)
  rational := G.rational.inter (definedOver_iInf fun _ => (U _).rational)
  le := inf_le_left

lemma mem_cap (x) : x ∈ (cap U).inside ↔ ∀ i, x ∈ (U i).inside := by
  change (x.val ∈ G.sub ∧ x.val ∈ ⨅ i, (U i).sub) ↔ _
  rw [and_iff_right x.property,Subgroup.mem_iInf]
  rfl

lemma le_cap : S ≤ cap U ↔ ∀ i, S ≤ U i :=
  ⟨fun h i _ hx => (mem_cap ..).mp (h hx) i,fun h _ hx => (mem_cap ..).mpr fun i => h i hx⟩

lemma normal_cap (hn : ∀ i, (U i).Normal) : (cap U).Normal :=
  normal_iff.mpr ⟨fun x hx g => (mem_cap ..).mpr fun i =>
    (normal_iff.mp (hn i)).conj_mem x ((mem_cap ..).mp hx i) g⟩

end QSub

namespace Hom
variable (f : G.Hom H)

lemma conn_push (hc : S.Conn) : (f.push S).Conn :=
  (f.comp S.inc).conn_im hc

lemma push_component (S : G.QSub) :
    f.push S.component = (f.push S).component := by
  rw [f.push_eq_iff _ _ S.conn_component (f.push S).conn_component,
    QSub.skin_component,QSub.skin_component,f.skin_push]

lemma push_pull_component (hf : Function.Surjective f) {T : H.QSub} (ht : T.Conn) :
    f.push (f.pull T).component = T := by
  rw [f.push_component,f.push_pull,f.im_top.mpr hf,top_inf_eq,QSub.component_eq ht]
