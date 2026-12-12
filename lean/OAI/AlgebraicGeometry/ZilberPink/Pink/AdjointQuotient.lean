module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAdjointMap
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-!
# Center, adjoint quotient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

/-- Center. -/
abbrev core (G : QGrp) : G.QSub where
  sub := subgroupCenter G.sub
  closed := G.closed.subgroupCenter
  rational := G.rational.subgroupCenter
  le := subgroupCenter_le _

lemma core_inside (G : QGrp) : G.core.inside = Subgroup.center G :=
  subgroupCenter_subgroupOf _

lemma core_normal (G : QGrp) : G.core.Normal := le_normalizer_subgroupCenter _

lemma core_skin (X : G.lie) :
    X ∈ G.core.skin ↔ ∀ g, G.ad g X = X := by
  simp only [ad,adjointRep_apply]
  exact G.api.mem_lieOf_subgroupCenter X

lemma Hom.adjoint_iff (a : G.Hom H) :
    a.Adjoint ↔ a.QuotientBy G.core.sub := by
  rw [Adjoint,← G.core_inside]; rfl

lemma Hom.Adjoint.d_eq_zero {a : G.Hom H} (ha : a.Adjoint) (X) :
    a.d X = 0 ↔ ∀ g, G.ad g X = X := by
  rw [((a.adjoint_iff).mp ha).d_eq_zero, core_skin]

lemma Hom.push_core_le (f : G.Hom H) (hf : Function.Surjective f) :
    f.push G.core ≤ H.core := by
  rw [f.push_le,f.pull_push_iff,G.core_inside,H.core_inside]
  exact fun _ hz => f.mem_center hf hz
