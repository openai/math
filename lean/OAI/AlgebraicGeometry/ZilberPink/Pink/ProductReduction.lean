module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomTests
public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientComponentPair

/-!
# Reduction to the atom product on a component
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuotientComponent
open PointedDomain
variable {s : System} {Y Z : Type} [Var Y] [Var Z]
    {p : QuotientComponent s Y} {q : QuotientComponent s Z} {n : PointedDomain}

lemma width_pair {x y} :
    width Prod.snd ((p.pair q).dot (pairPt x y)) = 0 ↔
    (p.m.h x).hush (q.m.h y) = ⊥ := by
  rw [(p.right q).width_dot,Submodule.finrank_eq_zero,Hodge.hush_bot]; rfl

lemma exists_hush {x y} (e : p.dot x = univ) (h : (p.m.h x).hush (q.m.h y) = ⊥) (a : Y) :
    ∃ z b, p.π z = a ∧ (p.m.h z).hush (q.m.h b) = ⊥ := by
  let W := (p.pair q).dot (pairPt x y)
  have i : Prod.fst '' W = univ := ((p.left q).image_dot _).trans e
  obtain ⟨u,w,rfl⟩ := i.ge (mem_univ a)
  obtain ⟨v,rfl⟩ := (p.pair q).surj u
  exact ⟨_,(p.right q).hom.onDom v,((p.left q).sq v),width_pair.mp
    (Nat.eq_zero_of_le_zero (((p.right q).width_le ((p.pair q).special_dot _)
      ((p.pair q).dot_min ((p.pair q).special_dot _) w)).trans (width_pair.mpr h).le))⟩

lemma weft {x y U} (e : p.dot x = univ) (h : (p.m.h x).hush (q.m.h y) = ⊥)
    (o : ZO U) (l : U.Nonempty) (a : Y) :
    ∃ W, (p.pair q).Special W ∧ width Prod.snd W = 0 ∧
      a ∈ Prod.fst '' (W ∩ (Prod.snd ⁻¹' U)) := by
  obtain ⟨z,b,rfl,k⟩ := exists_hush e h a
  obtain ⟨_,⟨g,⟨m,r⟩,rfl⟩,u⟩ := reach q.hol o (l.preimage q.surj) b
  let w := pairPt z (q.m.act g b)
  refine ⟨_,(p.pair q).special_dot w,(width_pair.mpr (bot_unique ?_)),
    _,⟨(p.pair q).mem_dot w,u⟩,rfl⟩
  apply le_trans _ k.le
  apply Hodge.hush_mono _ _ _ (inner (inv_mem r))
  intro t
  change _ = g⁻¹ * _ * g⁻¹⁻¹
  rw [h_act m]
  group
