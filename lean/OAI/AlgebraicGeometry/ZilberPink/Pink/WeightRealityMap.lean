module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightPropagation
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RadicalMaps

/-!
# Functoriality of the types and weight axioms

* Weight strictness at group level: for a morphism respecting h
  between varnished groups, source U maps onto the intersection
  of image and target U; similarly W.
* Pushing varnish along a surjective morphism.
* Pulling back along an embedding provided the radical is correct.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge

variable {G H : QGrp} {h : Hodge G} {k : Hodge H}
variable {U : G.QSub} {V : H.QSub}

lemma map_adj_W (f : G.Hom H) (e : ∀ t, k t = f (h t)) (n) :
    (h.adj.W n).map f.d.toLinearMap = f.im.skin ⊓ k.adj.W n := by
  rw [f.skin_im]
  exact h.map_adj_part f k e _

lemma map_adj_full (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) (p) :
    (part h.adj.piece p).map f.d.toLinearMap = part k.adj.piece p := by
  rw [h.map_adj_part f k e,LinearMap.range_eq_top.mpr (f.surj_d hf),top_inf_eq]

lemma Types.push (ht : h.Types) (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) :
    k.Types := by
  refine k.types_iff.mpr (fun i Y hY hn => ?_)
  have hz := h.map_adj_piece_eq f k e i
  rw [LinearMap.range_eq_top.mpr (f.surj_d hf),top_inf_eq] at hz
  rw [← hz] at hY
  obtain ⟨X,hX,rfl⟩ := hY
  exact h.types_iff.mp ht i X hX (fun e => hn (by rw [e,map_zero]))

namespace WeightReality

section Strict
variable (v : h.WeightReality U) (w : k.WeightReality V)
variable (f : G.Hom H) (e : ∀ t, k t = f (h t))
include v w e

lemma strict_U : f.push U = f.im ⊓ V := by
  rw [f.push_eq_iff _ _ v.drop.conn
    (QSub.conn_of_le_rind (inf_le_right.trans w.drop.le)),QSub.skin_inf,
    ← v.bottom,← w.bottom,map_adj_W f e]

lemma strict_W : f.push G.unipRad = f.im ⊓ H.unipRad := by
  rw [f.push_eq_iff _ _ G.rind_drop.conn
    (QSub.conn_of_le_rind inf_le_right),QSub.skin_inf,
    ← v.middle,← w.middle,map_adj_W f e]

lemma plus_mono {g} (hg : g ∈ U.plus) : f g ∈ V.plus :=
  f.mem_plus ((v.strict_U w f e).le.trans inf_le_right) hg

lemma pull_U (hf : Function.Injective f) : f.pull V = U := by
  exact ((f.pull_push hf (f.pull V)).symm.trans
      (congrArg f.pull ((f.push_pull V).trans (v.strict_U w f e).symm))).trans (f.pull_push hf _)

lemma plus_iff (hf : Function.Injective f) (g) :
    f g ∈ V.plus ↔ g ∈ U.plus := by
  rw [v.drop.mem_plus,w.drop.mem_plus, ← f.gal, ← map_inv, ← map_mul,
    ← f.mem_pull, v.pull_U w f e hf]

end Strict

lemma push (v : h.WeightReality U) (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) :
    k.WeightReality (f.push U) where
  conn := f.conn hf v.conn
  drop := f.push_drop hf v.drop
  shape := by
    refine ⟨v.shape.types.push f e hf,?_,?_⟩
    · change _ = (f.push U).skin
      rw [f.skin_push,← v.bottom]
      exact (map_adj_full f e hf _).symm
    · change _ = H.unipRad.skin
      rw [← f.push_rind hf, f.skin_push, ← v.middle]
      exact (map_adj_full f e hf _).symm
  real t := by
    rw [e,e, ← f.gal, ← map_inv, ← map_mul]
    exact (f.mem_push ..).mpr ⟨_,v.real t,rfl⟩

lemma pull (w : k.WeightReality V) (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Injective f)
    (hc : G.Conn) (hr : f.pull H.unipRad = G.unipRad) : h.WeightReality (f.pull V) where
  conn := hc
  drop := f.pull_drop hf w.drop
  shape := by
    refine h.shape_of_test (f.pull_drop hf w.drop).normal (fun i X hX hn => ?_)
    have ht := w.shape.test (h.map_adj_piece f k e i ⟨_,hX,rfl⟩)
      (show f.d X ≠ 0 from fun h => hn (f.inj_d hf (h.trans (map_zero _).symm)))

    change _ ∧ _ ∧ _ ∧ (X ∈ (f.pull V).skin ↔ _) ∧ (X ∈ G.unipRad.skin ↔ _)
    rw [← hr, f.skin_pull, f.skin_pull]
    exact ht
  real t := by rw [f.mem_pull,map_mul,map_inv,f.gal, ← e,← e]; exact w.real t
