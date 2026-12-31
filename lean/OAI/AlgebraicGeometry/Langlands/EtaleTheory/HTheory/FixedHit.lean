module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.PointHit

/-! # Computing graph pullbacks and point class scaling -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d n : ℕ}
variable {X Y Z : Over (spec K)}

variable {T} {S : Square X d}
variable (G : Geometry K)
variable {I J : QIdeal X.left} {x : T.H X (2*d)}

namespace PointsLocus
variable {k : ℕ} (L : PointsLocus I k)
include L G

lemma good (hx : CSP X) (hxd : dim X.left = d) (hd : 0 < d) : I.good.Nonempty := by
  have := (G.integral hx hxd).irreducible
  obtain ⟨a, _, rfl⟩ := L.product
  suffices ∀ s : Finset (Fin k), (∏ i ∈ s, ptIdeal (a i)).good.Nonempty from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [QIdeal.one_eq_top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, good_mul]
    have dense := (ptIdeal (a i)).isOpen_good.dense (G.point_good hx hd hxd (a i))
    rw [Set.inter_comm]
    exact dense.inter_open_nonempty _ (QIdeal.isOpen_good _) ih

lemma hit (h : T.EtaleLaws) (hx : SP X) (hd : 0 < d)
    (r : T.PointHit d x) : T.Hit d I (k • x) := by
  obtain ⟨a, ha, rfl⟩ := L.product
  have := h.sum_hit hx.proper hd Finset.univ (fun i => r (a i))
    (fun _ _ hij => G.point_disjoint hx (ha.ne hij))
  simpa using this

lemma sharp (h : T.Basic) (j : Z ⟶ X) (hj : I.pull j.left = ⊥)
    {i : ℕ} (hi : i ≠ 0) (x : T.H X i) : T.pull j i x = 0 := by
  obtain ⟨W, f, hf, hw, k, hk⟩ := L.discrete
  obtain ⟨b, hb⟩ := (hf.lift _).mpr hj
  have e : b ≫ W.hom = Z.hom := by rw [← Over.w f, ← Category.assoc, hb, Over.w]
  have hz : T.pull f i x = 0 :=
    (h.disjoint hw (fun _ => G.spPoint) hk i).1 (funext fun _ => (h.point.2 i hi).allEq _ _)
  rw [← show Over.homMk b e ≫ f = j from Over.OverMorphism.ext hb, pull_comp_apply, hz, map_zero]

end PointsLocus

lemma Hit.pointPower (r : T.Hit d I x) {q : ℕ} (hp : PointPower q I J) :
    T.Hit d J ((q : R)^d • x) := by
  obtain ⟨Y, f, hy, hf, s, e, hx⟩ := r
  refine ⟨Y, f, hy, by rw [hp.good]; exact hf, s.pow q, ?_, ?_⟩
  · rw [Stamp.ideal_pow, hp.stamp _ s e]
  · rw [map_smul, hx, Stamp.cls_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul R, GAlg.pow_smul]

namespace EtaleLaws

variable (h : T.EtaleLaws)
variable [TestChartAPI] [CartierAPI]
include h G

lemma locus_eq {ρ : Resolution d S.diag} (r : T.Residue ρ)
    (f : X ⟶ S.Y) {k} (L : PointsLocus (ρ.I.pull f.left) k) :
    T.pull f (2*d) r.z = k • T.pointClass S r.z :=
  h.unique G (G.integral S.csp S.dim_eq) (L.good G S.csp S.dim_eq r.pos)
    (h.pair_hit r S.spX.proper f (by
      intro Z j hj i hi x
      rw [pull_comp_apply]
      exact L.sharp G h.basic j hj hi _))
    (L.hit G h S.spX r.pos (h.residue_point G r))

lemma scale_point (hx : CSP X) (hy : CSP Y) (hd : 0 < d) (hxd : dim X.left = d)
    (rx : T.PointHit d x) {y : T.H Y (2*d)} (ry : T.PointHit d y)
    (f : X ⟶ Y) {q : ℕ} (v : basePt K ⟶ X)
    (hp : PointPower q (ptIdeal v) ((ptIdeal (v ≫ f)).pull f.left)) :
    T.pull f (2*d) y = (q : R)^d • x := by
  have hi := G.point_good hx hd hxd v
  rw [← hp.good] at hi
  exact h.unique G (G.integral hx hxd) hi
    (h.pull_hit hy.proper hx.proper f (ry _)) ((rx v).pointPower hp)

end EtaleLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
