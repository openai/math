module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Hit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.NumberTheory.Langlands.AG.Cartier
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.TestChart
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Uniqueness by integral refinement -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d n : ℕ}
variable {X Y Z : Over (spec K)}

variable {T} {I J : QIdeal X.left} {x y : T.H X (2*d)}

lemma Realizes.unique [CartierAPI] (hx : IntegralProper X d) (hi : I.good.Nonempty)
    (r : T.Realizes d I x) (u : T.Realizes d I y) : x = y := by
  have := hx.irreducible
  have := hx.proper.finiteType.representable.scheme
  obtain ⟨s, rfl, rfl⟩ := u
  obtain ⟨t, ht, rfl⟩ := r
  have hs := s.regular_of_dense hx.reduced (s.ideal.isOpen_good.dense hi)
  rw [QC.Line.cls_eq (hs.iso ht)]

lemma Geometry.refine [TestChartAPI] (G : Geometry K)
    (hx : IntegralProper X d) (hi : I.good.Nonempty)
    (q : Y ⟶ X) (hy : Proper Y.hom) (ho : IsoOver q.left I.good) :
    ∃ (Z : Over (spec K)) (k : Z ⟶ Y), IntegralProper Z d ∧
      GenericCover (k ≫ q).left ∧ (I.pull (k ≫ q).left).good.Nonempty := by
  obtain ⟨U, j, hj, ej⟩ : ∃ (U : Space ℤ) (j : U ⟶ X.left), OpenImm j ∧
      Set.range (ptMap j) = I.good :=
    ⟨_, _, openImm_onSet I.isOpen_good, range_ptMap_onSet _⟩
  have hne : Nonempty U.Pt := by
    obtain ⟨x, hx⟩ := hi
    rw [← ej] at hx
    exact ⟨hx.choose⟩
  obtain ⟨i, hi'⟩ := ho.over_square j ej.le
  obtain ⟨W, k, hk, hr, hw, hd, a, ha⟩ := TestChartAPI.refine hx.proper.finiteType hx.reduced
    hx.irreducible (proper_map hy hx.proper q).finiteType hj hne hi'
  refine ⟨Over.mk (k ≫ Y.hom), Over.homMk k rfl,
    ⟨hk.finiteMap.proper.comp hy, hr, hw, hd.trans hx.dim_eq⟩,
    ⟨U, U, a, 𝟙 _, j, hj, hne, ha, AffineWith.of_isIso _, G.etale_id _, fun x => ⟨_, ptMap_id x⟩⟩, ?_⟩
  change (I.pull (k ≫ q.left)).good.Nonempty
  rw [good_pull, ← ej]
  obtain ⟨x⟩ := hne
  exact ⟨ptMap a x, by rw [Set.mem_preimage, ← ptMap_comp, ha.w, Category.id_comp]; exact ⟨_, rfl⟩⟩

lemma EtaleLaws.unique [TestChartAPI] [CartierAPI]
    (h : T.EtaleLaws) (G : Geometry K)
    (hx : IntegralProper X d) (hi : I.good.Nonempty)
    (r : T.Hit d I x) (u : T.Hit d I y) : x = y := by
  obtain ⟨Y, q, hy, ho, rx, ry⟩ := h.common_witness hx.proper r u
  rw [Set.inter_self] at ho
  obtain ⟨Z, k, hz, hk, hne⟩ := G.refine hx hi q hy ho
  apply h.top hz hx (proper_map hz.proper hx.proper _) hk
  rw [pull_comp_apply, pull_comp_apply]
  exact Realizes.unique hz hne (h.pull_realizes hy hz.proper k rx)
    (h.pull_realizes hy hz.proper k ry)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
