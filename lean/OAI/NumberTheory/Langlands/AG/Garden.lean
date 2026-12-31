module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Gardens of tiles

A tuple of rational prices cutting a rich patch simultaneously on tests
like a Tile. The tile theorem then gives positivity throughout the strictly
positive hull, by taking corners.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {G : GD X}
  {ι : Type} [Fintype ι]

open EPicR

lemma EPicR.Shade.sum {c : ι → EPicR G} {U : ι → Set X.Pt} (h : ∀ i, Shade (c i) (U i)) :
    Shade (∑ i, c i) (⋂ i, U i) := by
  classical
  suffices ∀ s : Finset ι, Shade (∑ i ∈ s, c i) (⋂ i ∈ s, U i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Shade.zero (G := G))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biInter_insert]
    exact (h i).add ih

namespace GD

structure Garden (G : GD X) (c : ι → EPicR G) : Prop where
  rational (i) : RealCoeff.Rational (c i)
  test {Y : Space k} {H : GD Y} {f : Y ⟶ X} (F : H.Map G f) :
    F.Cart → Charted Y → ClosedImm f → ∀ y, H.PrincipalPoint y →
    ∃ U : ι → Set Y.Pt, y ∈ ⋂ i, U i ∧ (∀ i, Shade (pull F (c i)) (U i)) ∧
      IsQuasiAffine (Y.onSet (⋂ i, U i)).space ∧ (H.onSet (⋂ i, U i)).Rich

namespace Garden

open LinearAlgebra.Langlands

variable {c : ι → EPicR G}

lemma rational_sum (h : G.Garden c) : RealCoeff.Rational (∑ i, c i) := by
  exact Finset.sum_induction _ _ (fun _ _ => RealCoeff.Rational.add)
    RealCoeff.rational_zero (fun i _ => h.rational i)

lemma tile (h : G.Garden c) : G.Tile (∑ i, c i) where
  rational := h.rational_sum
  test F hc hy hf y hp := by
    obtain ⟨U,hy,hs,hq,hr⟩ := h.test F hc hy hf y hp
    rw [map_sum]
    exact ⟨_, hy, Shade.sum hs, hq, hr⟩

lemma more (h : G.Garden c) (i : ι) {q : ℚ} (hq : 0 < q) :
    G.Tile ((∑ i, c i) + q • c i) where
  rational := h.rational_sum.add ((h.rational _).smul _)
  test F hc hy hf y hp := by
    obtain ⟨U,hy,hs,hqu,hr⟩ := h.test F hc hy hf y hp
    rw [map_add,map_sum,map_rat_smul]
    refine ⟨_, hy, ?_, hqu, hr⟩
    have := (Shade.sum hs).add ((hs i).smul hq)
    rwa [Set.inter_eq_self_of_subset_left (Set.iInter_subset _ i)] at this

variable [TileAPI k]

lemma weak (h : G.Garden c) (hb : G.TileBase) (i : ι) : c i ∈ G.weak := by
  intro b
  by_contra! he
  obtain ⟨q,hq⟩ := exists_rat_gt (b.eval (∑ i, c i) / -b.eval (c i))
  have v := positive_weak (h.tile.positive hb) b
  have u : 0 < (q:ℝ) := lt_of_le_of_lt (div_nonneg v (neg_pos.mpr he).le) hq
  rw [div_lt_iff₀ (neg_pos.mpr he), mul_neg] at hq
  have := positive_weak ((h.more i (Rat.cast_pos.mp u)).positive hb) b
  rw [map_add,map_rat_smul,Rat.smul_def] at this
  linarith

lemma positive (h : G.Garden c) (hb : G.TileBase) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (∑ i, a i • c i) ∈ G.positive := by
  cases isEmpty_or_nonempty ι
  · simpa using h.tile.positive hb
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  rw [← sub_add_cancel (∑ i, a i • c i) (a j • (∑ i, c i))]
  rw [add_comm]
  apply PointedCone.add_mem_algInterior (G.positive.smul_mem (ha j) (h.tile.positive hb))
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  rw [← sub_smul]
  exact G.weak.smul_mem (sub_nonneg.mpr (hj i hi)) (h.weak hb i)

end Garden
end GD
end OAI.NumberTheory.Langlands.AG
