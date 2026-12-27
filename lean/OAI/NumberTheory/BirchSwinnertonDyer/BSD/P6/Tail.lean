module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Precision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Error estimate for compression of a product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Log SharedCat

namespace PMatrix

variable {I : Type*} {x y z : I → RList} {u : I → ℝ}

section
variable {R : Type*} [Ring R]

def tail (G : PMatrix R z y) (e : PLevel u) : PMatrix R z y :=
  of fun i r c => if (y i).d c ≤ e i then 0 else G i r c

lemma cut_diff [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R]
    {G : PMatrix R z y} {F : PMatrix R y x} (d e k : PLevel u)
    (h : G.CanMul F) (ht : (G.tail e).CanMul F) :
    (G * F).cut d k - G.cut e k * F.cut d e = ((G.tail e) * F).cut d k := by
  have hm : G * F - (G.tail e) * F = (G - G.tail e) * F := by
    ext i r c
    rw [sub_apply, Matrix.sub_apply, mul_apply, mul_apply, mul_apply,
      ← (h i r c).tsum_sub (ht i r c)]
    simp only [sub_apply, Matrix.sub_apply, sub_mul]
  have hc : G.cut e k = (G - G.tail e).cut e k := by
    ext i r c
    simp [tail, c.property]
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, hc]
  change (G * F - (G.tail e) * F).cut d k = _
  rw [hm, cut_mul]
  intro i r c m h
  simp [tail, not_le.mpr h]


end

end PMatrix

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

namespace PMatrix
variable {x y z : I → RList} {a : ℝ}

omit [CostLinear ℝ C] in
lemma Decay.tail {G : PMatrix (End (Formal.of W)) z y} {g g' : PCoord z y → ℝ}
    (hG : G.Decay b a g) (e : PLevel b.u)
    (hh : ∀ t : PCoord z y, e t.i < t.dx → g' t ≤ g t) :
    (G.tail e).Decay b a g' := by
  obtain ⟨K,hK,ha,h⟩ := hG
  refine ⟨K,hK,ha,PMWeight.cases (fun t => t.dx ≤ e t.i) ?_ ?_⟩
  · exact PMWeight.zero.congr (fun t => (_root_.ite_eq_left t.property).symm)
  · refine ((h.pm.reindex Subtype.val).of_le ?_).congr
      (fun t => (_root_.ite_eq_right t.property).symm)
    intro t
    exact div_le_div_of_nonneg_right (neg_le_neg (hh _ (lt_of_not_ge t.property)))
      (mul_nonneg (by positivity) (b.rate_pos _).le)


omit [CostLinear ℝ C] in
lemma Good.tail {G : PMatrix (End (Formal.of W)) z y}
    (hG : G.Good b) (e : PLevel b.u) : (G.tail e).Good b := by
  obtain ⟨s,hs⟩ := hG.bounded
  refine ⟨hG.source, hG.target, ?_, s, hs.decay.tail e (fun _ _ => le_rfl)⟩
  intro i r c
  unfold PMatrix.tail
  rw [of_apply]
  split
  · exact Subalgebra.zero_mem _
  · exact hG.supported i r c

end PMatrix

namespace Precision


variable {p : Precision b} {X Y Z : PCat b} {e k : PLevel b.u}

lemma cut_comp_of_decay_impl {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Ok f) (hg : p.Ok g)
    {s : ℝ} (hs : p.bi = false → 0 ≤ s) {v : PCoord Z.l Y.l → ℝ}
    (h : g.mat.Decay b s v) (hv : ∀ t, PMatrix.drop s t ≤ v t)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ t : PCoord Z.l Y.l, e t.i < t.dx → t.dy ≤ k t.i →
      c * p.prec t.i * b.rate t.i ≤ v t)
    (d : PLevel b.u) :
    p.cut d k (f ≫ g) (hf.comp hg) = p.cut d e f hf ≫ p.cut e k g hg := by
  obtain ⟨a,ha,hf'⟩ := hf.exists_del
  change f.mat.Decay b a _ at hf'
  let r (i : I) (j : ℕ) := if j ≤ k i then c * p.prec i * b.rate i else 0
  let v' (t : PCoord Z.l Y.l) := max (v t) (r t.i t.dy)
  have ht : (g.mat.tail e).Decay b s v' := by
    refine h.tail _ (fun t hx => max_le le_rfl ?_)
    unfold r
    split
    · exact hgap t hx (by assumption)
    · exact (PMatrix.drop_nonneg ..).trans (hv t)
  have hm : (g.mat.tail e * f.mat).Decay b (a+s) (fun t => r t.i t.dy) := by
    refine ht.mul hf' Y.format (PMatrix.drop_nonneg _)
      (fun t => (hv t).trans (le_max_left ..)) le_rfl ?_
    intro t m; rw [one_mul]
    exact le_add_of_nonneg_of_le (PMatrix.drop_nonneg ..) (le_max_right ..)
  obtain ⟨c',hc',hw⟩ := envelope_cut_of_decay
    (p := p) (fun h => add_nonneg (ha h) (hs h)) hm d k (fun i => c * p.prec i)
    (fun z => by unfold r; rw [_root_.ite_eq_left]; exact z.2.1.property)
  symm
  rw [comp_cut_eq_iff]
  apply Control.Rel.symm
  refine ⟨p.base.good_sub ((hf.comp hg).good d k)
    (p.base.good_mul (hg.good e k) (hf.good d e)), c' * c, mul_pos hc' hc, ?_⟩
  rw [PCat.mat_comp, PMatrix.cut_diff d e k (g.good.canMul f.good)
    ((g.good.tail e).canMul f.good)]
  simpa only [← mul_assoc, neg_mul] using hw

end Precision
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
