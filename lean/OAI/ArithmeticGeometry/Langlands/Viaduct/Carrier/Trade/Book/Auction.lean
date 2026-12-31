module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Trade

/-!
# Batching and iterating fresh trades
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


namespace Trade

/-- A book listing permitted finite trades indexed by finite supports. Compatible
entries can trade jointly. -/
structure Book (ι : Type) [DecidableEq ι] (V T : R.Bundle) where
  lists : Finset ι → Trade V T → Prop
  ok {s g} : lists s g → OK g
  empty : lists ∅ 0
  add {s t g h} : lists s g → lists t h → Disjoint s t →
    lists (s ∪ t) (g + h)

variable {ι : Type} [DecidableEq ι] {z : (V.tensor T).Cut} {ε : ℝ} {n : ℕ}

/-- Obtain fresh batch at unit scale. -/
lemma Book.batch (b : Book ι V T) (q : Trade V T →ₗ[ℝ] ℝ)
    {r : ℝ} (hr : 0 < r)
    (fresh : ∀ s : Finset ι, ∃ t g, Disjoint s t ∧ b.lists t g ∧
      cost g ∈ Set.Icc r 2 ∧ ε * cost g ≤ q g)
    (s : Finset ι) :
    ∃ t g, Disjoint s t ∧ b.lists t g ∧ cost g ∈ Set.Icc 1 3 ∧ ε * cost g ≤ q g := by
  have go (k : ℕ) : ∃ t g, Disjoint s t ∧ b.lists t g ∧
      min 1 (k*r) ≤ cost g ∧ cost g ≤ 3 ∧ ε * cost g ≤ q g := by
    induction k with
    | zero => exact ⟨∅,0,by simp,b.empty,by simp⟩
    | succ k ih =>
      obtain ⟨t,g,d,l,m,u,p⟩ := ih
      rcases le_or_gt 1 (cost g) with a|a
      · exact ⟨_,_,d,l,(min_le_left ..).trans a,u,p⟩
      obtain ⟨v,f,dv,lv,⟨fl,fh⟩,fp⟩ := fresh (s ∪ t)
      rw [Finset.disjoint_union_left] at dv
      refine ⟨t ∪ v,g+f,Finset.disjoint_union_right.mpr ⟨d,dv.1⟩,b.add l lv dv.2,?_⟩
      have grow := (min_le_iff.mp m).resolve_left a.not_ge
      rw [map_add,map_add,min_le_iff,Nat.cast_succ]
      exact ⟨.inr (by linarith), by linarith, by linarith⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  obtain ⟨_,_,d,l,m,u,p⟩ := go k
  rw [min_eq_left ((div_lt_iff₀ hr).mp hk).le] at m
  exact ⟨_,_,d,l,⟨m,u⟩,p⟩

/-- Fresh excess is impossible. -/
lemma Book.crash [Coherent R] (b : Book ι V T) (hz : Paid z) (hn : 0 < n)
    (he : 0 < ε) (small : noise V T n ≤ ε)
    (fresh : ∀ x y, ∃ r, 0 < r ∧ ∀ s : Finset ι, ∃ t g, Disjoint s t ∧ b.lists t g ∧
      cost g ∈ Set.Icc r 2 ∧ 2 * ε * cost g ≤ quote n z x y g) :
    False := by
  have run (k : ℕ) : ∃ s g, b.lists s g ∧
      potential n z 4 g ≤ potential n z 4 0 - k * ε := by
    induction k with
    | zero => exact ⟨_,_,b.empty,by simp⟩
    | succ k ih =>
      obtain ⟨s,g,l,p⟩ := ih
      obtain ⟨r,hr,fr⟩ := fresh (picks 4 (left g)) (picks 4 (right g))
      obtain ⟨t,f,d,lf,⟨lo,hi⟩,gain⟩ := b.batch _ hr fr s
      have next := b.add l lf d
      refine ⟨_,_,next,?_⟩
      have step := (b.ok l).toFit.rise n z (b.ok next).toFit (b.ok lf).xl (b.ok lf).xr
        (by linarith only [hi] : cost f < 4)
      rw [Nat.cast_succ]
      linarith only [step,gain,p,mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ cost f),
        mul_le_mul_of_nonneg_left lo he.le]
  obtain ⟨k,hk⟩ := exists_nat_gt ((potential n z 4 0 +
    (fee z + 4 * n * V.rank * T.rank * 4)) / ε)
  obtain ⟨s,g,l,p⟩ := run k
  linarith only [p,(div_lt_iff₀ he).mp hk,(b.ok l).floor n z hz hn (by norm_num : (0:ℝ) ≤ 4)]

end Trade

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
