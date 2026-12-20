module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Sep
public import OAI.NumberTheory.EllipticRank.Inv.Game.Excess
public import OAI.NumberTheory.EllipticRank.Inv.Game.Basket

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book

def excess (B : P.Book) (p : P.Table) (h : P.Heights) (t : B.Tx) :=
  t.val.excess p h

variable {E : P.Extra} {B : P.Book}

/-- Apply separation to excess vectors attainable by quotes and capped heights. -/
theorem dual (bad : ¬B.Solved E) :
    ∃ w : B.Tx → ℝ, (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
      ∀ p h, B.Quoted E p → P.Cap h → 0 ≤ ∑ t, w t * B.excess p h t := by
  let s : Set (B.Tx → ℝ) :=
    {x | ∃ p h, B.Quoted E p ∧ P.Cap h ∧ x = B.excess p h}
  have cs : Convex ℝ s := by
    apply Blend.convex
    rintro m _ _ ⟨p,h,u,v,rfl⟩ ⟨q,k,u',v',rfl⟩
    exact ⟨_,_,u.blend m u',v.blend m v',
      funext fun t => Eq.symm (t.val.excess_blend m)⟩
  have no : ∀ x ∈ s, ¬∀ i, x i < 0 := by
    rintro _ ⟨p,h,u,v,rfl⟩ g
    exact bad ⟨p,h,u,v,fun t ht => Trade.honest.mpr (g ⟨t,ht⟩).le⟩
  have : Nonempty B.Tx := B.ne.coe_sort
  obtain ⟨w,u,v,g⟩ := frequencies s cs no
  exact ⟨w,u,v,fun p h a b => g _ ⟨p,h,a,b,rfl⟩⟩

/-- Scale frequencies by T and ceil each multiplicity; bound aggregate loss. -/
theorem round_dual (bad : ¬B.Solved E) :
    ∃ b : Multiset B.Tx, P.s.T ≤ b.card ∧ b.card ≤ 2 * P.s.T ∧
      ∀ p h, B.Quoted E p → P.Cap h → -((P.s.M : ℝ)^32) ≤ dot (B.excess p h) b := by
  obtain ⟨w,u,v,g⟩ := dual bad
  let m t := ⌈(P.s.T : ℝ) * w t⌉₊
  have lo t : (P.s.T : ℝ) * w t ≤ m t := Nat.le_ceil _
  have up t : (m t : ℝ) ≤ (P.s.T : ℝ) * w t + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (u t))).le
  let b : Multiset B.Tx := ∑ t, m t • ({t} : Multiset B.Tx)
  have card : (b.card : ℝ) = ∑ t, (m t : ℝ) := by simp [b]
  have ct : Fintype.card B.Tx ≤ _ := (Fintype.card_coe _).trans_le B.nt
  refine ⟨b,?_,?_,?_⟩
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun t _ => lo t)
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    exact Nat.cast_le.mp a
  · have a := sum_add_err up
    rw [← Finset.mul_sum,v,mul_one,← card] at a
    pay [ct,a]
  · intro p h q cap
    have a := sum_add_err
      (f := fun t => P.s.T * (w t * B.excess p h t))
      (g := fun t => m t * B.excess p h t)
      (r := (P.s.M : ℝ)^30)

      (fun t => by
        have nn : -((P.s.M : ℝ)^30) ≤ B.excess p h t := t.val.excess_low q.blanket cap
        pay (products := 2) [nn,lo t,up t])
    rw [← Finset.mul_sum] at a
    simp only [b,map_sum,map_nsmul,dot_singleton,nsmul_eq_mul]
    pay [ct,a,g p h q cap]

theorem excess_eq (r : B.Play) (p : P.Table) (h : P.Heights) :
    dot (B.excess p h) r.pools =
    r.earnings p - r.debts h -
      ((r.count : ℝ) * (P.s.M : ℝ)⁻¹ + r.total Trade.vol / P.s.G) := by
  unfold excess Trade.excess Scale.slack
  rw [dot_sub,dot_sub,dot_add,dot_const,nsmul_eq_mul,dot_div]
  rfl

/-- If book unsolved, get a single threatening play against all quotes and capped heights.
On rounded play the slack allowed in honesty now pays for rounding and a margin. -/
theorem threat (bad : ¬B.Solved E) : ∃ r : B.Play, r.Threat E := by
  obtain ⟨b,n,c,g⟩ := round_dual bad
  obtain ⟨r,rfl⟩ := Basket.partition b
  let p : B.Play := ⟨r,n,c⟩
  refine ⟨p,fun q h u v => ?_⟩
  have i := g q h u v
  change _ ≤ dot _ p.pools at i
  rw [excess_eq] at i
  unfold Basket.bulk
  pay [p.vol_nn,p.many,i]

end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
