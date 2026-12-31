module

import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Blocks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tensoring with the Cauchy matrix

Abstract input and two local estimates for Arch-ID.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {X Y : R.C}


lemma Generated.tensor [R.NeutralTensor] (hx : R.NeutralObj X) (hy : Generated Y) :
    Generated (tObj X Y) := by
  obtain ⟨_,hz,_,hf⟩ := hy
  have := hx.isBundle
  exact ⟨_, hx.tensor hz, _, (R.exact_left X).map_epic hf⟩

private theorem deg_range_flip {A B C : R.C} (f : Mor A B) {g : Mor B C} (h : g.Monic) :
    R.deg f.range.obj = R.deg (f ≫ₐ g).range.obj :=
  R.deg_iso ((f.range.incl_monic.seq h).iso (Sb.incl_monic _) (by
    rw [Sb.range_incl,← f.factor_epic.range_seq,← Mor.seq_assoc,Mor.factor_incl]))

lemma extent_tensor (v : R.Place) (s : ℝ) (Z : R.C) [IsBundle Z] (f : Mor X Y) :
    extent v s (aid Z ⊗ₐ f) = R.rk Z * extent v s f := by
  let P := v.window (-s) 0
  let g := (v.reduce (-s) 0).map f
  unfold extent
  rw [v.reduce_map,deg_range_flip _ (tAssoc Z Y P).hom_monic,tAssoc_nat,
    (tAssoc Z X P).hom_epic.range_seq]
  change R.deg ((tLeft Z).map g).range.obj = _
  have e := congrArg (tLeft Z).map g.factor_incl
  have h := R.exact_left Z
  rw [← e,AF.map_seq,(h.map_epic g.factor_epic).range_seq]
  have m := h.map_monic g.range.incl_monic
  rw [R.deg_iso ((Sb.incl_monic _).iso m (Sb.range_incl _))]
  change R.deg (tObj Z g.range.obj) = _
  rw [R.deg_tensor,IsTorsion.rk_eq g.range.obj,mul_zero,add_zero]


/-- Cauchy blocks with an auxiliary factorization. Only rank matters for `W`;
it can be twisted by a large budget away from `u`. -/
structure Cauchy (v : R.Place) (s : ℝ) (u : R.Place) (d : ℝ)
    {ι : Type} (pole : ι → ι → R.Twist) where
  Z : R.Bundle
  W : R.Bundle
  neutral : Z.Neutral
  entry : ι → ι → Mor Z.gen Z.gen
  diag : ∀ i, entry i i = aid _
  cost : ∀ j i, j ≠ i → Z.Budget Z (entry j i) (-v.twist s + pole j i)
  lo : ι → Mor Z.gen W.gen
  hi : ι → Mor W.gen Z.gen
  H : R.Twist
  away : H.Away u
  low : ∀ i, Z.Integral W (lo i)
  high : ∀ j, W.Budget Z (hi j) H
  err : ∀ j i, Z.Budget Z (entry j i - lo i ≫ₐ hi j) (-u.twist d + H)

namespace Cauchy

open CategoryTheory.Langlands

variable {ι : Type} {v u : R.Place} {s d : ℝ} {pole : ι → ι → R.Twist}
    (c : Cauchy v s u d pole) {A B : ι → R.Bundle} {S : R.Bundle}


theorem bound [Fintype ι] [R.NeutralTensor] (hs : 0 ≤ s) (hd : 0 ≤ d)
    (ha : ∀ i, Generated (A i).obj) (hb : ∀ j, Generated (B j).obj)
    (f : ∀ i, Mor (A i).obj S.obj)
    (g : ∀ j, Mor S.obj (B j).obj)
    (van : ∀ j i, j ≠ i → (A i).Budget (B j) ((A i).map (B j) (f i ≫ₐ g j)) (-pole j i)) :
    u.weight * d * (c.Z.rank * ∑ i, extent v s (f i ≫ₐ g i)) ≤
    v.weight * s * (u.weight * d * (c.W.rank * S.rank) + c.Z.rank * ∑ j, (B j).deg) := by
  let A' i := c.Z.tensor (A i)
  let B' j := c.Z.tensor (B j)
  let Q := c.W.tensor S
  let t j i := (A i).map (B j) (f i ≫ₐ g j)
  have cost j i (ne : j ≠ i) :
      (A' i).Budget (B' j) (c.entry j i ⊗ₐ t j i) (-v.twist s) := by
    have h := (c.cost j i ne).tensor (van j i ne)
    rwa [add_neg_cancel_right] at h
  have int j i : (A' i).Integral (B' j) (c.entry j i ⊗ₐ t j i) := by
    rcases eq_or_ne j i with rfl | ne
    · rw [c.diag]; exact Bundle.Integral.tensor (Bundle.integral_aid _) ⟨_,rfl⟩
    · exact Bundle.budget_zero.mp ((cost j i ne).mono (neg_nonpos.mpr (v.twist_nonneg hs)))
  choose a e using int

  have diag j i (ne : j ≠ i) : (v.reduce (-s) 0).map (a j i) = 0 := by
    rw [vanishes (A := A' i) (B := B' j) v hs, e]; exact cost j i ne
  have ext i : extent v s (a i i) = c.Z.rank * extent v s (f i ≫ₐ g i) := by
    have eq : a i i = aid c.Z.obj ⊗ₐ (f i ≫ₐ g i) := by
      apply (A' i).map_injective (B' i)
      rw [e,c.diag, Bundle.map_tensor,Bundle.map_aid]
    rw [eq,extent_tensor,c.Z.rank_eq_rk]
  have low i : (A' i).Integral Q (c.lo i ⊗ₐ (A i).map S (f i)) :=
    (c.low i).tensor ⟨_,rfl⟩
  have high j : Q.Budget (B' j) (c.hi j ⊗ₐ S.map (B j) (g j)) c.H := by
    rw [← add_zero c.H]
    exact (c.high j).tensor (Bundle.budget_zero.mpr ⟨_,rfl⟩)
  obtain ⟨l,r,fac⟩ := approx_factor u hd a c.away low high fun j i => by
    rw [e,tMap_seq_tMap,← Bundle.map_seq,← sub_tMap, ← add_zero (-u.twist d + c.H)]
    exact (c.err j i).tensor (Bundle.budget_zero.mpr ⟨_,rfl⟩)
  have k := blocks v a (fun i => (ha i).tensor c.neutral.obj)
    (fun j => (hb j).tensor c.neutral.obj) (fun _ => by infer_instance) hs diag u hd l r fac
  have rank : R.rk Q.obj = c.W.rank * S.rank := by
    rw [c.W.rank_eq_rk,S.rank_eq_rk]
    exact R.rk_tensor ..
  have deg j : R.deg (B' j).obj = c.Z.rank * (B j).deg := by
    rw [c.Z.rank_eq_rk]
    simpa only [c.neutral.obj.deg,zero_mul,add_zero] using! R.deg_tensor c.Z.obj (B j).obj
  simp_rw [ext,deg] at k
  rwa [u.deg_reduce,rank,show width (-d) 0 = d by simp [width,hd],
    ← Finset.mul_sum, ← Finset.mul_sum] at k

end Cauchy

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
