module

public import Mathlib.Analysis.Real.Sqrt

public import OAI.Geometry.Langlands.Branch
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Finite-support products of stars over a base

Sites of tensor prices in I (`tensor:tripods`), VII etc.
Typically the base `E` is a Euclidean space, `ι` is countable and `α` finite,
but this isn't required here.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands

open Geometry.Langlands

/-- A base coordinate and finitely supported star coordinates. -/
@[ext]
structure Canopy (E ι α : Type) where
  base : E
  tree : ι →₀ Branch α

namespace Canopy

variable {E ι α : Type}

instance [Zero E] : Zero (Canopy E ι α) := ⟨⟨0,0⟩⟩

@[simp] theorem base_zero [Zero E] : (0 : Canopy E ι α).base = 0 := rfl
@[simp] theorem tree_zero [Zero E] : (0 : Canopy E ι α).tree = 0 := rfl

section
variable [SMul ℝ E]

instance : SMul ℝ (Canopy E ι α) :=
  ⟨fun c x => ⟨c • x.base, x.tree.mapRange _ (Branch.smul_zero c)⟩⟩

@[simp] theorem base_smul (c : ℝ) (x : Canopy E ι α) : (c • x).base = c • x.base := rfl
@[simp] theorem tree_smul (c : ℝ) (x : Canopy E ι α) (i : ι) :
    (c • x).tree i = c • x.tree i := rfl

end

variable [MetricSpace E]

instance : Dist (Canopy E ι α) :=
  ⟨fun x y => √(dist x.base y.base ^ 2 + ∑ᶠ i, dist (x.tree i) (y.tree i) ^ 2)⟩

theorem dist_finset {x y : Canopy E ι α} {s : Finset ι}
    (hx : x.tree.support ⊆ s) (hy : y.tree.support ⊆ s) :
    dist x y = √(dist x.base y.base ^ 2 + ∑ i ∈ s, dist (x.tree i) (y.tree i) ^ 2) := by
  change √(_ + ∑ᶠ i, _) = _
  rw [finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra h
  have ax : x.tree i = 0 := Finsupp.notMem_support_iff.mp (mt (@hx i) h)
  have ay : y.tree i = 0 := Finsupp.notMem_support_iff.mp (mt (@hy i) h)
  exact hi (by simp [ax, ay])


theorem dist_prod_pi {κ Y : Type} [Fintype κ] [MetricSpace Y]
    (x y : WithLp 2 (E × PiLp 2 (fun _ : κ => Y))) :
    dist x y = √(dist x.fst y.fst ^ 2 + ∑ i, dist (x.snd i) (y.snd i) ^ 2) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [WithLp.prod_dist_eq_add hp, PiLp.dist_eq_sum hp]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private def trunc (s : Finset ι) (x : Canopy E ι α) :
    WithLp 2 (E × PiLp 2 (fun _ : s => Branch α)) :=
  WithLp.toLp _ (x.base, WithLp.toLp _ fun i => x.tree i)

private theorem dist_trunc {x y : Canopy E ι α} {s : Finset ι}
    (hx : x.tree.support ⊆ s) (hy : y.tree.support ⊆ s) :
    dist x y = dist (trunc s x) (trunc s y) := by
  rw [dist_finset hx hy, dist_prod_pi,
    ← s.sum_attach]
  rfl

instance : MetricSpace (Canopy E ι α) where
  dist_self x := by rw [dist_trunc (s := x.tree.support) (by rfl) (by rfl), dist_self]
  dist_comm x y := by
    classical
    let s := x.tree.support ∪ y.tree.support
    have hx : x.tree.support ⊆ s := Finset.subset_union_left
    have hy : y.tree.support ⊆ s := Finset.subset_union_right
    rw [dist_trunc hx hy, dist_trunc hy hx, dist_comm]
  dist_triangle x y z := by
    classical
    let s := x.tree.support ∪ y.tree.support ∪ z.tree.support
    have hx : x.tree.support ⊆ s :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hy : y.tree.support ⊆ s :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have hz : z.tree.support ⊆ s := Finset.subset_union_right
    rw [dist_trunc hx hz, dist_trunc hx hy, dist_trunc hy hz]
    apply dist_triangle
  eq_of_dist_eq_zero {x y} h := by
    classical
    let s := x.tree.support ∪ y.tree.support
    have hx : x.tree.support ⊆ s := Finset.subset_union_left
    have hy : y.tree.support ⊆ s := Finset.subset_union_right
    rw [dist_trunc hx hy, dist_eq_zero] at h
    apply Canopy.ext (congrArg (fun u => u.ofLp.1) h)
    ext i
    by_cases hi : i ∈ s
    · exact congrArg (fun u => u.ofLp.2 ⟨i, hi⟩) h
    · rw [Finsupp.notMem_support_iff.mp (mt (@hx i) hi),
        Finsupp.notMem_support_iff.mp (mt (@hy i) hi)]

theorem dist_sq (x y : Canopy E ι α) :
    dist x y ^ 2 = dist x.base y.base ^ 2 + ∑ᶠ i, dist (x.tree i) (y.tree i) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (finsum_nonneg fun _ => sq_nonneg _))

end Canopy
end OAI.CategoryTheory.Langlands
