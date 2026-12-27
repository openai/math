module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import Mathlib.Data.Rat.Encodable
import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Closure of countably complete sublattices

* With a strictly monotone real score (e.g. gap lattice), joins and meets
  require only countably many terms.
* In a complete gap lattice, a subset stable under nonempty countable
  meets and joins is metrically closed.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology

section Countable

variable {X : Type*} [CompleteLattice X] {ι : Type*} {score : X → ℝ}

lemma StrictMono.exists_countable_iSup_eq (hs : StrictMono score) (f : ι → X) :
    ∃ s : Set ι, s.Countable ∧ (⨆ i ∈ s, f i) = ⨆ i, f i := by
  let g (s : Set ι) := ⨆ i ∈ s, f i
  have hg : Monotone g := fun _ _ h ↦ iSup₂_mono' fun i hi ↦ ⟨i, h hi, le_rfl⟩
  let Q := {q : ℚ // ∃ s : Set ι, s.Countable ∧ (q:ℝ) < score (g s)}
  choose t ht hq using fun q : Q ↦ q.property
  let s := ⋃ q, t q
  have hcs : s.Countable := countable_iUnion ht
  refine ⟨s, hcs, le_antisymm (iSup₂_le fun i _ ↦ le_iSup f i) ?_⟩
  refine iSup_le fun i ↦ ?_
  by_contra hi
  have h : g s < g (insert i s) := lt_of_le_not_ge
    (hg (subset_insert _ _)) (fun h ↦ hi ((le_iSup₂ (f := fun j (_ : j ∈ insert i s) ↦ f j)
      i (mem_insert _ _)).trans h))
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (hs h)
  let r : Q := ⟨q, _, hcs.insert i, h₂⟩
  exact (hq r).not_ge ((hs.monotone (hg (subset_iUnion t r))).trans h₁.le)

lemma StrictMono.exists_countable_iInf_eq (hs : StrictMono score) (f : ι → X) :
    ∃ s : Set ι, s.Countable ∧ (⨅ i ∈ s, f i) = ⨅ i, f i :=
  StrictMono.exists_countable_iSup_eq (score := fun x : Xᵒᵈ ↦ -score x)
    (fun _ _ h ↦ neg_lt_neg (hs h)) f

end Countable

namespace BSD.SharedCat.LengthLattice
variable {X ι : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]

lemma exists_countable_iSup_eq (f : ι → X) :
    ∃ s : Set ι, s.Countable ∧ (⨆ i ∈ s, f i) = ⨆ i, f i :=
  StrictMono.exists_countable_iSup_eq size_strictMono f

lemma exists_countable_iInf_eq (f : ι → X) :
    ∃ s : Set ι, s.Countable ∧ (⨅ i ∈ s, f i) = ⨅ i, f i :=
  StrictMono.exists_countable_iInf_eq size_strictMono f

variable [CompleteSpace X]

lemma dist_iSup_le (f g : ι → X) (h : Summable fun i ↦ dist (f i) (g i)) :
    dist (⨆ i, f i) (⨆ i, g i) ≤ ∑' i, dist (f i) (g i) :=
  le_of_tendsto_of_tendsto' ((tendsto_finset_sup f).dist (tendsto_finset_sup g))
    h.hasSum (fun t ↦ dist_finset_sup_le t f g)

lemma dist_iInf_le (f g : ι → X) (h : Summable fun i ↦ dist (f i) (g i)) :
    dist (⨅ i, f i) (⨅ i, g i) ≤ ∑' i, dist (f i) (g i) :=
  dist_iSup_le (X := Xᵒᵈ) f g h

lemma iInf_iSup_eq (f : ℕ → X) (x : X) (h : Summable fun i ↦ dist x (f i)) :
    (⨅ n, ⨆ k, f (k+n)) = x := by
  have ha : Antitone (fun n ↦ ⨆ k, f (k+n)) := by
    intro a b hab
    apply iSup_le
    intro k
    rw [show k+b = k+(b-a)+a by omega]
    exact le_iSup (fun k ↦ f (k+a)) _
  apply Eq.symm
  apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.dist (tendsto_atTop_iInf ha))
    (tendsto_sum_nat_add (fun i ↦ dist x (f i)))
  intro n
  simpa using dist_iSup_le (fun _ ↦ x) (fun i ↦ f (i+n)) ((summable_nat_add_iff n).mpr h)

lemma iSup_iInf_eq (f : ℕ → X) (x : X) (h : Summable fun i ↦ dist x (f i)) :
    (⨆ n, ⨅ k, f (k+n)) = x :=
  iInf_iSup_eq (X := Xᵒᵈ) f x h

lemma isClosed (s : Set X)
    (hs : ∀ f : ℕ → X, (∀ n, f n ∈ s) → (⨆ n, f n) ∈ s)
    (hi : ∀ f : ℕ → X, (∀ n, f n ∈ s) → (⨅ n, f n) ∈ s) : IsClosed s := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  choose f hf hd using fun n : ℕ ↦ Metric.mem_closure_iff.mp hx ((1/2)^n) (by positivity)
  rw [← iInf_iSup_eq f x (summable_geometric_two.of_nonneg_of_le
    (fun _ ↦ dist_nonneg) fun n ↦ (hd n).le)]
  exact hi _ fun n ↦ hs _ fun k ↦ hf _

end BSD.SharedCat.LengthLattice

end OAI.NumberTheory.BirchSwinnertonDyer
