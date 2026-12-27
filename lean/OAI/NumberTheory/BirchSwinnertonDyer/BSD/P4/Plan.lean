module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PoleHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Block
import Mathlib.Analysis.Real.Cardinality


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.P2

structure ModelPlan where
  /-- Active test axes. -/
  axes : Set ℝ
  continuum : Nonempty (ℝ ↪ axes)
  /-- Dependency pool at each axis. -/
  pool : ℝ → Set ℝ
  mem_pool : ∀ x, x ∈ pool x
  countable_pool : ∀ x, (pool x).Countable
  pairwise : axes.PairwiseDisjoint pool
  alphabet : Set Letter
  cost : Letter → ℝ
  paysCost : ∀ a : Letter, a.poleHeight < cost a
  /-- Whether designated exactness is required. -/
  exact : Prop

namespace ModelPlan

variable (M : ModelPlan)
variable {I : Type} {s t : Set ℝ}

instance : Uncountable M.axes := M.continuum.some.injective.uncountable

theorem not_countable_axes : ¬ M.axes.Countable := not_countable

theorem infinite_axes : M.axes.Infinite := Set.infinite_coe_iff.mp inferInstance

theorem pool_disjoint {x y : ℝ} (hx : x ∈ M.axes) (hy : y ∈ M.axes) (hne : x ≠ y) :
    Disjoint (M.pool x) (M.pool y) :=
  M.pairwise hx hy hne

/-- Supporting axes permitted on a set of test axes. -/
def spread (s : Set ℝ) : Set ℝ := ⋃ x ∈ s, M.pool x

theorem mem_spread {x : ℝ} : x ∈ M.spread s ↔ ∃ y ∈ s, x ∈ M.pool y := by
  simp [spread]

theorem pool_subset_spread {x : ℝ} (hx : x ∈ s) : M.pool x ⊆ M.spread s :=
  fun _ hy => M.mem_spread.mpr ⟨_, hx, hy⟩

theorem subset_spread (s : Set ℝ) : s ⊆ M.spread s :=
  fun x hx => M.pool_subset_spread hx (M.mem_pool x)

theorem spread_subset_iff : M.spread s ⊆ t ↔ ∀ x ∈ s, M.pool x ⊆ t :=
  Set.iUnion₂_subset_iff

theorem spread_mono (h : s ⊆ t) : M.spread s ⊆ M.spread t :=
  M.spread_subset_iff.mpr fun _ hx => M.pool_subset_spread (h hx)

@[simp] theorem spread_empty : M.spread ∅ = ∅ := by simp [spread]

@[simp] theorem spread_singleton (x : ℝ) : M.spread {x} = M.pool x := by simp [spread]

@[simp] theorem spread_union (s t : Set ℝ) :
    M.spread (s ∪ t) = M.spread s ∪ M.spread t :=
  Set.biUnion_union _ _ _

theorem spread_disjoint (hs : s ⊆ M.axes) (ht : t ⊆ M.axes) (hd : Disjoint s t) :
    Disjoint (M.spread s) (M.spread t) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨x, hx, hxz⟩ := M.mem_spread.mp hz
  obtain ⟨y, hy, hyz⟩ := M.mem_spread.mp hz'
  have hne : x ≠ y := by
    rintro rfl
    exact Set.disjoint_left.mp hd hx hy
  exact Set.disjoint_left.mp (M.pool_disjoint (hs hx) (ht hy) hne) hxz hyz

theorem countable_spread (h : s.Countable) : (M.spread s).Countable :=
  h.biUnion fun _ _ => M.countable_pool _

/-- A block on which integral coefficients are modeled. -/
structure Allows (B : AxBlock ℝ I) : Prop where
  mem : ∀ i, B.k i ∈ M.axes
  pool : ∀ i, M.pool (B.k i) ⊆ B.s

/-- Minimal support. -/
def block (k : I ↪ ℝ) : AxBlock ℝ I where
  k := k
  s := M.spread (Set.range k)
  mem i := M.subset_spread _ ⟨i, rfl⟩

@[simp] theorem block_k (k : I ↪ ℝ) : (M.block k).k = k := rfl
@[simp] theorem block_s (k : I ↪ ℝ) : (M.block k).s = M.spread (Set.range k) := rfl

theorem allows_block {k : I ↪ ℝ} (hk : ∀ i, k i ∈ M.axes) : M.Allows (M.block k) :=
  ⟨hk, fun i => M.pool_subset_spread ⟨i, rfl⟩⟩

variable {M} {B : AxBlock ℝ I}

theorem Allows.range_subset (h : M.Allows B) : Set.range B.k ⊆ M.axes :=
  Set.range_subset_iff.mpr h.mem

theorem Allows.spread_subset (h : M.Allows B) : M.spread (Set.range B.k) ⊆ B.s := by
  apply M.spread_subset_iff.mpr
  rintro _ ⟨i, rfl⟩
  exact h.pool i

theorem Allows.block_sub (h : M.Allows B) : (M.block B.k).Sub (.refl _) B :=
  ⟨h.spread_subset, fun _ => rfl⟩

variable (M)

theorem cost_pos (a : Letter) : 0 < M.cost a :=
  a.poleHeight_nonneg.trans_lt (M.paysCost a)

theorem cost_nonneg (a : Letter) : 0 ≤ M.cost a := (M.cost_pos a).le

end ModelPlan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
