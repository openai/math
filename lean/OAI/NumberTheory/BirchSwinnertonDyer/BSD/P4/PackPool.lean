module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

/-!
# Pools of active axes

A supply of disjoint positions for packing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

/-- A pool allocates countably many model axes. Its support includes
their spreads. -/
@[ext] structure Pool (C : Context) where
  axis : ℕ ↪ C.model.axes

namespace Pool

variable {C : Context} (P : Pool C)

/-- Active axes in the pool. -/
def active : Set ℝ := Set.range (fun i => (P.axis i : ℝ))

/-- Support allocated to the pool. -/
def supp : Set ℝ := C.model.spread P.active

lemma axis_mem_active (i) : (P.axis i : ℝ) ∈ P.active := ⟨i,rfl⟩

lemma active_subset : P.active ⊆ C.model.axes := by
  rintro _ ⟨i,rfl⟩
  exact (P.axis i).property

lemma active_subset_supp : P.active ⊆ P.supp := C.model.subset_spread _

lemma pool_subset (i) : C.model.pool (P.axis i) ⊆ P.supp :=
  C.model.pool_subset_spread (P.axis_mem_active i)

lemma countable_active : P.active.Countable := Set.countable_range _

lemma countable_supp : P.supp.Countable := C.model.countable_spread P.countable_active

lemma supp_disjoint {P Q : Pool C} (h : Disjoint P.active Q.active) :
    Disjoint P.supp Q.supp :=
  C.model.spread_disjoint P.active_subset Q.active_subset h

lemma supp_mono {P Q : Pool C} (h : P.active ⊆ Q.active) :
    P.supp ⊆ Q.supp :=
  C.model.spread_mono h

lemma disjoint_supp_iff (s : Set ℝ) :
    Disjoint P.supp s ↔ ∀ i, Disjoint (C.model.pool (P.axis i)) s := by
  constructor
  · exact fun h i => h.mono_left (P.pool_subset i)
  intro h
  refine Set.disjoint_left.mpr (fun x hx => ?_)
  obtain ⟨_,⟨i,rfl⟩,hx⟩ := C.model.mem_spread.mp hx
  exact fun hxs => Set.disjoint_left.mp (h i) hx hxs

def reindex (e : ℕ ↪ ℕ) : Pool C :=
  ⟨e.trans P.axis⟩

@[simp] lemma reindex_axis (e : ℕ ↪ ℕ) (i) :
    (P.reindex e).axis i = P.axis (e i) := rfl

lemma reindex_active (e : ℕ ↪ ℕ) : (P.reindex e).active ⊆ P.active := by
  rintro _ ⟨i,rfl⟩
  exact P.axis_mem_active (e i)

lemma reindex_supp (e : ℕ ↪ ℕ) : (P.reindex e).supp ⊆ P.supp :=
  supp_mono (P.reindex_active e)

def head : C.model.axes := P.axis 0

def tail : Pool C := P.reindex ⟨Nat.succ, Nat.succ_injective⟩

lemma head_mem_active : (P.head : ℝ) ∈ P.active := P.axis_mem_active 0
lemma head_subset : C.model.pool P.head ⊆ P.supp := P.pool_subset 0

@[simp] lemma tail_axis (i) : P.tail.axis i = P.axis (i+1) := rfl

lemma tail_active : P.tail.active ⊆ P.active := P.reindex_active _
lemma tail_supp : P.tail.supp ⊆ P.supp := P.reindex_supp _

lemma disjoint_head_tail : Disjoint (C.model.pool P.head) P.tail.supp := by
  apply Disjoint.symm
  rw [disjoint_supp_iff]
  intro i
  refine C.model.pool_disjoint (P.tail.axis i).property P.head.property fun he => ?_
  exact Nat.succ_ne_zero i (P.axis.injective (Subtype.ext he))

/-- Trial supply, still a whole pool for each trial. -/
def sub (k : ℕ) : Pool C :=
  P.reindex ⟨Nat.pair k, fun _ _ h => (Nat.pair_eq_pair.mp h).2⟩

/-- Main axis on trial k. -/
def root (k : ℕ) : C.model.axes := (P.sub k).head

lemma sub_active (k) : (P.sub k).active ⊆ P.active := P.reindex_active _
lemma sub_supp (k) : (P.sub k).supp ⊆ P.supp := P.reindex_supp _

@[simp] lemma sub_axis (k i) : (P.sub k).axis i = P.axis (Nat.pair k i) := rfl

lemma sub_disjoint {k l} (h : k ≠ l) :
    Disjoint (P.sub k).supp (P.sub l).supp := by
  apply supp_disjoint
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hji⟩
  simp only [sub_axis] at hji
  exact h (Nat.pair_eq_pair.mp (P.axis.injective (Subtype.ext hji.symm))).1

lemma root_mem_active (k) : (P.root k : ℝ) ∈ P.active :=
  P.sub_active k (P.sub k).head_mem_active

lemma root_sub (k) : C.model.pool (P.root k) ⊆ (P.sub k).supp :=
  (P.sub k).head_subset

lemma root_subset (k) : C.model.pool (P.root k) ⊆ P.supp :=
  (P.root_sub k).trans (P.sub_supp k)

variable (C)

/-- Allocate a pool within any infinite set of active axes. -/
lemma exists_within {s : Set ℝ} (hs : s ⊆ C.model.axes) (hi : s.Infinite) :
    ∃ P : Pool C, P.active ⊆ s := by
  let e : s ↪ C.model.axes := ⟨fun x => ⟨x,hs x.2⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun x : C.model.axes => (x : ℝ)) h)⟩
  refine ⟨⟨(hi.natEmbedding s).trans e⟩, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (hi.natEmbedding s i).property

lemma countable_blocked {s : Set ℝ} (hs : s.Countable) :
    {x ∈ C.model.axes | ¬Disjoint (C.model.pool x) s}.Countable := by
  let f y := {x ∈ C.model.axes | y ∈ C.model.pool x}
  have sub y : (f y).Subsingleton :=
    fun _ hx _ hz => by
      by_contra ne
      exact Set.disjoint_left.mp (C.model.pool_disjoint hx.1 hz.1 ne) hx.2 hz.2
  refine Set.Countable.mono ?_ (hs.biUnion fun y _ => (sub y).countable)
  intro x hx
  obtain ⟨y, hy, hys⟩ := Set.not_disjoint_iff.mp hx.2
  exact Set.mem_iUnion₂.mpr ⟨y,hys,hx.1,hy⟩

/-- Allocate fresh, avoiding countably many prescribed support axes. -/
lemma exists_disjoint {s : Set ℝ} (hs : s.Countable) :
    ∃ P : Pool C, Disjoint P.supp s := by
  let t := {x ∈ C.model.axes | Disjoint (C.model.pool x) s}
  have hi : t.Infinite := by
    intro hf
    refine C.model.not_countable_axes (Set.Countable.mono ?_
      (hf.countable.union (countable_blocked C hs)))
    intro x hx
    by_cases h : Disjoint (C.model.pool x) s
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  obtain ⟨P,hP⟩ := exists_within C (fun _ hx => hx.1) hi
  exact ⟨P, (P.disjoint_supp_iff s).mpr fun i => (hP (P.axis_mem_active i)).2⟩

instance : Nonempty (Pool C) :=
  (exists_disjoint C Set.countable_empty).nonempty

end Pool
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
