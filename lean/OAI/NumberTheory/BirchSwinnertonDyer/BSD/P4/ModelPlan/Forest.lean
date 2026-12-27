module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plan
import Mathlib.Analysis.Real.Cardinality


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan

open P2 Function

variable {I : Type}

/-- Configurations of blocks with two spares. -/
structure Trio (M : ModelPlan) (B A : AxBlock ℝ I) (Y Z : AxBlock ℝ Unit) : Prop where
  allows : M.Allows B
  allowsA : M.Allows A
  allowsY : M.Allows Y
  allowsZ : M.Allows Z
  subA : A.Sub (.refl I) B
  subY : Y.s ⊆ B.s
  subZ : Z.s ⊆ B.s
  disjointAY : Disjoint A.s Y.s
  disjointAZ : Disjoint A.s Z.s
  disjointYZ : Disjoint Y.s Z.s

/-- Cluster family over axes from a plan (ignoring its alphabet and costs). -/
structure Forest (M : ModelPlan) where
  index : Type
  size : ℝ ↪ index
  label : index × ℕ ↪ M.axes

namespace Forest

variable {M N P : ModelPlan}

open Cardinal in
private theorem enough : Nonempty (ℝ × ℕ ↪ ℝ) := by
  show #(ℝ × ℕ) ≤ #ℝ
  simp

instance : Nonempty (Forest M) :=
  ⟨⟨ℝ, .refl _, enough.some.trans M.continuum.some⟩⟩

variable (F : Forest M)

def head : F.index ↪ ℝ where
  toFun i := F.label (i,0)
  inj' _ _ h := congrArg Prod.fst (F.label.injective (Subtype.ext h))

def axes : Set ℝ := Set.range F.head

def cluster (i : F.index) : Set ℝ := ⋃ n, M.pool (F.label (i,n))

open Classical in
def pool (x : ℝ) : Set ℝ :=
  if h : x ∈ Set.range F.head then F.cluster h.choose else {x}

theorem pool_head (i : F.index) : F.pool (F.head i) = F.cluster i := by
  have h : F.head i ∈ Set.range F.head := ⟨i, rfl⟩
  rw [pool, _root_.dite_eq_left h, F.head.injective h.choose_spec]

theorem pool_subset {x : ℝ} (h : x ∈ F.axes) :
    M.pool x ⊆ F.pool x := by
  obtain ⟨i, rfl⟩ := h
  rw [pool_head]
  exact Set.subset_iUnion (fun n => M.pool (F.label (i,n))) 0

/-- Forest combined with any template plan for alphabet, cost, exactness. -/
def plan (N : ModelPlan) : ModelPlan := { N with
  axes := F.axes
  continuum := ⟨F.size.trans (F.head.codRestrict F.axes fun i => ⟨i, rfl⟩)⟩
  pool := F.pool
  mem_pool := by
    intro x
    by_cases h : x ∈ Set.range F.head
    · exact F.pool_subset h (M.mem_pool x)
    · simp [pool, h]
  countable_pool := by
    intro x
    unfold pool
    split
    · exact Set.countable_iUnion (fun n => M.countable_pool _)
    · exact Set.countable_singleton _
  pairwise := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    change Disjoint (F.pool _) (F.pool _)
    rw [pool_head, pool_head]
    unfold cluster
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro n m
    refine M.pool_disjoint (F.label _).property (F.label _).property ?_
    intro e
    have : i = j := congrArg Prod.fst (F.label.injective (Subtype.ext e))
    exact h (congrArg _ this)
}

theorem axes_subset : F.axes ⊆ M.axes := by
  rintro _ ⟨i, rfl⟩
  exact (F.label (i,0)).property

theorem allows {B : AxBlock ℝ I} (h : (F.plan N).Allows B) : M.Allows B :=
  ⟨fun k => F.axes_subset (h.mem k),
    fun k => (F.pool_subset (h.mem k)).trans (h.pool k)⟩

theorem allows_plan {B : AxBlock ℝ I} (h : (F.plan N).Allows B) : (F.plan P).Allows B :=
  ⟨h.mem, h.pool⟩

def code : (F.index × Fin 3) × ℕ ↪ F.index × ℕ where
  toFun x := (x.1.1, 3*x.2 + x.1.2.val)
  inj' := by
    rintro ⟨⟨i,u⟩,m⟩ ⟨⟨j,v⟩,n⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    change 3*m + u.val = 3*n + v.val at h'
    have : m = n := by omega
    have : u = v := by omega
    subst_vars; rfl

def drill : Forest M where
  index := F.index × Fin 3
  size := F.size.trans ⟨fun i => (i,0), fun _ _ h => congrArg Prod.fst h⟩
  label := F.code.trans F.label

def branch (i : F.index) (u : Fin 3) : ℝ := F.drill.head (i,u)

theorem branch_zero (i : F.index) : F.branch i 0 = F.head i := rfl

theorem branch_mem (i : F.index) (u : Fin 3) : F.branch i u ∈ F.drill.axes :=
  ⟨(i,u), rfl⟩

theorem branch_ne {u v : Fin 3} (h : u ≠ v) (i j : F.index) :
    F.branch i u ≠ F.branch j v :=
  fun e => h (congrArg Prod.snd (F.drill.head.injective e))

theorem branch_out {u : Fin 3} (hu : u ≠ 0) (i : F.index) :
    F.branch i u ∉ F.axes := by
  rintro ⟨j, e⟩
  exact F.branch_ne hu i j e.symm

theorem branch_pool (i : F.index) (u : Fin 3) :
    F.drill.pool (F.branch i u) ⊆ F.pool (F.head i) := by
  rw [pool_head, branch, pool_head]
  exact Set.iUnion_subset fun n =>
    Set.subset_iUnion (fun m => M.pool (F.label (i,m))) (3*n + u.val)

theorem drill_axes : F.axes ⊆ F.drill.axes := by
  rintro _ ⟨i, rfl⟩
  exact F.branch_mem i 0

theorem drill_pool {x : ℝ} (hx : x ∈ F.axes) : F.drill.pool x ⊆ F.pool x := by
  obtain ⟨i, rfl⟩ := hx
  exact F.branch_pool i 0

theorem allows_drill {B : AxBlock ℝ I} (h : (F.plan N).Allows B) :
    (F.drill.plan P).Allows B :=
  ⟨fun k => F.drill_axes (h.mem k),
    fun k => (F.drill_pool (h.mem k)).trans (h.pool k)⟩

/-- Any allowed block with a designated axis accommodates an active copy
of its axes and two spare unary blocks in the drilled plan. -/
theorem trio {B : AxBlock ℝ I} (h : (F.plan N).Allows B) (x : I) :
    ∃ A Y Z, (F.drill.plan P).Trio B A Y Z := by
  let D := F.drill.plan P
  let A := D.block B.k
  have hD : D.Allows B := F.allows_drill h
  obtain ⟨i, ei⟩ := h.mem x
  change F.head i = B.k x at ei
  let Y (u : Fin 3) : AxBlock ℝ Unit :=
    { k := ⟨fun _ => F.branch i u, fun _ _ _ => Subsingleton.elim ..⟩
      s := D.pool (F.branch i u)
      mem := fun _ => D.mem_pool _ }
  have ok u : D.Allows (Y u) := ⟨fun _ => F.branch_mem i u, fun _ => Set.Subset.rfl⟩
  have sub u : (Y u).s ⊆ B.s := by
    refine (F.branch_pool i u).trans ?_
    rw [ei]
    exact h.pool x
  have dis {u : Fin 3} (hu : u ≠ 0) : Disjoint A.s (Y u).s := by
    apply Set.disjoint_left.mpr
    intro z hz hy
    obtain ⟨_, ⟨y,rfl⟩, hz⟩ := D.mem_spread.mp hz
    have ne : B.k y ≠ F.branch i u :=
      fun e => F.branch_out hu i (e ▸ h.mem y)
    exact Set.disjoint_left.mp
      (D.pool_disjoint (hD.mem y) (F.branch_mem i u) ne) hz hy
  exact ⟨A, Y 1, Y 2, hD, D.allows_block hD.mem, ok 1, ok 2,
    hD.block_sub, sub 1, sub 2, dis (by decide), dis (by decide),
    D.pool_disjoint (F.branch_mem i 1) (F.branch_mem i 2) (F.branch_ne (by decide) i i)⟩

theorem trio_base {B : AxBlock ℝ I} (h : (F.plan N).Allows B) (x : I) :
    ∃ A Y Z, M.Trio B A Y Z := by
  obtain ⟨A,Y,Z,t⟩ := F.trio (P := M) h x
  exact ⟨A,Y,Z, F.drill.allows t.allows, F.drill.allows t.allowsA,
    F.drill.allows t.allowsY, F.drill.allows t.allowsZ, t.subA,
    t.subY, t.subZ, t.disjointAY, t.disjointAZ, t.disjointYZ⟩

end Forest

def Spare (M : ModelPlan) (B : AxBlock ℝ Unit) : Prop :=
  ∃ A Y Z, M.Trio B A Y Z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan
