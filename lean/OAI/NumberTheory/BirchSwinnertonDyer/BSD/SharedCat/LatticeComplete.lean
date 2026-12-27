module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice

import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.SharedCat

variable {X ι : Type*}

section

variable [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

theorem bddAbove_size (f : ι → X) : BddAbove (Set.range fun i => size (f i)) := by
  use size (⊤ : X)
  rintro _ ⟨i, rfl⟩
  exact size_mono le_top

theorem bddBelow_size (f : ι → X) : BddBelow (Set.range fun i => size (f i)) := by
  use 0
  rintro _ ⟨i, rfl⟩
  exact size_nonneg _

theorem LengthLattice.cauchy_map_of_monotone [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} (hf : Monotone f) : Cauchy (map f atTop) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ j, size (f j)) (half_pos hε))
  refine ⟨_, image_mem_map (mem_atTop i), ?_⟩
  rintro _ ⟨j, hj : i ≤ j, rfl⟩ _ ⟨k, hk : i ≤ k, rfl⟩
  apply (dist_triangle (f j) (f i) (f k)).trans_lt
  rw [dist_comm (f i), dist_eq_size_sub (hf hj), dist_eq_size_sub (hf hk)]
  linarith [le_ciSup (bddAbove_size f) j, le_ciSup (bddAbove_size f) k]

variable [CompleteSpace X]

theorem LengthLattice.exists_limit_of_monotone [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {f : ι → X} (hf : Monotone f) :
    ∃ x, IsLUB (Set.range f) x ∧ Tendsto f atTop (𝓝 x) := by
  have h : ∃ x, Tendsto f atTop (𝓝 x) :=
    cauchy_iff_exists_le_nhds.mp (cauchy_map_of_monotone hf)
  obtain ⟨x, hx⟩ := h
  exact ⟨x, isLUB_of_tendsto_atTop hf hx, hx⟩

instance (priority := 90) LengthLattice.instSupConvergenceClass : SupConvergenceClass X where
  tendsto_coe_atTop_isLUB x s hx := by
    by_cases hc : (atTop (α := s)) = ⊥
    · simp [hc]
    obtain ⟨_, _⟩ := atTop_neBot_iff.mp ⟨hc⟩
    obtain ⟨y, hy, h⟩ := exists_limit_of_monotone
      (show Monotone (fun z : s => (z : X)) from fun _ _ hz => hz)
    rw [Subtype.range_coe] at hy
    exact hx.unique hy ▸ h

instance (priority := 90) LengthLattice.instInfConvergenceClass : InfConvergenceClass X where
  tendsto_coe_atBot_isGLB := (@instSupConvergenceClass Xᵒᵈ _ _ _ _ _).tendsto_coe_atTop_isLUB

theorem LengthLattice.exists_limit_finset_sup (f : ι → X) :
    ∃ x, IsLUB (Set.range f) x ∧ Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 x) := by
  classical
  have hm : Monotone (fun s : Finset ι => s.sup f) := fun _ _ h => Finset.sup_mono h
  obtain ⟨x, hx, hx'⟩ := exists_limit_of_monotone hm
  refine ⟨x, ⟨?_, ?_⟩, hx'⟩
  · rintro _ ⟨i, rfl⟩
    exact hx.1 ⟨{i}, Finset.sup_singleton⟩
  · intro z hz
    apply hx.2
    rintro _ ⟨s, rfl⟩
    exact Finset.sup_le fun i _ => hz (Set.mem_range_self i)

theorem LengthLattice.exists_isLUB (s : Set X) : ∃ x, IsLUB s x := by
  obtain ⟨x, hx, _⟩ := exists_limit_finset_sup (fun z : s => (z : X))
  rw [Subtype.range_coe] at hx
  exact ⟨x, hx⟩

/-- Construct complete lattice structure (not an instance in this generality). -/
@[instance_reducible]
def LengthLattice.completeLattice : CompleteLattice X :=
  completeOfLubs exists_isLUB

end

section

variable {Y : Type*}
variable [CompleteLattice X] [TopologicalSpace X]
variable [ConditionallyCompleteLattice Y] [TopologicalSpace Y] [OrderClosedTopology Y]

theorem map_iSup_directed [SupConvergenceClass X] {f : X → Y}
    (hm : Monotone f) (hc : Continuous f)
    [Nonempty ι] {g : ι → X} (hg : Directed (· ≤ ·) g) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  let : Preorder ι := Preorder.lift g
  have : IsDirectedOrder ι := ⟨hg⟩
  have hg' : Monotone g := fun _ _ h => h
  have h := (hc.tendsto _).comp (tendsto_atTop_iSup hg')
  exact (isLUB_of_tendsto_atTop (hm.comp hg') h).ciSup_eq.symm

theorem map_iInf_directed [InfConvergenceClass X] {f : X → Y}
    (hm : Monotone f) (hc : Continuous f)
    [Nonempty ι] {g : ι → X} (hg : Directed (· ≥ ·) g) :
    f (⨅ i, g i) = ⨅ i, f (g i) := by
  let : Preorder ι := Preorder.lift (OrderDual.toDual ∘ g)
  have : IsDirectedOrder ι := ⟨hg⟩
  have hg' : Antitone g := fun _ _ h => h
  have h := (hc.tendsto _).comp (tendsto_atTop_iInf hg')
  exact (isGLB_of_tendsto_atTop (hm.comp_antitone hg') h).ciInf_eq.symm

end

variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

theorem tendsto_finset_sup (f : ι → X) :
    Tendsto (fun s : Finset ι => s.sup f) atTop (𝓝 (⨆ i, f i)) := by
  obtain ⟨x, hx, hx'⟩ := LengthLattice.exists_limit_finset_sup f
  exact hx.unique isLUB_iSup ▸ hx'

theorem tendsto_finset_inf (f : ι → X) :
    Tendsto (fun s : Finset ι => s.inf f) atTop (𝓝 (⨅ i, f i)) :=
  tendsto_finset_sup (X := Xᵒᵈ) f

theorem size_iSup [Nonempty ι] {f : ι → X} (hf : Directed (· ≤ ·) f) :
    size (⨆ i, f i) = ⨆ i, size (f i) :=
  map_iSup_directed size_mono continuous_size hf

theorem size_iInf [Nonempty ι] {f : ι → X} (hf : Directed (· ≥ ·) f) :
    size (⨅ i, f i) = ⨅ i, size (f i) :=
  map_iInf_directed size_mono continuous_size hf

theorem size_iSup_finset (f : ι → X) :
    size (⨆ i, f i) = ⨆ s : Finset ι, size (s.sup f) := by
  classical
  symm
  apply IsLUB.ciSup_eq
  exact isLUB_of_tendsto_atTop (fun _ _ h => size_mono (Finset.sup_mono h))
    ((continuous_size.tendsto _).comp (tendsto_finset_sup f))

theorem size_iInf_finset (f : ι → X) :
    size (⨅ i, f i) = ⨅ s : Finset ι, size (s.inf f) := by
  classical
  symm
  apply IsGLB.ciInf_eq
  exact isGLB_of_tendsto_atTop (fun _ _ h => size_mono (Finset.inf_mono h))
    ((continuous_size.tendsto _).comp (tendsto_finset_inf f))

theorem LengthLattice.inf_iSup (x : X) {f : ι → X} (hf : Directed (· ≤ ·) f) :
    x ⊓ (⨆ i, f i) = ⨆ i, x ⊓ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [iSup_of_empty, inf_bot_eq]
  exact map_iSup_directed (f := (x ⊓ ·))
    (fun _ _ h => inf_le_inf le_rfl h) (continuous_const.inf continuous_id') hf

theorem LengthLattice.sup_iInf (x : X) {f : ι → X} (hf : Directed (· ≥ ·) f) :
    x ⊔ (⨅ i, f i) = ⨅ i, x ⊔ f i :=
  LengthLattice.inf_iSup (X := Xᵒᵈ) x hf

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
