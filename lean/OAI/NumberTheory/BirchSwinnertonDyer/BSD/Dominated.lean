module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Dominated convergence

The mixed-selection lemma (proved by a disjoint intervals argument)
permits using summability from graded decay to immediately deduce
uniform summability and interchange limits.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD

variable {A : Type*} [AddCommGroup A] [UniformSpace A] [IsUniformAddGroup A]
  {ι J : Type*} {F : ι → J → A}

theorem vanishing_of_summable_mixed
    (h : ∀ r : J → ι, Summable (fun j => F (r j) j))
    {U : Set A} (hU : U ∈ 𝓝 0) :
    ∃ s : Finset J, ∀ t : Finset J, Disjoint t s → ∀ i, ∑ j ∈ t, F i j ∈ U := by
  classical
  by_contra! hc
  have hc' (s : Finset J) : ∃ t : Finset J, ∃ i, Disjoint t s ∧ ∑ j ∈ t, F i j ∉ U := by
    obtain ⟨t,hd,i,hi⟩ := hc s
    exact ⟨t,i,hd,hi⟩
  choose t i hd hi using hc'
  let s (n : ℕ) : Finset J := Nat.rec ∅ (fun _ s => s ∪ t s) n
  have hs : Monotone s := monotone_nat_of_le_succ (fun n => Finset.subset_union_left)
  have dis {n m : ℕ} (hnm : n < m) : Disjoint (t (s m)) (t (s n)) :=
    (hd _).mono_right (le_trans Finset.subset_union_right (hs (show n+1 ≤ m from hnm)))
  let a (j : J) := if h : ∃ n, j ∈ t (s n) then h.choose else 0
  have ha {n j} (hj : j ∈ t (s n)) : a j = n := by
    have h : ∃ n, j ∈ t (s n) := ⟨_, hj⟩
    rw [show a j = h.choose from _root_.dite_eq_left h]
    exact le_antisymm
      (le_of_not_gt (fun e => Finset.disjoint_left.mp (dis e) h.choose_spec hj))
      (le_of_not_gt (fun e => Finset.disjoint_left.mp (dis e) hj h.choose_spec))
  obtain ⟨z,hz⟩ := (h (fun j => i (s (a j)))).vanishing hU
  let n := z.sup a + 1
  have he : Disjoint (t (s n)) z :=
    Finset.disjoint_left.mpr fun _ hj hj' =>
      Nat.not_succ_le_self _ ((ha hj).symm.le.trans (Finset.le_sup hj'))
  apply hi (s n)
  convert hz _ he using 1
  exact Finset.sum_congr rfl fun j hj => by rw [ha (n := n) hj]

/-- Unconditional summability allowing arbitrary index-dependent
choices implies uniform convergence. -/
theorem uniform_of_summable_mixed
    (h : ∀ r : J → ι, Summable (fun j => F (r j) j)) :
    TendstoUniformly (fun s : Finset J => fun i => ∑ j ∈ s, F i j)
      (fun i => ∑' j, F i j) atTop := by
  classical
  intro D hD
  rw [uniformity_eq_comap_nhds_zero_swapped] at hD
  obtain ⟨U,hU,hD⟩ := hD
  obtain ⟨V,hV,hc,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨s,hs⟩ := vanishing_of_summable_mixed h hV
  filter_upwards [eventually_ge_atTop s] with t ht i
  apply hD
  apply hVU
  have hF : Tendsto (fun r : Finset J => ∑ j ∈ r, F i j) atTop (𝓝 (∑' j, F i j)) :=
    (h (fun _ => i)).hasSum
  refine hc.mem_of_tendsto (hF.sub_const (∑ j ∈ t, F i j)) ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  rw [← Finset.sum_sdiff_eq_sub hr]
  exact hs _ (Finset.disjoint_left.mpr
    (fun _ hj hk => (Finset.mem_sdiff.mp hj).2 (ht hk))) i

variable [CompleteSpace A] {l : Filter ι} {g : J → A}

theorem summable_lim_of_summable_mixed [l.NeBot]
    (h : ∀ r : J → ι, Summable (fun j => F (r j) j))
    (hg : ∀ j, Tendsto (fun i => F i j) l (𝓝 (g j))) :
    Summable g := by
  refine summable_iff_vanishing.mpr fun U hU => ?_
  obtain ⟨V,hV,hc,hVU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨s,hs⟩ := vanishing_of_summable_mixed h hV
  exact ⟨s, fun t ht => hVU (hc.mem_of_tendsto (tendsto_finsetSum t (fun j _ => hg j))
    (Eventually.of_forall (hs t ht)))⟩

/-- Exchange of limits under a mixed-selection summability hypothesis. -/
theorem tendsto_tsum_of_summable_mixed
    (h : ∀ r : J → ι, Summable (fun j => F (r j) j))
    (hg : ∀ j, Tendsto (fun i => F i j) l (𝓝 (g j))) :
    Tendsto (fun i => ∑' j, F i j) l (𝓝 (∑' j, g j)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  exact (uniform_of_summable_mixed h).tendsto_of_eventually_tendsto
    (L := fun s => ∑ j ∈ s, g j)
    (Eventually.of_forall (fun s => tendsto_finsetSum s (fun j _ => hg j)))
    (summable_lim_of_summable_mixed h hg).hasSum

end BSD

namespace BSD.P3.Vol

open CategoryTheory BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y : C}
    {ι J : Type*} {F : ι → J → (X ⟶ Y)} {l : Filter ι} {g : J → (X ⟶ Y)}

/-- Bound on a single graded list implies convergence. -/
theorem Weight.summable_single (G : Grading (fun _ : Unit => 0) (fun _ => J))
    (hg : Weight (fun j => ell (G.deg () j)) (fun j => -(G.deg () j : ℝ)) g) :
    Summable g := by
  refine Weight.summable (C := fun _ => C) (X := fun _ => X) (Y := fun _ => Y)
    (w := fun _ => 0) (F := fun _ => g) G ?_ ()
  unfold Grading.param Grading.decay
  simpa only [abs_zero, zero_add, zero_sub] using hg.reindex (fun x : Σ _ : Unit, J => x.2)

/-- Dominated convergence from a uniform graded bound. -/
theorem Weight.tendsto_tsum (G : Grading (fun _ : Unit => 0) (fun _ => J))
    (h : Weight (fun x : ι × J => ell (G.deg () x.2)) (fun x => -(G.deg () x.2 : ℝ))
      (fun x => F x.1 x.2))
    (hg : ∀ j, Tendsto (fun i => F i j) l (𝓝 (g j))) :
    Tendsto (fun i => ∑' j, F i j) l (𝓝 (∑' j, g j)) :=
  tendsto_tsum_of_summable_mixed
    (fun r => Weight.summable_single G (h.reindex (fun j => (r j,j)))) hg

theorem Weight.tendsto_tsum_nat {F : ι → ℕ → (X ⟶ Y)} {g : ℕ → (X ⟶ Y)}
    (h : Weight (fun x : ι × ℕ => ell x.2) (fun x => -(x.2 : ℝ)) (fun x => F x.1 x.2))
    (hg : ∀ j, Tendsto (fun i => F i j) l (𝓝 (g j))) :
    Tendsto (fun i => ∑' j, F i j) l (𝓝 (∑' j, g j)) :=
  Weight.tendsto_tsum (Grading.nat _) h hg

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
