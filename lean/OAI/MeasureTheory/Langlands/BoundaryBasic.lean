module
public import OAI.MeasureTheory.Langlands.ThinMesh
import OAI.NumberTheory.Langlands.LieCompact

open Set MeasureTheory Topology Filter

/-!
# Working with thin boundaries
-/

public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma isCompact_boundaryTube (C : Set G) (r : ℝ) : IsCompact (boundaryTube C r) := by
  let f : G × LieAlg G → G := fun p => p.1 * (exp p.2)⁻¹
  have hf : Continuous f :=
    continuous_fst.mul (continuous_exp.comp continuous_snd).inv
  have he : boundaryTube C r = f '' (frontier C ×ˢ Metric.closedBall 0 r) := by
    apply Subset.antisymm
    · rintro g ⟨X, hX, hx⟩
      exact ⟨(g * exp X, X), ⟨hx, by simpa⟩, by simp [f]⟩
    · rintro _ ⟨⟨g, X⟩, ⟨hx, hX⟩, rfl⟩
      exact ⟨X, by simpa using hX, by simpa [f]⟩
  rw [he]
  exact (isClosed_frontier.isCompact.prod (isCompact_closedBall ..)).image hf

/-- If a displacement changes membership, the boundary is within reach. -/
lemma boundaryTube_of_change {C : Set G} {g : G} {r : ℝ} (X : LieAlg G) (hX : ‖X‖ ≤ r)
    (h : ¬ (g ∈ C ↔ g * exp X ∈ C)) : g ∈ boundaryTube C r := by
  let f (t : unitInterval) := g * exp ((t : ℝ) • X)
  have hf : Continuous f := continuous_const.mul
    (continuous_exp.comp (continuous_subtype_val.smul continuous_const))
  have h' : ¬ ((0 : unitInterval) ∈ f ⁻¹' C ↔ 1 ∈ f ⁻¹' C) := by simpa [f]
  have hne : frontier (f ⁻¹' C) ≠ ∅ := by
    intro he
    rcases frontier_eq_empty_iff.mp he with e | e <;> simp [e] at h'
  obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hne
  refine ⟨(t : ℝ) • X, le_trans ?_ hX, hf.frontier_preimage_subset C ht⟩
  rw [norm_smul, Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

variable [MeasurableSpace G] [BorelSpace G]
variable {C D : Set G} {B B' γ γ' : ℝ}

namespace ThinBoundary

lemma nonneg (h : ThinBoundary C B γ) : 0 ≤ B := zero_le_one.trans h.one_le

lemma of_bound (hm : MeasurableSet C) (hB : 1 ≤ B) (hγ : 0 < γ)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 →
        (haarProb G).real (boundaryTube C r) ≤ B * r ^ γ) :
    ThinBoundary C B γ := by
  refine ⟨hm, hB, hγ, fun {r} hr => ?_⟩
  rcases le_total r 1 with h'|h'
  · exact h _ hr h'
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      hB (Real.one_le_rpow h' hγ.le))

lemma mono (h : ThinBoundary C B γ) (hB : B ≤ B') : ThinBoundary C B' γ :=
  of_bound h.measurableSet (h.one_le.trans hB) h.pos fun r hr _ =>
    (h.bound hr).trans (mul_le_mul_of_nonneg_right hB (by positivity))

lemma weaken (h : ThinBoundary C B γ) (hpos : 0 < γ') (hle : γ' ≤ γ) :
    ThinBoundary C B γ' :=
  of_bound h.measurableSet h.one_le hpos fun _ hr hr' =>
    (h.bound hr).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr' hle) h.nonneg)

lemma measure_frontier (h : ThinBoundary C B γ) : haarProb G (frontier C) = 0 := by
  suffices (haarProb G).real (frontier C) ≤ 0 from
    (measureReal_eq_zero_iff (by finiteness)).mp (this.antisymm measureReal_nonneg)
  have lim : Tendsto (fun r : ℝ => B * r ^ γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow h.pos.ne'] using
      (tendsto_const_nhds (x := B)).mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          (a := (0:ℝ)) (s := Ioi 0)).rpow_const (Or.inr h.pos.le))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hsub : frontier C ⊆ boundaryTube C r := fun _ hx =>
    ⟨0, by simpa using hr.le, by simpa⟩
  exact (measureReal_mono hsub).trans (h.bound hr)

lemma subset (h : ThinBoundary C B γ) (hm : MeasurableSet D)
    (hs : frontier D ⊆ frontier C) : ThinBoundary D B γ :=
  ⟨hm, h.one_le, h.pos, fun {r} hr => by
    have hu : boundaryTube D r ⊆ boundaryTube C r := by
      rintro g ⟨X, hX, hg⟩; exact ⟨X, hX, hs hg⟩
    exact (measureReal_mono hu).trans (h.bound hr)⟩

lemma closure (h : ThinBoundary C B γ) : ThinBoundary (closure C) B γ :=
  h.subset isClosed_closure.measurableSet frontier_closure_subset

lemma interior (h : ThinBoundary C B γ) : ThinBoundary (interior C) B γ :=
  h.subset isOpen_interior.measurableSet frontier_interior_subset

lemma compl (h : ThinBoundary C B γ) : ThinBoundary Cᶜ B γ :=
  h.subset h.measurableSet.compl (by rw [frontier_compl])

lemma union (h : ThinBoundary C B γ) (h' : ThinBoundary D B' γ) :
    ThinBoundary (C ∪ D) (B + B') γ := by
  refine ⟨h.measurableSet.union h'.measurableSet,
    h.one_le.trans (le_add_of_nonneg_right h'.nonneg), h.pos, fun {r} hr => ?_⟩
  have hs : boundaryTube (C ∪ D) r ⊆ boundaryTube C r ∪ boundaryTube D r := by
    rintro g ⟨X, hX, hg⟩
    exact (frontier_union_subset _ _ hg).imp (fun a => ⟨X, hX, a.1⟩) (fun a => ⟨X, hX, a.2⟩)
  rw [add_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le ..).trans
    (add_le_add (h.bound hr) (h'.bound hr)))

lemma inter (h : ThinBoundary C B γ) (h' : ThinBoundary D B' γ) :
    ThinBoundary (C ∩ D) (B + B') γ := by
  simpa using (h.compl.union h'.compl).compl

lemma of_clopen (hc : IsClopen C) (hγ : 0 < γ) : ThinBoundary C 1 γ := by
  refine ⟨hc.isOpen.measurableSet, le_rfl, hγ, fun {r} hr => ?_⟩
  have he : boundaryTube C r = ∅ := by simp [boundaryTube, hc.frontier_eq]
  rw [he, measureReal_empty]
  positivity

variable {H : Type*} [Group H] [TopologicalSpace H] [IsCompactLie H]
         [MeasurableSpace H] [BorelSpace H]

lemma preimage {c : ℝ} (h : ThinBoundary C B γ) (hc : 1 ≤ c) {f : H → G}
    (hf : Continuous f) (hm : MeasurePreserving f (haarProb H) (haarProb G))
    (hLip : ∀ x X, ∃ Y, ‖Y‖ ≤ c * ‖X‖ ∧ f (x * exp X) = f x * exp Y) :
    ThinBoundary (f ⁻¹' C) (B * c ^ γ) γ := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  refine ⟨h.measurableSet.preimage hf.measurable,
    one_le_mul_of_one_le_of_one_le h.one_le (Real.one_le_rpow hc h.pos.le),
    h.pos, fun {r} hr => ?_⟩
  have hu : boundaryTube (f ⁻¹' C) r ⊆ f ⁻¹' boundaryTube C (c*r) := by
    rintro x ⟨X, hX, hx⟩
    obtain ⟨Y, hY, e⟩ := hLip x X
    exact ⟨Y, hY.trans (mul_le_mul_of_nonneg_left hX hc'.le),
      e ▸ hf.frontier_preimage_subset C hx⟩
  apply (measureReal_mono hu).trans
  rw [hm.measureReal_preimage (isCompact_boundaryTube ..).measurableSet.nullMeasurableSet,
    mul_assoc, ← Real.mul_rpow hc'.le hr.le]
  exact h.bound (mul_pos hc' hr)

lemma mul_left (h : ThinBoundary C B γ) (a : G) :
    ThinBoundary ((a * ·) ⁻¹' C) B γ := by
  simpa using h.preimage (f := (a * ·)) le_rfl (continuous_const.mul continuous_id')
    (measurePreserving_mul_left _ a) (fun _ X => ⟨X, by simp, (mul_assoc ..).symm⟩)

lemma mul_right (h : ThinBoundary C B γ) (a : G) :
    ThinBoundary ((· * a) ⁻¹' C) B γ := by
  simpa using h.preimage (f := (· * a)) le_rfl (continuous_id'.mul continuous_const)
    (measurePreserving_mul_right _ a) (fun x X => ⟨Ad a⁻¹ X, by simp [norm_Ad],
      by simp [exp_Ad, mul_assoc]⟩)

lemma inv (h : ThinBoundary C B γ) : ThinBoundary (Inv.inv ⁻¹' C) B γ := by
  simpa using h.preimage le_rfl continuous_inv
    (Measure.measurePreserving_inv _) (fun x X => ⟨Ad x (-X), by simp [norm_Ad],
      by simp [exp_Ad, mul_assoc]⟩)

end ThinBoundary

namespace HasThinBoundary

lemma measurableSet (h : HasThinBoundary C) : MeasurableSet C :=
  let ⟨_, _, h⟩ := h; h.measurableSet

lemma measure_frontier (h : HasThinBoundary C) : haarProb G (frontier C) = 0 :=
  let ⟨_, _, h⟩ := h; h.measure_frontier

lemma of_clopen (hc : IsClopen C) : HasThinBoundary C :=
  (ThinBoundary.of_clopen hc zero_lt_one).hasThinBoundary

lemma univ : HasThinBoundary (univ : Set G) := of_clopen isClopen_univ
lemma empty : HasThinBoundary (∅ : Set G) := of_clopen isClopen_empty

lemma closure (h : HasThinBoundary C) : HasThinBoundary (closure C) :=
  let ⟨_, _, h⟩ := h; h.closure.hasThinBoundary

lemma interior (h : HasThinBoundary C) : HasThinBoundary (interior C) :=
  let ⟨_, _, h⟩ := h; h.interior.hasThinBoundary

lemma compl (h : HasThinBoundary C) : HasThinBoundary Cᶜ :=
  let ⟨_, _, h⟩ := h; h.compl.hasThinBoundary

lemma inv (h : HasThinBoundary C) : HasThinBoundary (Inv.inv ⁻¹' C) :=
  let ⟨_, _, h⟩ := h; h.inv.hasThinBoundary

lemma mul_left (h : HasThinBoundary C) (a : G) : HasThinBoundary ((a * ·) ⁻¹' C) :=
  let ⟨_, _, h⟩ := h; (h.mul_left a).hasThinBoundary

lemma mul_right (h : HasThinBoundary C) (a : G) : HasThinBoundary ((· * a) ⁻¹' C) :=
  let ⟨_, _, h⟩ := h; (h.mul_right a).hasThinBoundary

lemma union (h : HasThinBoundary C) (h' : HasThinBoundary D) : HasThinBoundary (C ∪ D) := by
  obtain ⟨_, γ, h⟩ := h
  obtain ⟨_, γ', h'⟩ := h'
  have hp : 0 < min γ γ' := lt_min h.pos h'.pos
  exact ((h.weaken hp (min_le_left ..)).union
    (h'.weaken hp (min_le_right ..))).hasThinBoundary

lemma inter (h : HasThinBoundary C) (h' : HasThinBoundary D) : HasThinBoundary (C ∩ D) := by
  simpa using (h.compl.union h'.compl).compl

lemma diff (h : HasThinBoundary C) (h' : HasThinBoundary D) : HasThinBoundary (C \ D) :=
  h.inter h'.compl

lemma biUnion {ι : Type*} (s : Finset ι) {C : ι → Set G}
    (h : ∀ i ∈ s, HasThinBoundary (C i)) :
    HasThinBoundary (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (G := G))
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self ..)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma iUnion {ι : Type*} [Finite ι] {C : ι → Set G}
    (h : ∀ i, HasThinBoundary (C i)) : HasThinBoundary (⋃ i, C i) := by
  let := Fintype.ofFinite ι
  simpa using biUnion Finset.univ (fun i _ => h i)

lemma preimage {H : Type*} [Group H] [TopologicalSpace H] [IsCompactLie H]
    [MeasurableSpace H] [BorelSpace H] (h : HasThinBoundary C)
    (p : H →ₜ* G) (hp : Function.Surjective p) :
    HasThinBoundary (p ⁻¹' C) := by
  let T := (LieAlg.map p).toLinearMap.toContinuousLinearMap
  obtain ⟨_, _, h⟩ := h
  exact (h.preimage (le_max_right ‖T‖ 1) (map_continuous p) (haarProb_preserving p hp)
    fun x X => ⟨LieAlg.map p X, T.le_of_opNorm_le (le_max_left ..) _,
      by rw [map_mul, exp_map]⟩).hasThinBoundary

end HasThinBoundary

namespace ThinMesh

variable (M : ThinMesh G)

lemma eventually_close {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ n in atTop, ∀ i, ∀ x ∈ M.cell n i, ∀ y ∈ M.cell n i, x⁻¹ * y ∈ V := by
  have h0 : exp ⁻¹' V ∈ 𝓝 (0 : LieAlg G) :=
    continuous_exp.continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h0
  have lim : Tendsto (fun n : ℕ => (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with n hn i x hx y hy
  obtain ⟨X, hX, rfl⟩ := M.small n i x hx y hy
  rw [inv_mul_cancel_left]
  exact hs (by simpa using hX.trans_lt hn)

@[expose] noncomputable def index (n : ℕ) (x : G) : Fin (M.N n) :=
  Classical.choose (mem_iUnion.mp ((M.cover n).symm ▸ mem_univ x))

lemma mem_index (n : ℕ) (x : G) : x ∈ M.cell n (M.index n x) :=
  Classical.choose_spec (mem_iUnion.mp ((M.cover n).symm ▸ mem_univ x))

lemma index_eq (n : ℕ) (x : G) (i : Fin (M.N n)) :
    M.index n x = i ↔ x ∈ M.cell n i := by
  refine ⟨fun e => e ▸ M.mem_index n x, fun hx => by_contra fun ne => ?_⟩
  exact disjoint_left.mp (M.pairwise n ne) (M.mem_index n x) hx

lemma measurable_index (n : ℕ) : Measurable (M.index n) := by
  intro s _
  have e : M.index n ⁻¹' s = ⋃ i ∈ s, M.cell n i := by
    ext x
    simp [← M.index_eq]
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (M.thin n i).measurableSet

include M

/-- Unions of mesh cells give enough opens by taking interiors. -/
lemma exists_open_thin {K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U) :
    ∃ W : Set G, K ⊆ W ∧ W ⊆ U ∧ IsOpen W ∧ HasThinBoundary W := by
  classical
  obtain ⟨A, V, ha, hv, hk, h1, h⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (1 : G))) (hU.preimage continuous_mul)
    (by rintro ⟨x, y⟩ ⟨hx, rfl : y = 1⟩; simpa using hs hx)
  obtain ⟨n, hn⟩ := (M.eventually_close (hv.mem_nhds (h1 rfl))).exists
  let s := Finset.univ.filter (fun i => (M.cell n i ∩ A).Nonempty)
  let W := ⋃ i ∈ s, M.cell n i
  have haw : A ⊆ W := fun x hx => mem_iUnion₂.mpr
    ⟨M.index n x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, M.mem_index n x, hx⟩, M.mem_index n x⟩
  have hwu : W ⊆ U := by
    intro y hy
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨_, x, hx, hx'⟩ := Finset.mem_filter.mp hi
    simpa using h (show (x, x⁻¹*y) ∈ _ from ⟨hx', hn i x hx y hy⟩)
  exact ⟨interior W, hk.trans (ha.subset_interior_iff.mpr haw),
    interior_subset.trans hwu, isOpen_interior,
    (HasThinBoundary.biUnion s (fun i _ => (M.thin n i).hasThinBoundary)).interior⟩

lemma exists_approx_thin {C : Set G} (hC : MeasurableSet C) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ W : Set G, IsOpen W ∧ HasThinBoundary W ∧ haarProb G (symmDiff C W) < ε := by
  have hfin : haarProb G C ≠ ⊤ := measure_ne_top _ _
  have he : ε / 2 ≠ 0 := by simp [hε]
  obtain ⟨K, hk, hK, -, hm⟩ := hC.exists_isCompact_isClosed_sdiff_lt hfin he
  obtain ⟨U, hu, hU, -, hm'⟩ := hC.exists_isOpen_sdiff_lt hfin he
  obtain ⟨W, h₁, h₂, ho, hw⟩ := M.exists_open_thin hK hU (hk.trans hu)
  have hs : symmDiff C W ⊆ (C \ K) ∪ (U \ C) := by
    exact fun x hx => (mem_symmDiff.mp hx).imp
      (fun h => ⟨h.1, fun hx => h.2 (h₁ hx)⟩) (fun h => ⟨h₂ h.1, h.2⟩)
  refine ⟨W, ho, hw, (measure_mono hs).trans_lt ((measure_union_le ..).trans_lt ?_)⟩
  exact (ENNReal.add_lt_add hm hm').trans_eq (ENNReal.add_halves _)

end ThinMesh

end OAI.MeasureTheory.Langlands
