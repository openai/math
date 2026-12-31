module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bumps, cutoffs and partitions of unity

We give these constructions also in mixed regularity: the output always has
all available regularity. More precisely (`BestCd`), test it against any Cᵏ
parametrization (even within a set), k ≤ ∞; the composite will be Cᵏ.
In particular test against the identity anywhere the atlas is Cᵏ.

* `M.exists_bump`: supported in any given neighborhood.
* `M.exists_cutoff`: supported in any given neighborhood of a closed set.
* `M.exists_partition`: subordinate to an open cover of a closed set.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω}

def BestCd (M : Mfd m) (f : M → ℝ) : Prop :=
  ∀ ⦃k : ℕ∞ω⦄, k ≤ ∞ → ∀ ⦃n : ℕ⦄ ⦃g : V n → M⦄ ⦃s : Set (V n)⦄ ⦃x : V n⦄,
    CdWithinAt (flat n) M k g s x → ContDiffWithinAt ℝ k (f ∘ g) s x

namespace BestCd
open Extensions

variable {f g : M → ℝ}

lemma const (c : ℝ) : BestCd M (fun _ => c) := by
  intros k hk n g s x hg
  exact contDiffWithinAt_const

lemma add (hf : BestCd M f) (hg : BestCd M g) : BestCd M (f + g) :=
  fun _ hk _ _ _ _ h => (hf hk h).add (hg hk h)

lemma sub (hf : BestCd M f) (hg : BestCd M g) : BestCd M (f - g) :=
  fun _ hk _ _ _ _ h => (hf hk h).sub (hg hk h)

lemma mul (hf : BestCd M f) (hg : BestCd M g) : BestCd M (f * g) :=
  fun _ hk _ _ _ _ h => (hf hk h).mul (hg hk h)

lemma of_locally (h : ∀ x, ∃ g, BestCd M g ∧ f =ᶠ[𝓝 x] g) : BestCd M f := by
  intro k hk n a s y ha
  obtain ⟨g, hg, he⟩ := h (a y)
  exact (hg hk ha).congr_of_eventuallyEq (he.comp_tendsto ha.1) he.eq_of_nhds

lemma continuous (hf : BestCd M f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have hc := hf (k := 1) (by simp)
    ((M.isChart x).symm_cdAt (e.map_source hx)).cdWithinAt (s := univ)
  have hc' := (contDiffWithinAt_univ.mp hc).continuousAt.comp (e.continuousAt hx)
  exact hc'.congr ((e.eventually_left_inverse hx).mono (fun y hy => congrArg f hy))

lemma comp_cdWithinAt (hf : BestCd M f) {a : N → M} {s : Set N} {x : N}
    (ha : CdWithinAt N M k a s x) (hk : k ≤ ∞) : CdWithinAt N line k (f ∘ a) s x := by
  refine ⟨hf.continuous.continuousAt.comp_continuousWithinAt ha.1, fun p _ hp _ => ?_⟩
  let e := N.chart p
  have h : CdWithinAt (flat n) M k (a ∘ e.symm) (e.symm ⁻¹' s) (e x) := by
    constructor
    · change Tendsto _ _ (𝓝 (a (e.symm (e x))))
      rw [e.left_inv hp]
      exact ha.1.tendsto.comp (e.tendsto_symm_nhdsWithin s hp)
    · intro _ q _ hq
      rw [Function.comp_apply, e.left_inv hp] at hq
      exact ha.2 p q hp hq
  exact contDiffWithinAt_pi.mpr fun _ => hf hk h

lemma cdAt (hf : BestCd M f) {x : M} (h : CdAt M M k id x) (hk : k ≤ ∞) :
    CdAt M line k f x :=
  hf.comp_cdWithinAt h hk

lemma cd (hf : BestCd M f) (h : Reg M k) (hk : k ≤ ∞) : Cd M line k f :=
  fun x => hf.cdAt (h x) hk

lemma cd_one (hf : BestCd M f) : Cd M line 1 f :=
  hf.cd M.reg_one (by simp)

end BestCd

namespace Mfd

lemma exists_bump (M : Mfd m) {x : M} {s : Set M} (hs : s ∈ 𝓝 x) :
    ∃ f : M → ℝ, BestCd M f ∧ (∀ y, f y ∈ Icc 0 1) ∧ f =ᶠ[𝓝 x] 1 ∧
      tsupport f ⊆ s ∧ HasCompactSupport f := by
  classical
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem
    (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hs))
  let b : ContDiffBump (e x) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hb' : tsupport b ⊆ e.target ∩ e.symm ⁻¹' s := by rwa [b.tsupport_eq]
  let f := e.source.indicator (b ∘ e)
  let K := e.symm '' tsupport b
  have hc : IsCompact K := b.hasCompactSupport.isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono (hb'.trans inter_subset_left))
  have hK : K ⊆ e.source ∩ s :=
    image_subset_iff.mpr fun _ hy => ⟨e.map_target (hb' hy).1, (hb' hy).2⟩
  have hf : tsupport f ⊆ K := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    dsimp only [f] at hy
    rw [support_indicator] at hy
    exact ⟨e y, subset_tsupport b hy.2, e.left_inv hy.1⟩
  refine ⟨f, ?_, ?_, ?_, hf.trans (hK.trans inter_subset_right),
    hc.of_isClosed_subset (isClosed_tsupport _) hf⟩
  · intro k hk n a t z ha
    by_cases hz : a z ∈ e.source
    · have h : ContDiffWithinAt ℝ k (b ∘ e ∘ a) t z :=
        (b.contDiff.of_le hk).contDiffAt.comp_contDiffWithinAt z (ha.2 z x trivial hz)
      have eq : f =ᶠ[𝓝 (a z)] (b ∘ e) :=
        mem_of_superset (e.open_source.mem_nhds hz) (fun _ hy => indicator_of_mem hy _)
      exact h.congr_of_eventuallyEq (eq.comp_tendsto ha.1) eq.eq_of_nhds
    · have hz' : a z ∉ tsupport f := fun h => hz (hK (hf h)).1
      have eq : f =ᶠ[𝓝 (a z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hz'
      exact contDiffWithinAt_const.congr_of_eventuallyEq (eq.comp_tendsto ha.1) eq.eq_of_nhds
  · intro y
    by_cases hy : y ∈ e.source
    · rw [show f y = b (e y) from indicator_of_mem hy _]
      exact ⟨b.nonneg, b.le_one⟩
    · rw [show f y = 0 from indicator_of_notMem hy _]
      exact left_mem_Icc.mpr zero_le_one
  · filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).eventually b.eventuallyEq_one] with y hy h
    exact (indicator_of_mem hy _).trans h

/-- A scalar convex selection lemma. Proof: use countably many bumps,
combining local choices giving earlier bumps priority; as soon as a bump
is identically 1 in a neighborhood, the result there is final. -/
lemma exists_selection (M : Mfd m) {s : M → Set ℝ} (hs : ∀ x, Convex ℝ (s x))
    (hl : ∀ x, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ s y) :
    ∃ f : M → ℝ, BestCd M f ∧ ∀ x, f x ∈ s x := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨_, BestCd.const 0, fun x => isEmptyElim x⟩
  obtain ⟨x₀⟩ := h
  choose c hc using hl
  choose b hb hr hone hsu _ using fun x =>
    M.exists_bump (show {y | c x ∈ s y} ∈ 𝓝 x from hc x)
  obtain ⟨t, ht, ht'⟩ := TopologicalSpace.countable_cover_nhds (fun x =>
    show {y | b x =ᶠ[𝓝 y] 1} ∈ 𝓝 x from (hone x).eventually_nhds)
  have cover (x) : ∃ y, ∃ _ : y ∈ t, b y =ᶠ[𝓝 x] 1 :=
    mem_iUnion₂.mp ((eq_univ_iff_forall.mp ht') x)
  have hne : t.Nonempty := by obtain ⟨y, hy, _⟩ := cover x₀; exact ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := ht.exists_eq_range hne
  have cover' (x) : ∃ i, b (a i) =ᶠ[𝓝 x] 1 := by
    obtain ⟨_, ⟨i, rfl⟩, h⟩ := cover x; exact ⟨i, h⟩
  choose j hj using cover'

  -- F i x z combines the first i choices, with z as fallback.
  let F : ℕ → M → ℝ → ℝ := Nat.rec (fun _ z => z)
    (fun i f x z => f x (b (a i) x * c (a i) + (1 - b (a i) x) * z))
  have step (i x z) :
      F (i+1) x z = F i x (b (a i) x * c (a i) + (1 - b (a i) x) * z) := rfl
  have mem (i x z) (hz : z ∈ s x) : F i x z ∈ s x := by
    induction i generalizing z with
    | zero => exact hz
    | succ i ih =>
      rw [step]
      apply ih
      by_cases h : b (a i) x = 0
      · simpa [h]
      · exact hs x (hsu _ (subset_tsupport _ h)) hz (hr _ _).1
          (sub_nonneg.mpr (hr _ _).2) (add_sub_cancel _ _)
  have reg (i) {g : M → ℝ} (h : BestCd M g) : BestCd M (fun x => F i x (g x)) := by
    induction i generalizing g with
    | zero => exact h
    | succ i ih =>
      exact ih (((hb (a i)).mul (BestCd.const (c (a i)))).add
        (((BestCd.const 1).sub (hb (a i))).mul h))

  have hit (x i z) (h : b (a i) x = 1) (n) (hn : i+1 ≤ n) :
      F n x z = F i x (c (a i)) := by
    induction n, hn using Nat.le_induction generalizing z with
    | base => rw [step, h, sub_self, zero_mul, add_zero, one_mul]
    | succ n hn ih => rw [step]; exact ih _
  refine ⟨fun x => F (j x) x (c (a (j x))), BestCd.of_locally ?_, ?_⟩
  · intro x
    refine ⟨_, reg (j x) (BestCd.const (c (a (j x)))), ?_⟩
    filter_upwards [hj x] with y hy
    exact (hit y _ 0 (hj y).eq_of_nhds _ (le_max_left _ (j x + 1))).symm.trans
      (hit y _ 0 hy _ (le_max_right _ _))
  · intro x
    exact mem _ _ _ (hsu _ (subset_tsupport _
      (show b (a (j x)) x ≠ 0 from ((hj x).eq_of_nhds).trans_ne one_ne_zero)))

lemma exists_separator (M : Mfd m) {s t : Set M} (hs : IsClosed s)
    (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : M → ℝ, BestCd M f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧ ∀ x, f x ∈ Icc 0 1 := by
  let U (x : M) : Set ℝ := {z | z ∈ Icc 0 1 ∧ (x ∈ s → z = 0) ∧ (x ∈ t → z = 1)}
  have hc (x) : Convex ℝ (U x) := by
    intro y hy z hz a b ha hb h
    exact ⟨convex_Icc _ _ hy.1 hz.1 ha hb h,
      fun hx => convex_singleton _ (hy.2.1 hx) (hz.2.1 hx) ha hb h,
      fun hx => convex_singleton _ (hy.2.2 hx) (hz.2.2 hx) ha hb h⟩
  have hl (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ U y := by
    by_cases hx : x ∈ s
    · refine ⟨0, ?_⟩
      filter_upwards [ht.isOpen_compl.mem_nhds (disjoint_left.mp hd hx)] with y hy
      exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl, fun h => (hy h).elim⟩
    · refine ⟨1, ?_⟩
      filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨⟨zero_le_one, le_rfl⟩, fun h => (hy h).elim, fun _ => rfl⟩
  obtain ⟨f, hf, h⟩ := M.exists_selection hc hl
  exact ⟨f, hf, fun x => (h x).2.1, fun x => (h x).2.2, fun x => (h x).1⟩

lemma exists_cutoff (M : Mfd m) {s t : Set M} (hs : IsClosed s)
    (h : s ⊆ interior t) :
    ∃ f : M → ℝ, BestCd M f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ s, f =ᶠ[𝓝 x] 1) ∧ tsupport f ⊆ t := by
  obtain ⟨u, hu, hsu, hut⟩ := normal_exists_closure_subset hs isOpen_interior h
  obtain ⟨v, hv, hsv, hvu⟩ := normal_exists_closure_subset hs hu hsu
  obtain ⟨f, hf, hf₀, hf₁, hr⟩ := M.exists_separator hu.isClosed_compl isClosed_closure
    (disjoint_right.mpr (fun _ hx hn => hn (hvu hx)))
  refine ⟨f, hf, hr, fun x hx => ?_, ?_⟩
  · filter_upwards [hv.mem_nhds (hsv hx)] with y hy using hf₁ (subset_closure hy)
  · have hsupp : Function.support f ⊆ u := by
      intro x hx
      by_contra hn
      exact hx (hf₀ hn)
    exact (closure_mono hsupp).trans (hut.trans interior_subset)

lemma exists_partition (M : Mfd m) {s : Set M} (hs : IsClosed s)
    {ι : Type*} (U : ι → Set M) (ho : ∀ i, IsOpen (U i)) (hU : s ⊆ ⋃ i, U i) :
    ∃ p : PartitionOfUnity ι M s, p.IsSubordinate U ∧ ∀ i, BestCd M (p i) := by
  classical
  obtain ⟨b, hb, hsub⟩ := BumpCovering.exists_isSubordinate_of_prop (BestCd M)
    (fun _ _ hs' ht' hd => by
      obtain ⟨f, hf, h⟩ := M.exists_separator hs' ht' hd
      exact ⟨⟨f, hf.continuous⟩, hf, h⟩)
    hs U ho hU
  refine ⟨b.toPartitionOfUnity, hsub.toPartitionOfUnity, fun i => BestCd.of_locally ?_⟩
  have prod (t : Finset ι) : BestCd M ⇑(∏ j ∈ t, (1 - b j)) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact BestCd.const 1
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj]
      exact ((BestCd.const 1).sub (hb j)).mul ih
  intro x
  obtain ⟨t, ht⟩ := b.exists_finset_toPartitionOfUnity_eventuallyEq i x
  exact ⟨_, (hb i).mul (prod _), ht⟩

end Mfd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
