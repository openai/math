module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import Mathlib.MeasureTheory.Integral.Bochner.Set

-- internal

/-!
# Patching and locality

Patch membership and estimate the norm of a **single given field**,
without any regularity of the domains. Main results: `memH_cover`,
`hNorm_sq_cover`, `hOn_cover`, `HNear.hOn`.

The case of a cover by two sets is key. For one weak partial, the
integration-by-parts condition on a union of two open sets follows
from the condition on each, splitting each test in two via a cutoff.
This requires a common derivative field `g`, but if given different
weak partials on the two pieces they agree a.e. on the overlap, so we
can take the first on the first open set and the second elsewhere.
Now induct in the order (`mem_union`).

Once membership is known, the norm bound requires only a cover of
the interior up to measure zero, by L² subadditivity on a finite
cover (square the norms).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : Set (X d)} {f g : X d → E} {i : Fin d}
  {n : ℕ} {ι : Type*} {J : Finset ι} {u : ι → Set (X d)}
  [CompleteSpace E]

/-- Smooth cutoff equal to one on a neighborhood of a compact set. -/
lemma exists_wtest_one {K : Set (X d)} (hc : IsCompact K) (hs : K ⊆ interior s) :
    ∃ χ, WTest s χ ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ ∀ y, χ y ∈ Icc 0 1 := /-impl-/ by
  obtain ⟨χ, hχ, hk, ht, h₁, hm⟩ := cutoff_compact hc isOpen_interior hs
  exact ⟨χ, ⟨hχ, hk, ht⟩, h₁, hm⟩

-- begin internal

private lemma split_test {φ : X d → ℝ} (h : WTest (interior s ∪ interior t) φ) :
    ∃ ψ θ, WTest s ψ ∧ WTest t θ ∧ φ = ψ + θ := by
  obtain ⟨χ, hχ, h1, -⟩ := exists_wtest_one (s := s)
    (h.compact.diff (isOpen_interior (s := t)))
    (fun _ hx => (interior_subset (h.supp hx.1) : _ ∈ interior s ∪ interior t).resolve_right hx.2)
  refine ⟨fun x => χ x * φ x, fun x => (1 - χ x) * φ x,
    ⟨hχ.smooth.mul h.smooth, h.compact.mul_left, tsupport_mul_subset_left.trans hχ.supp⟩,
    ⟨(contDiff_const.sub hχ.smooth).mul h.smooth, h.compact.mul_left, ?_⟩, ?_⟩
  · intro x hx
    by_contra ht
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [h1 x ⟨tsupport_mul_subset_right hx, ht⟩] with y hy
    rw [hy, sub_self, zero_mul]; rfl
  · ext x; simp only [Pi.add_apply]; ring

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma memlp_union (a : MemLp f 2 (volIn s)) (b : MemLp f 2 (volIn t)) :
    MemLp f 2 (volIn (interior s ∪ interior t)) := by
  rw [volIn, (isOpen_interior.union isOpen_interior).interior_eq]
  have hm := aestronglyMeasurable_union_iff.mpr ⟨a.aestronglyMeasurable, b.aestronglyMeasurable⟩
  refine (integrable_norm_rpow_iff hm (by simp) (by simp)).mp ?_
  exact IntegrableOn.union (a.integrable_norm_rpow (by simp) (by simp))
    (b.integrable_norm_rpow (by simp) (by simp))

omit [CompleteSpace E] in
private lemma iswpd_union (a : IsWpd s i f g) (b : IsWpd t i f g)
    (afs : MemLp f 2 (volIn s)) (bft : MemLp f 2 (volIn t)) :
    IsWpd (interior s ∪ interior t) i f g := by
  refine .of_wtest (memlp_union a.lp b.lp) fun φ h => ?_
  obtain ⟨ψ, θ, hψ, hθ, rfl⟩ := split_test h
  have he : pd i (ψ + θ) = pd i ψ + pd i θ :=
    funext fun x => pd_add i (hψ.smooth.differentiable (by simp) x)
      (hθ.smooth.differentiable (by simp) x)
  simp only [he, Pi.add_apply, add_smul]
  rw [integral_add (hψ.integrable_lp a.lp) (hθ.integrable_lp b.lp),
    integral_add ((hψ.pder i).integrable_lp afs) ((hθ.pder i).integrable_lp bft),
    a.test hψ, b.test hθ, neg_add]

private lemma mem_union (hs : MemH n f s) (ht : MemH n f t) :
    MemH n f (interior s ∪ interior t) := by
  classical
  induction n generalizing f with
  | zero => exact memH_zero_iff.mpr (memlp_union hs.lp ht.lp)
  | succ n ih =>
    refine memH_succ (memlp_union hs.lp ht.lp) fun i => ?_
    let g := (interior s).piecewise (wpd s i f) (wpd t i f)
    have hs' : wpd s i f =ᵐ[volIn s] g :=
      ae_volIn_interior.mono fun _ hx => (piecewise_eq_of_mem _ _ _ hx).symm
    have hi := ((ht.wpd_deriv i).mono (inter_subset_right (s := s))).unique
      ((hs.wpd_deriv i).mono inter_subset_left)
    unfold volIn at hi
    rw [interior_inter, ← Measure.restrict_restrict isOpen_interior.measurableSet] at hi
    have ht' : wpd t i f =ᵐ[volIn t] g := by
      filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp hi] with x hx
      by_cases h : x ∈ interior s
      · exact (hx h).trans (piecewise_eq_of_mem _ _ _ h).symm
      · exact (piecewise_eq_of_notMem _ _ _ h).symm
    exact ⟨g, iswpd_union ((hs.wpd_deriv i).congr .rfl hs') ((ht.wpd_deriv i).congr .rfl ht')
      hs.lp ht.lp, ih ((hs.wpd' i).congr hs') ((ht.wpd' i).congr ht')⟩

-- end internal

omit [CompleteSpace E] in
lemma IsWpd.of_local (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s))
    (h : ∀ x ∈ interior s, ∃ t ∈ 𝓝 x, IsWpd t i f g) : IsWpd s i f g := /-impl-/ by
  have m {t} (ht : t ⊆ s) : MemLp f 2 (volIn t) :=
    hf.mono_measure (Measure.restrict_mono (interior_mono ht) le_rfl)
  refine .of_wtest hg fun φ hφ => ?_
  let P k := ∃ t ⊆ s, k ⊆ interior t ∧ IsWpd t i f g
  obtain ⟨t, _, hs, ht⟩ : P (tsupport φ) := by
    refine hφ.compact.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅, empty_subset _, empty_subset _, isWpd_zero.congr
        (ae_volIn_of_eqOn (eqOn_empty ..)) (ae_volIn_of_eqOn (eqOn_empty ..))⟩
    · rintro _ _ le ⟨_, a, b, c⟩
      exact ⟨_, a, le.trans b, c⟩
    · rintro _ _ ⟨_, a, b, c⟩ ⟨_, u, v, w⟩
      exact ⟨_, union_subset (interior_subset.trans a) (interior_subset.trans u),
        (by
          rw [(isOpen_interior.union isOpen_interior).interior_eq]
          exact union_subset_union b v),
        iswpd_union c w (m a) (m u)⟩
    · intro x hx
      obtain ⟨t, ht, d⟩ := h x (hφ.supp hx)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr
        (inter_mem (mem_interior_iff_mem_nhds.mp (hφ.supp hx)) ht)), s ∩ t, inter_subset_left,
        subset_rfl, d.mono inter_subset_right⟩
  exact ht.test ⟨hφ.smooth, hφ.compact, hs⟩

lemma memH_cover (hs : interior s ⊆ ⋃ j ∈ J, interior (u j))
    (hf : ∀ j ∈ J, MemH n f (u j)) :
    MemH n f s := /-impl-/ by
  classical
  have hop (I : Finset ι) : IsOpen (⋃ j ∈ I, interior (u j)) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  suffices MemH n f (⋃ j ∈ J, interior (u j)) from
    this.mono_interior ((hop J).interior_eq.symm ▸ hs)
  clear hs
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact memH_zero.congr (by simp [volIn, Filter.EventuallyEq])
  | @insert j J _ ih =>
    rw [Finset.set_biUnion_insert]
    have := mem_union (hf _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    rwa [(hop J).interior_eq] at this

-- begin internal

private lemma lp_sq_cover {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {g : α → G} (hg : MemLp g 2 μ)
    {v : ι → Set α} (hv : ∀ j, MeasurableSet (v j))
    (hc : ∀ᵐ x ∂μ, x ∈ ⋃ j ∈ J, v j) :
    lpNorm g 2 μ ^ 2 ≤ ∑ j ∈ J, lpNorm g 2 (μ.restrict (v j)) ^ 2 := by
  have hi := MemLp.integrable_norm_pow (p := 2) (by simpa using hg) (by decide)
  rw [lpNorm_two_sq hg]
  have hij := fun j (_ : j ∈ J) => hi.indicator (hv j)
  refine (integral_mono_ae hi (integrable_finsetSum _ hij) ?_).trans_eq ?_
  · filter_upwards [hc] with x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    refine (indicator_of_mem hxj (fun x => ‖g x‖^2)).ge.trans (Finset.single_le_sum
      (f := fun i => (v i).indicator (fun x => ‖g x‖^2) x) ?_ hj)
    exact fun i _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  · rw [integral_finsetSum J hij]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lpNorm_two_sq (hg.restrict _), integral_indicator (hv _)]

-- end internal

/-- Almost-cover norm estimate. Requires membership on each patch *and* on the target. -/
lemma MemH.norm_sq_ae_cover (h : MemH n f s)
    (hs : ∀ᵐ x ∂volIn s, x ∈ ⋃ j ∈ J, interior (u j))
    (hf : ∀ j ∈ J, MemH n f (u j)) :
    hNorm n f s ^ 2 ≤ ∑ j ∈ J, hNorm n f (u j) ^ 2 := /-impl-/ by
  apply le_trans (b := ∑ j ∈ J, hNorm n f (u j ∩ s) ^ 2)
  · rw [hNorm_sq]
    simp_rw [fun j => (h.jet_mono (interior_mono
      (inter_subset_right (s := u j)))).norm_sq]
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_le_sum fun w hw => ?_
    simp_rw [volIn, interior_inter, ← Measure.restrict_restrict isOpen_interior.measurableSet]
    exact lp_sq_cover (h.lp_wpds (mem_hWords.mp hw)) (fun _ => isOpen_interior.measurableSet) hs
  · exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (hNorm_nonneg ..)
      ((hf j hj).norm_mono inter_subset_left) 2

lemma hNorm_sq_cover (hs : interior s ⊆ ⋃ j ∈ J, interior (u j))
    (hf : ∀ j ∈ J, MemH n f (u j)) :
    hNorm n f s ^ 2 ≤ ∑ j ∈ J, hNorm n f (u j) ^ 2 := /-impl-/
  (memH_cover hs hf).norm_sq_ae_cover (ae_volIn_interior.mono fun _ hx => hs hx) hf

lemma hNorm_cover (hs : interior s ⊆ ⋃ j ∈ J, interior (u j))
    (hf : ∀ j ∈ J, MemH n f (u j)) :
    hNorm n f s ≤ ∑ j ∈ J, hNorm n f (u j) := /-impl-/
  le_of_sq_le_sq ((hNorm_sq_cover hs hf).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => hNorm_nonneg ..))
    (Finset.sum_nonneg fun _ _ => hNorm_nonneg ..)

lemma memH_cover₂ {s₁ s₂ : Set (X d)} (hs : interior s ⊆ interior s₁ ∪ interior s₂)
    (h₁ : MemH n f s₁) (h₂ : MemH n f s₂) :
    MemH n f s := /-impl-/
  (mem_union h₁ h₂).mono_interior (by rwa [(isOpen_interior.union isOpen_interior).interior_eq])

lemma hNorm_cover₂ {s₁ s₂ : Set (X d)} (hs : interior s ⊆ interior s₁ ∪ interior s₂)
    (h₁ : MemH n f s₁) (h₂ : MemH n f s₂) :
    hNorm n f s ≤ hNorm n f s₁ + hNorm n f s₂ := /-impl-/ by
  let u : Bool → Set (X d) := fun b => if b then s₁ else s₂
  have hs' : interior s ⊆ ⋃ j ∈ Finset.univ, interior (u j) := by
    intro x hx
    simpa [u, or_comm] using hs hx
  simpa [u, add_comm] using hNorm_cover hs' (n := n) (f := f)
    (fun | true, _ => h₁ | false, _ => h₂)

-- begin internal

private lemma interior_cover (hs : ∀ x ∈ s, ∃ j ∈ J, u j ∈ 𝓝[s] x) :
    interior s ⊆ ⋃ j ∈ J, interior (u j) := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := hs x (interior_subset hx)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at hxj
  exact mem_iUnion₂.mpr ⟨j, hj, mem_interior_iff_mem_nhds.mpr hxj⟩

-- end internal

lemma hOn_cover (hs : ∀ x ∈ s, ∃ j ∈ J, u j ∈ 𝓝[s] x)
    (hf : ∀ j ∈ J, HOn n f (u j)) :
    HOn n f s := /-impl-/ by
  refine ⟨memH_cover (interior_cover hs) (fun j hj => (hf j hj).mem), fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hs x hx
  exact ((hf j hj).continuousOn x (mem_of_mem_nhdsWithin hx hxj)).mono_of_mem_nhdsWithin hxj

lemma hNorm_cover_nhds (hs : ∀ x ∈ s, ∃ j ∈ J, u j ∈ 𝓝[s] x)
    (hf : ∀ j ∈ J, MemH n f (u j)) :
    hNorm n f s ≤ ∑ j ∈ J, hNorm n f (u j) := /-impl-/
  hNorm_cover (interior_cover hs) hf

-- begin internal

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma supp_cover (hs : tsupport f ⊆ interior s) :
    interior univ ⊆ interior s ∪ interior (tsupport f)ᶜ := by
  rw [(isClosed_tsupport f).isOpen_compl.interior_eq]
  exact fun x _ => (em (x ∈ tsupport f)).imp (fun h => hs h) id

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma zero_ae : 0 =ᵐ[volIn (tsupport f)ᶜ] f :=
  ae_volIn_of_eqOn fun _ hx => (image_eq_zero_of_notMem_tsupport hx).symm

-- end internal

lemma MemH.of_tsupport (hf : MemH n f s) (hs : tsupport f ⊆ interior s) :
    MemH n f univ := /-impl-/
  memH_cover₂ (supp_cover hs) hf (memH_zero.congr zero_ae)

lemma MemH.norm_of_tsupport (hf : MemH n f s) (hs : tsupport f ⊆ interior s) :
    hNorm n f univ = hNorm n f s := /-impl-/ by
  refine le_antisymm ?_ ((hf.of_tsupport hs).norm_mono (subset_univ _))
  exact (hNorm_cover₂ (supp_cover hs) hf (memH_zero.congr zero_ae)).trans_eq
    (by rw [← memH_zero.norm_congr zero_ae, hNorm_zero, add_zero])

lemma HOn.of_tsupport (hf : HOn n f s) (hs : tsupport f ⊆ interior s) :
    HOn n f univ := /-impl-/
  ⟨hf.mem.of_tsupport hs, (continuous_of_tsupport fun _ hx =>
    hf.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp (hs hx))).continuousOn⟩

lemma memH_of_local (hs : IsCompact s)
    (hf : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, MemH n f t) : MemH n f s := /-impl-/ by
  classical
  choose! t ht ht' using hf
  obtain ⟨J, hJ, hcover⟩ := hs.elim_nhdsWithin_subcover
    (fun x => {y | t x ∈ 𝓝[s] y}) (fun x hx => eventually_eventually_nhdsWithin.mpr (ht x hx))
  exact memH_cover (interior_cover (u := t) (J := J) fun _ hx =>
    by simpa using hcover hx) (fun x hx => ht' x (hJ x hx))

lemma hOn_of_local (hs : IsCompact s)
    (hf : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, HOn n f t) : HOn n f s := /-impl-/ by
  refine ⟨memH_of_local hs ?_, fun x hx => ?_⟩
  · intro x hx
    obtain ⟨t, ht, h⟩ := hf x hx
    exact ⟨t, ht, h.mem⟩
  · obtain ⟨t, ht, h⟩ := hf x hx
    exact (h.continuousOn x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht

lemma HNear.hOn (hf : HNear n f s) (hs : IsCompact s) : HOn n f s := /-impl-/ by
  refine hOn_of_local hs fun x hx => ?_
  obtain ⟨t, ht, g, hg, he⟩ := hf x hx
  exact ⟨s ∩ t, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht),
    (hg.mono inter_subset_right).congr he.symm⟩

lemma hOn_of_hAt (hs : IsCompact s) (hf : ∀ x ∈ s, HAt n f x) :
    HOn n f s := /-impl-/
  (hNear_of_forall hf).hOn hs

lemma hOn_of_compactSupport (hc : HasCompactSupport f) (hf : ∀ x, HAt n f x) :
    HOn n f univ := /-impl-/ by
  obtain ⟨K, hK, hs, -⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  exact (hOn_of_hAt hK (fun x _ => hf x)).of_tsupport hs

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
