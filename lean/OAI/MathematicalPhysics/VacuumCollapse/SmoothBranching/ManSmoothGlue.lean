module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Elementary smooth gluing

Relative cutoffs on open subsets. Smooth pasting by zero at a flat frontier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Set Filter
open scoped ContDiff Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Cutoff
variable [FiniteDimensional ℝ E]

/-- Smooth cutoff for separated sets (closures disjoint on the locus of interest). -/
lemma exists_smooth_cutoff (s t : Set E) :
    ∃ f : E → ℝ,
      (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x, x ∉ closure s ∩ closure t → ContDiffAt ℝ ∞ f x) ∧
      (∀ x ∈ closure s, x ∉ closure t → f =ᶠ[𝓝 x] 1) ∧
      (∀ x ∈ closure t, x ∉ closure s → f =ᶠ[𝓝 x] 0) := by
  obtain ⟨a, aS, ac, ar⟩ :=
    ((isClosed_closure (s := s)).isOpen_compl).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, bS, bc, br⟩ :=
    ((isClosed_closure (s := t)).isOpen_compl).exists_contDiff_support_eq (n := ⊤)
  have ae : ∀ x, a x ≠ 0 ↔ x ∉ closure s := fun x => Set.ext_iff.mp aS x
  have be : ∀ x, b x ≠ 0 ↔ x ∉ closure t := fun x => Set.ext_iff.mp bS x
  let h := fun x => 3 * (b x / (a x + b x)) - 1
  have hc (x) (hx : x ∉ closure s ∩ closure t) : ContDiffAt ℝ ∞ h x := by
    refine (contDiffAt_const.mul (bc.contDiffAt.div (ac.contDiffAt.add bc.contDiffAt) ?_)).sub
      contDiffAt_const
    have an := (ar (mem_range_self (f := a) x)).1
    have bn := (br (mem_range_self (f := b) x)).1
    rcases not_and_or.mp hx with ha|hb
    · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne an ((ae x).2 ha).symm) bn).ne'
    · exact (add_pos_of_nonneg_of_pos an (lt_of_le_of_ne bn ((be x).2 hb).symm)).ne'
  refine ⟨Real.smoothTransition ∘ h, fun x => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩,
    fun x hx => Real.smoothTransition.contDiff.contDiffAt.comp _ (hc x hx), ?_, ?_⟩
  · intro x xs xt
    have ax : a x = 0 := by simpa using (ae x).not.mpr (not_not.mpr xs)
    have hh : 1 < h x := by
      unfold h
      rw [ax, zero_add, div_self ((be x).mpr xt)]
      norm_num
    filter_upwards [(hc x (fun hx => xt hx.2)).continuousAt.eventually (lt_mem_nhds hh)]
      with y hy using Real.smoothTransition.one_of_one_le hy.le
  · intro x xt xs
    have bx : b x = 0 := by simpa using (be x).not.mpr (not_not.mpr xt)
    have hh : h x < 0 := by
      unfold h
      rw [bx, zero_div]
      norm_num
    filter_upwards [(hc x (fun hx => xs hx.1)).continuousAt.eventually (gt_mem_nhds hh)]
      with y hy using Real.smoothTransition.zero_of_nonpos hy.le
/-- Two-set smooth partition of unity on an arbitrary locus, with germ claims. -/
lemma exists_smooth_weight (A B : Set E) :
    ∃ f : E → ℝ,
      (∀ x, f x ∈ Icc 0 1) ∧
      ∀ x, (A ∈ 𝓝 x ∨ B ∈ 𝓝 x) →
        ContDiffAt ℝ ∞ f x ∧
        (A ∈ 𝓝 x ∨ f =ᶠ[𝓝 x] 0) ∧
        (B ∈ 𝓝 x ∨ f =ᶠ[𝓝 x] 1) := by
  obtain ⟨f, fr, fd, f1, f0⟩ := exists_smooth_cutoff Bᶜ Aᶜ
  refine ⟨f, fr, fun x hx => ?_⟩
  have hA : x ∉ closure Aᶜ ↔ A ∈ 𝓝 x := by simp [closure_compl, mem_interior_iff_mem_nhds]
  have hB : x ∉ closure Bᶜ ↔ B ∈ 𝓝 x := by simp [closure_compl, mem_interior_iff_mem_nhds]
  rw [← hA, ← hB] at hx ⊢
  have hx' : x ∉ closure Bᶜ ∩ closure Aᶜ := fun h => hx.elim (· h.2) (· h.1)
  exact ⟨fd x hx', or_iff_not_imp_left.mpr fun h =>
    f0 x (not_not.mp h) (hx.resolve_left h), or_iff_not_imp_left.mpr fun h =>
    f1 x (not_not.mp h) (hx.resolve_right h)⟩

/-- Extend a smooth germ along a relatively closed set. -/
lemma exists_smooth_extension (s : Set E) (f : E → F) :
    ∃ g : E → F,
      ∀ x, (x ∈ closure s → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) →
        ContDiffAt ℝ ∞ g x ∧ (x ∈ closure s → g =ᶠ[𝓝 x] f) := by
  obtain ⟨a, -, ha⟩ := exists_smooth_weight {y | ContDiffAt ℝ ∞ f y} sᶜ
  refine ⟨a • f, fun x hx => ?_⟩
  have h : sᶜ ∈ 𝓝 x ↔ x ∉ closure s := by
    rw [← mem_interior_iff_mem_nhds, interior_compl]; rfl
  obtain ⟨ad, h0, h1⟩ := ha x (or_iff_not_imp_right.mpr fun hn => hx (not_not.mp (mt h.mpr hn)))
  constructor
  · rcases h0 with hd|hz
    · exact ad.smul (mem_of_mem_nhds hd)
    · refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      simp [hy]
  · intro hs
    filter_upwards [h1.resolve_left (fun hb => (h.mp hb) hs)] with y hy
    simp [hy]

end Cutoff

variable {s t : Set E} {x : E} {f : E → F}

open Classical in
lemma hasFDerivAt_indicator {f' : E →L[ℝ] F}
    (hf : HasFDerivAt f f' x) (hz : x ∈ frontier t → f x = 0 ∧ f' = 0) :
    HasFDerivAt (t.indicator f) (if x ∈ t then f' else 0) x := by
  by_cases hi : x ∈ interior t
  · rw [ite_eq_left (interior_subset hi)]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy using indicator_of_mem hy _
  by_cases hc : x ∈ closure t
  · obtain ⟨h, rfl⟩ := hz ⟨hc, hi⟩
    rw [ite_self, ← hasFDerivWithinAt_univ, ← union_compl_self t]
    have he : t.indicator f x = 0 := by simp [indicator, h]
    exact (hf.hasFDerivWithinAt.congr (fun _ hy => indicator_of_mem hy _) (he.trans h.symm)).union
      ((hasFDerivWithinAt_const 0 x _).congr (fun _ hy => indicator_of_notMem hy _) he)
  · rw [ite_eq_right (mt (@subset_closure _ _ t x) hc)]
    refine (hasFDerivAt_const (𝕜 := ℝ) (0:F) x).congr_of_eventuallyEq ?_
    have : x ∈ interior tᶜ := by rwa [interior_compl]
    filter_upwards [mem_interior_iff_mem_nhds.mp this] with y hy using indicator_of_notMem hy _

lemma hasFTaylor_indicator (hs : IsOpen s) {p : E → FormalMultilinearSeries ℝ E F}
    (hf : HasFTaylorSeriesUpToOn ∞ f p s) (hz : ∀ x ∈ s ∩ frontier t, ∀ n, p x n = 0) :
    HasFTaylorSeriesUpToOn ∞ (t.indicator f)
      (fun x n => t.indicator (fun y => p y n) x) s := by
  classical
  have hd (m) (x) (hx : x ∈ s) :
      HasFDerivAt (t.indicator (fun y => p y m))
        (t.indicator (fun y => p y m.succ) x).curryLeft x := by
    have h := (hf.fderivWithin m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) x hx).hasFDerivAt (hs.mem_nhds hx)
    have he : (t.indicator (fun y => p y m.succ) x).curryLeft =
        if x ∈ t then (p x m.succ).curryLeft else 0 := by
      by_cases ht : x ∈ t <;> simp [ht]
      rfl
    rw [he]
    refine hasFDerivAt_indicator h ?_
    intro ht
    simp [hz x ⟨hx, ht⟩]
    rfl
  refine ⟨fun x hx => ?_, fun m _ x hx => (hd m x hx).hasFDerivWithinAt,
    fun m _ x hx => (hd m x hx).continuousAt.continuousWithinAt⟩
  by_cases ht : x ∈ t
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    exact hf.zero_eq x hx
  · simp [ht]

lemma smooth_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : Set (ι → ℝ)} {f : (ι → ℝ) → F}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hz : ∀ x ∈ s ∩ frontier t, ∀ l, pds l f x = 0) :
    ContDiffOn ℝ ∞ (t.indicator f) s ∧
    ∀ x ∈ s, ∀ l, pds l (t.indicator f) x = t.indicator (pds l f) x := by
  have leInf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hz' (x) (hx : x ∈ s ∩ frontier t) (n : ℕ) : ftaylorSeriesWithin ℝ f s x n = 0 := by
    change iteratedFDerivWithin .. = _
    rw [iteratedFDerivWithin_of_isOpen n hs hx.1]
    ext v
    rw [iteratedFDeriv_apply_eq_sum_pds ((hf.contDiffAt (hs.mem_nhds hx.1)).of_le (leInf n))]
    simp [hz x hx]
  have ht := hasFTaylor_indicator hs (hf.ftaylorSeriesWithin hs.uniqueDiffOn) hz'
  refine ⟨ht.contDiffOn, fun x hx l => ?_⟩
  rw [pds_eq_iteratedFDeriv ((ht.contDiffOn.contDiffAt (hs.mem_nhds hx)).of_le (leInf _)),
    ← iteratedFDerivWithin_of_isOpen _ hs hx,
    ← ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (leInf _) hs.uniqueDiffOn hx]
  by_cases h : x ∈ t
  · rw [indicator_of_mem h, indicator_of_mem h,
      pds_eq_iteratedFDeriv ((hf.contDiffAt (hs.mem_nhds hx)).of_le (leInf _)),
      ← iteratedFDerivWithin_of_isOpen _ hs hx]
    rfl
  · simp [h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
