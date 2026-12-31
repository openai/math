module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff

-- internal

/-!
# Basic operations on dyadic fields

Annular cutoffs, gluing, algebra of norms.
Key reconstruction `glue_loc`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {E : Type} {k : ℕ}

section patch
variable {f g : X d → E}

@[simp] lemma patch_zero_index (f : X d → E) : patch 0 f = f := by
  funext x
  simp [patch]

lemma patch_patch (i j : ℤ) (f : X d → E) : patch i (patch j f) = patch (i + j) f := by
  funext x; rw [patch, patch, patch, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), smul_smul, mul_comm]

lemma Per.patch_periodic (hf : Per k f) :
    Function.Periodic (fun i => patch i f) (k : ℤ) := by
  intro i; funext x
  change patch (_+_) f x = patch i f x
  rw [patch, patch, add_comm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_smul, hf]

lemma Per.patch (hf : Per k f) (i : ℤ) : Per k (patch i f) := by
  intro x; rw [DSS.patch, DSS.patch, smul_comm, hf]

lemma per_zero_length (f : X d → E) : Per 0 f := by
  simp [Per]

lemma Per.congr (hf : Per k f) (h : ∀ x, x ≠ 0 → f x = g x) : Per k g := by
  intro x; by_cases hx : x = 0
  · simp [hx]
  rw [← h _ (smul_ne_zero (by positivity) hx), hf, h _ hx]

end patch

section windows

variable {φ : X d → ℝ} {x : X d}

lemma Window.compact (hw : Window φ) : HasCompactSupport φ := /-impl-/ by
  apply (isCompact_closedBall 0 Real.pi).of_isClosed_subset (isClosed_tsupport _)
  exact fun x hx => mem_closedBall_zero_iff.mpr (hw.supp hx).1.le

lemma Window.zero (hw : Window φ) : φ 0 = 0 := /-impl-/ by
  by_contra h; exact (hw.supp (subset_tsupport _ h)).2 rfl

lemma Window.in_cube (hw : Window φ) : tsupport φ ⊆ Torus.cube d := /-impl-/ by
  exact fun _ hx => Torus.mem_cube_of_lt (hw.supp hx).1

lemma finite_overlap {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {K L : Set G}
    (hk : IsCompact K) (hk' : 0 ∉ K) (hl : IsCompact L) (hl' : 0 ∉ L) :
    {i : ℤ | ∃ x ∈ K, (2 : ℝ) ^ i • x ∈ L}.Finite := /-impl-/ by
  let f (p : G × G) := (Real.log ‖p.2‖ - Real.log ‖p.1‖) / Real.log 2
  have hne {K : Set G} (hh : 0 ∉ K) {x : G} (hx : x ∈ K) : ‖x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (ne_of_mem_of_not_mem hx hh)
  have hf : ContinuousOn f (K ×ˢ L) :=
    ((continuous_snd.norm.continuousOn.log fun _ h => hne hl' h.2).sub
      (continuous_fst.norm.continuousOn.log fun _ h => hne hk' h.1)).div_const _
  apply (Int.isClosedEmbedding_coe_real.isCompact_preimage
    ((hk.prod hl).image_of_continuousOn hf)).finite_of_discrete.subset
  rintro i ⟨x, hx, hix⟩
  refine ⟨⟨x, _⟩, ⟨hx, hix⟩, ?_⟩
  simp only [f, norm_smul, Real.norm_of_nonneg (show 0 ≤ (2 : ℝ) ^ i from by positivity)]
  rw [Real.log_mul (by positivity) (hne hk' hx), Real.log_zpow, add_sub_cancel_right]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne'

lemma Window.finite_on (hw : Window φ) {K : Set (X d)}
    (hc : IsCompact K) (h : 0 ∉ K) :
    {i | ∃ x ∈ K, patch i φ x ≠ 0}.Finite := /-impl-/ by
  apply (finite_overlap hc h hw.compact (fun h => (hw.supp h).2 rfl)).subset
  rintro i ⟨x, hx, hi⟩; exact ⟨x, hx, subset_tsupport _ hi⟩

lemma Window.finite (hw : Window φ) (x : X d) :
    {i | patch i φ x ≠ 0}.Finite := /-impl-/ by
  by_cases hx : x = 0
  · simp [hx, patch, hw.zero]
  simpa using hw.finite_on (K := {x}) isCompact_singleton (by simpa using Ne.symm hx)

/-- Smooth cutoff in [0,1]. -/
lemma exists_window_bump {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : G → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ Icc 0 1) ∧ tsupport φ ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, φ y = 1 := /-impl-/ by
  obtain ⟨φ, hc, hs, h1, hr⟩ := cutoff_closed hK.isClosed hU hKU
  exact ⟨φ, hc, hr, hs, h1⟩

-- begin internal

private lemma exists_index {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∃ i : ℤ, 2 ^ i * x ∈ Ico a (2 * a) := by
  obtain ⟨n, hl, hr⟩ := exists_mem_Ico_zpow (div_pos hx ha) (by norm_num : (1 : ℝ) < 2)
  refine ⟨-n, ?_⟩
  rw [zpow_neg, mem_Ico, le_inv_mul_iff₀ (by positivity), inv_mul_lt_iff₀ (by positivity)]
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hr
  exact ⟨(le_div_iff₀ ha).mp hl, by rw [← mul_assoc]; exact (div_lt_iff₀ ha).mp hr⟩

-- end internal

/-- Square partition by normalizing a radial plateau bump `φ`:
divide by the square root of the sum of all squared rescalings.
Sum smooth and `≥ 1` on positive reals by finite overlap and
the plateau of `φ` respectively; invariant under dyadic dilations. -/
lemma partition_χRad : RadPartition χRad := /-impl-/ by
  apply Classical.epsilon_spec
  obtain ⟨φ, hφ, br, bs, one⟩ := exists_window_bump (G := ℝ)
    (K := Icc (3 / 4) (2 * (3 / 4))) (U := Ioo (1 / 2) 2) isCompact_Icc isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  let b (x : ℝ) (i : ℤ) := φ (2 ^ i * x) ^ 2
  let N x := ∑' i, b x i
  have good x (hx : 0 < x) : 1 ≤ N x ∧ ContDiffAt ℝ ∞ N x := by
    obtain ⟨K, hK, hxK, hK'⟩ := exists_compact_subset isOpen_Ioi (mem_Ioi.mpr hx)
    let S := finite_overlap hK (fun h => lt_irrefl (0 : ℝ) (hK' h))
      (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (by norm_num)
    have hs y (hy : y ∈ K) i (hi : b y i ≠ 0) : i ∈ S.toFinset := by
      rw [Finite.mem_toFinset]
      refine ⟨y, hy, Ioo_subset_Icc_self (bs (subset_tsupport _ ?_))⟩
      rw [smul_eq_mul]; simpa [b] using hi
    constructor
    · obtain ⟨i, hi⟩ := exists_index (by norm_num : (0 : ℝ) < 3 / 4) hx
      have sm : Summable (b x) :=
        summable_of_ne_finset_zero (s := S.toFinset)
          (fun j hj => not_ne_iff.mp (fun h => hj (hs x (interior_subset hxK) j h)))
      refine le_trans ?_ (sm.le_tsum i (fun _ _ => sq_nonneg _))
      simp [b, (one _ (Ico_subset_Icc_self hi)).self_of_nhds]
    · have hc : ContDiff ℝ ∞ fun y => ∑ i ∈ S.toFinset, b y i := by unfold b; fun_prop
      apply hc.contDiffAt.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with y hy
      exact tsum_eq_sum (fun i hi => not_ne_iff.mp (fun h => hi (hs y hy i h)))
  let ψ x := φ x / √(N x)
  have sub : tsupport ψ ⊆ Ioo (1 / 2) 2 :=
    (closure_mono fun x hx => (div_ne_zero_iff.mp hx).1).trans bs
  have out x (hx : ¬ 0 < x) : ψ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h =>
      hx ((by norm_num : (0 : ℝ) < 1 / 2).trans (sub h).1)
  have pos x hx := lt_of_lt_of_le zero_lt_one (good x hx).1
  refine ⟨ψ, ⟨?_, ?_, sub⟩, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
    by_cases hx : 0 < x
    · exact hφ.contDiffAt.div ((good x hx).2.sqrt (pos x hx).ne') (Real.sqrt_pos.mpr (pos x hx)).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq (out x hx)
  · intro x; by_cases hx : 0 < x
    · exact ⟨div_nonneg (br x).1 (Real.sqrt_nonneg _),
        div_le_one_of_le₀ ((br x).2.trans (Real.one_le_sqrt.mpr (good x hx).1))
          (Real.sqrt_nonneg _)⟩
    · rw [(out x hx).eq_of_nhds]; simp
  · intro x hx
    have shift (i : ℤ) : N (2 ^ i * x) = N x := by
      simpa [N, b, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
        using (Equiv.addRight i).tsum_eq (b x)
    simp_rw [ψ, div_pow, shift, Real.sq_sqrt (pos x hx).le]
    rw [tsum_div_const]
    exact div_self (pos x hx).ne'

lemma cutoff_χBigRad : RadCutoff χBigRad (1 / 4) 3 ∧
    ∀ x ∈ Icc (1 / 3) (5 / 2), ∀ᶠ y in 𝓝 x, χBigRad y = 1 := /-impl-/ by
  apply Classical.epsilon_spec (p := fun g =>
    RadCutoff g (1 / 4) 3 ∧ ∀ x ∈ Icc (1 / 3) (5 / 2), ∀ᶠ y in 𝓝 x, g y = 1)
  obtain ⟨φ, hφ, br, bs, one⟩ := exists_window_bump (G := ℝ)
    (K := Icc (1 / 3) (5 / 2)) (U := Ioo (1 / 4) 3) isCompact_Icc isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  exact ⟨φ, ⟨hφ, br, bs⟩, one⟩

-- begin internal

private lemma RadCutoff.window {φ : ℝ → ℝ} {a b : ℝ} (h : RadCutoff φ a b) (ha : 0 ≤ a)
    (hb : b ≤ 3) : Window (d := d) (φ ∘ len) := by
  have hs : tsupport (φ ∘ len) ⊆ {x : X d | ‖x‖ < Real.pi ∧ x ≠ 0} := by
    intro x hx
    obtain ⟨hl, hr⟩ := h.supp (tsupport_comp_subset_preimage _ continuous_len hx)
    exact ⟨(norm_le_len x).trans_lt (hr.trans (hb.trans_lt Real.pi_gt_three)),
      len_pos.mp (ha.trans_lt hl)⟩
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), hs⟩
  by_cases hx : x = 0
  · have hn : x ∉ tsupport (φ ∘ len) := fun hh => (hs hh).2 hx
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  · exact h.smooth.contDiffAt.comp x (contDiffAt_len hx)

-- end internal

lemma window_χ : Window (d := d) χ := /-impl-/ by
  exact partition_χRad.toRadCutoff.window (by norm_num) (by norm_num)

lemma window_χBig : Window (d := d) χBig := /-impl-/ by
  exact cutoff_χBigRad.1.window (by norm_num) le_rfl

lemma χ_mem (x : X d) : χ x ∈ Icc 0 1 := /-impl-/ by
  exact partition_χRad.range _

lemma χBig_mem (x : X d) : χBig x ∈ Icc 0 1 := /-impl-/ by
  exact cutoff_χBigRad.1.range _

lemma tsupport_χ : tsupport (χ (d := d)) ⊆ {x | len x ∈ Ioo (1 / 2) 2} := /-impl-/ by
  exact fun _ hx => partition_χRad.supp (tsupport_comp_subset_preimage _ continuous_len hx)

lemma tsupport_χBig : tsupport (χBig (d := d)) ⊆ {x | len x ∈ Ioo (1 / 4) 3} := /-impl-/ by
  exact fun _ hx => cutoff_χBigRad.1.supp (tsupport_comp_subset_preimage _ continuous_len hx)

lemma χBig_one (hx : len x ∈ Icc (1 / 3) (5 / 2)) :
    ∀ᶠ y in 𝓝 x, χBig y = 1 := /-impl-/ by
  exact continuous_len.continuousAt.eventually (cutoff_χBigRad.2 _ hx)

lemma sum_patch_χ_sq (hx : x ≠ 0) : ∑' i, patch i χ x ^ 2 = 1 := /-impl-/ by
  simpa [patch, χ] using partition_χRad.sum _ (len_pos.mpr hx)

lemma exists_patch_χ (hx : x ≠ 0) : ∃ i, 1 / 2 ≤ patch i χ x := /-impl-/ by
  obtain ⟨i, hil, hir⟩ := exists_index zero_lt_one (len_pos.mpr hx)
  have nz j (h : patch j χ x ≠ 0) : j = i ∨ j = i - 1 := by
    obtain ⟨l, r⟩ := tsupport_χ (subset_tsupport _ h)
    simp only [len_smul, abs_of_pos (show (0 : ℝ) < 2 ^ j from by positivity)] at l r
    have mono : StrictMono (fun n : ℤ => 2 ^ n * len x) := fun _ _ h =>
      mul_lt_mul_of_pos_right (zpow_right_strictMono₀ (by norm_num) h) (len_pos.mpr hx)
    have h1 : j < i + 1 := mono.lt_iff_lt.mp (by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; linarith only [hil, r])
    have h2 : i < j + 2 := mono.lt_iff_lt.mp (by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; linarith only [hir, l])
    omega
  have hs := sum_patch_χ_sq hx
  rw [tsum_eq_sum (s := {i, i - 1})] at hs
  · rw [Finset.sum_pair (by omega : i ≠ i - 1)] at hs
    by_contra! h
    have hh (j : ℤ) := pow_le_pow_left₀ (show 0 ≤ patch j χ x from (χ_mem _).1) (h j).le 2
    linarith only [hs, hh i, hh (i - 1)]
  · intro j hj; by_contra hh; exact hj (by simpa using nz j (by simpa using hh))

end windows

section periodNorm

variable {a b : ℤ → ℝ}

lemma periodNorm_nonneg (k : ℕ) (a : ℤ → ℝ) : 0 ≤ periodNorm k a := /-impl-/ by
  exact Real.sqrt_nonneg _

lemma periodNorm_sq (k : ℕ) (a : ℤ → ℝ) :
    periodNorm k a ^ 2 = ∑ i ∈ Finset.range k, (a i) ^ 2 := /-impl-/ by
  exact Real.sq_sqrt (by positivity)

lemma periodNorm_const (k : ℕ) (c : ℝ) : periodNorm k (fun _ => c) = √k * |c| := /-impl-/ by
  simp [periodNorm, Real.sqrt_mul, Real.sqrt_sq_eq_abs]

lemma periodNorm_mul (k : ℕ) (c : ℝ) (a : ℤ → ℝ) :
    periodNorm k (fun i => c * a i) = |c| * periodNorm k a := /-impl-/ by
  simp [periodNorm, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma periodNorm_mono (k : ℕ) (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) :
    periodNorm k a ≤ periodNorm k b := /-impl-/ by
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ (ha _) (h _) _))

lemma periodNorm_cauchy (k : ℕ) (a b : ℤ → ℝ) :
    ∑ i ∈ Finset.range k, a i * b i ≤ periodNorm k a * periodNorm k b := /-impl-/ by
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma periodNorm_add_le (k : ℕ) (a b : ℤ → ℝ) :
    periodNorm k (fun i => a i + b i) ≤ periodNorm k a + periodNorm k b := /-impl-/ by
  apply le_of_sq_le_sq _ (add_nonneg (periodNorm_nonneg ..) (periodNorm_nonneg ..))
  rw [periodNorm_sq, add_sq, periodNorm_sq, periodNorm_sq]
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  gcongr
  exact periodNorm_cauchy ..

lemma periodNorm_sum_le {ι : Type*} (k : ℕ) (s : Finset ι) (u : ι → ℤ → ℝ) :
    periodNorm k (fun i => ∑ j ∈ s, u j i) ≤ ∑ j ∈ s, periodNorm k (u j) := /-impl-/ by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodNorm_const]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (periodNorm_add_le ..).trans (by gcongr)

lemma period_sum_shift {M : Type*} [AddCommMonoid M] {a : ℤ → M}
    (ha : Function.Periodic a (k : ℤ)) (j : ℤ) :
    ∑ i ∈ Finset.range k, a (i + j) = ∑ i ∈ Finset.range k, a i := /-impl-/ by
  have step (j : ℤ) :
      ∑ i ∈ Finset.range k, a (i + (j + 1)) = ∑ i ∈ Finset.range k, a (i + j) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      congr 1
      · simp [add_left_comm, add_comm]
      · convert ha j using 1 <;> simp [add_comm, add_left_comm]
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih => rw [step, ih]
  | pred j ih => rw [← step, sub_add_cancel, ih]

lemma periodNorm_shift (ha : Function.Periodic a (k : ℤ)) (j : ℤ) :
    periodNorm k (fun i => a (i + j)) = periodNorm k a := /-impl-/ by
  unfold periodNorm
  rw [period_sum_shift (a := fun i => (a i) ^ 2) (fun i => by simp only [ha _])]

lemma le_periodNorm (ha : Function.Periodic a (k : ℤ)) (hk : 0 < k) (i : ℤ) :
    a i ≤ periodNorm k a := /-impl-/ by
  rw [←periodNorm_shift ha i]
  apply le_of_sq_le_sq _ (periodNorm_nonneg ..)
  rw [periodNorm_sq]
  simpa using (Finset.single_le_sum (f := fun j : ℕ => (a (j + i)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk))

end periodNorm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t r q : ℝ} {φ : X d → ℝ} {f g : X d → E} {x : X d}

section loc

lemma per_loc (φ : X d → ℝ) (i : ℤ) (f : X d → E) : Torus.Per (loc φ i f) := /-impl-/ by
  exact Torus.per_roll _

lemma Per.loc_periodic (hf : Per k f) (φ : X d → ℝ) :
    Function.Periodic (fun i => loc φ i f) (k : ℤ) := /-impl-/ by
  intro i; simp only [loc, hf.patch_periodic _]

lemma loc_patch (φ : X d → ℝ) (i j : ℤ) (f : X d → E) :
    loc φ i (patch j f) = loc φ (i + j) f := /-impl-/ by
  simp only [loc, patch_patch]

lemma Window.loc_apply (hw : Window φ) (i : ℤ) (f : X d → E) (hx : x ∈ Torus.cube d) :
    loc φ i f x = φ x • patch i f x := /-impl-/ by
  refine Torus.roll_eqOn_cube ?_ hx
  exact fun _ h => hw.in_cube (subset_tsupport _ (smul_ne_zero_iff.mp h).1)

lemma Window.loc_eval (hw : Window φ) (x : X d) :
    ∃ y, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] i (f : X d → E),
      loc φ i f x = φ y • patch i f y := /-impl-/ by
  obtain ⟨k, hk, -⟩ := Torus.existsUnique_cube x
  exact ⟨_, fun i f => (per_loc φ i f x k).symm.trans (hw.loc_apply i f hk)⟩

lemma Window.loc_congr (hw : Window φ) (i : ℤ) (h : ∀ x, x ≠ 0 → f x = g x) :
    loc φ i f = loc φ i g := /-impl-/ by
  funext x; obtain ⟨y, ey⟩ := hw.loc_eval x
  by_cases hy : y = 0
  · simp [ey, hy, hw.zero]
  · rw [ey, ey, patch, patch, h _ (smul_ne_zero (by positivity) hy)]

lemma Window.loc_zero (hw : Window φ) (i : ℤ) : loc φ i (0 : X d → E) = 0 := /-impl-/ by
  funext x; obtain ⟨y, ey⟩ := hw.loc_eval x
  simp [ey, patch]

lemma Window.loc_add (hw : Window φ) (i : ℤ) (f g : X d → E) :
    loc φ i (f + g) = loc φ i f + loc φ i g := /-impl-/ by
  funext x; obtain ⟨y, ey⟩ := hw.loc_eval x
  simp [ey, patch]

lemma Window.loc_smul (hw : Window φ) (i : ℤ) (a : ℝ) (f : X d → E) :
    loc φ i (a • f) = a • loc φ i f := /-impl-/ by
  funext x; obtain ⟨y, ey⟩ := hw.loc_eval x
  simp [ey, patch, smul_comm a]

lemma Window.loc_neg (hw : Window φ) (i : ℤ) (f : X d → E) :
    loc φ i (-f) = -loc φ i f := /-impl-/ by
  simpa using hw.loc_smul i (-1) f

lemma Window.loc_sub (hw : Window φ) (i : ℤ) (f g : X d → E) :
    loc φ i (f - g) = loc φ i f - loc φ i g := /-impl-/ by
  rw [sub_eq_add_neg, hw.loc_add, hw.loc_neg, sub_eq_add_neg]

lemma Window.loc_clm (hw : Window φ) (i : ℤ) (A : E →L[ℝ] F) (f : X d → E) :
    loc φ i (fun x => A (f x)) = fun x => A (loc φ i f x) := /-impl-/ by
  funext x; obtain ⟨y, ey⟩ := hw.loc_eval x
  simp [ey, patch]

lemma Window.eventually_zero (hw : Window φ) : φ =ᶠ[𝓝 0] 0 := /-impl-/
  notMem_tsupport_iff_eventuallyEq.mp (fun h => (hw.supp h).2 rfl)

lemma Window.continuous_loc (hw : Window φ) (i : ℤ)
    (h : ∀ x, x ≠ 0 → ContinuousAt f x) : Continuous (loc φ i f) := /-impl-/ by
  refine Torus.continuous_roll hw.compact.smul_right
    (continuous_iff_continuousAt.mpr (fun x => ?_))
  by_cases hx : x = 0
  · subst x; apply (continuousAt_const (y := (0 : E))).congr
    filter_upwards [hw.eventually_zero] with y hy
    simp [hy]
  · have hc : ContinuousAt (patch i f) x :=
      ContinuousAt.comp (f := fun y => (2 : ℝ) ^ i • y)
        (h _ (smul_ne_zero (by positivity) hx)) (by fun_prop)
    exact hw.smooth.continuous.continuousAt.smul hc

/-- Pointwise recovery with bounded coefficient (independent of `f`). -/
lemma exists_loc_eval (hx : x ≠ 0) :
    ∃ i y, ∃ c : ℝ, |c| ≤ 2 ∧ ∀ f : X d → E, f x = c • loc χ i f y := /-impl-/ by
  obtain ⟨i, hi⟩ := exists_patch_χ hx
  let y := (2 : ℝ) ^ i • x
  change 1 / 2 ≤ χ y at hi
  have hy : 0 < χ y := lt_of_lt_of_le (by norm_num) hi
  refine ⟨-i, y, (χ y)⁻¹, ?_, fun f => ?_⟩
  · rw [abs_inv, abs_of_pos hy, inv_le_comm₀ hy (by norm_num), ← one_div]; exact hi
  · rw [window_χ.loc_apply _ _ (window_χ.in_cube (subset_tsupport _ hy.ne')), inv_smul_smul₀ hy.ne']
    simp only [patch, zpow_neg, y, inv_smul_smul₀ (show (2 : ℝ) ^ i ≠ 0 by positivity)]

end loc

section glue

lemma Window.glue_zero (hw : Window φ) (u : ℤ → X d → E) :
    glue φ u 0 = 0 := /-impl-/ by
  simp [glue, patch, hw.zero]

lemma Window.glue_compact (hw : Window φ) {K : Set (X d)} (hc : IsCompact K) (h : 0 ∉ K) :
    ∃ s : Finset ℤ, (∀ x ∈ K, ∀ i ∉ s, patch (-i) φ x = 0) ∧
      ∀ x ∈ K, ∀ u : ℤ → X d → E,
        glue φ u x = ∑ i ∈ s, patch (-i) φ x • patch (-i) (u i) x := /-impl-/ by
  let S := (hw.finite_on hc h).preimage (neg_injective.injOn)
  have hs x (hx : x ∈ K) i (hi : i ∉ S.toFinset) : patch (-i) φ x = 0 := by
    by_contra hh; exact hi (S.mem_toFinset.mpr ⟨x, hx, hh⟩)
  refine ⟨_, hs, fun x hx u => tsum_eq_sum (fun i hi => ?_)⟩
  rw [hs x hx i hi, zero_smul]

lemma Window.glue_local (hw : Window φ) (hx : x ≠ 0) :
    ∃ s : Finset ℤ, ∀ᶠ y in 𝓝 x,
      ∀ u : ℤ → X d → E,
        glue φ u y = ∑ i ∈ s, patch (-i) φ y • patch (-i) (u i) y := /-impl-/ by
  obtain ⟨K, hc, hxK, hK⟩ :=
    exists_compact_subset isClosed_singleton.isOpen_compl (show x ∈ {0}ᶜ from hx)
  obtain ⟨s, -, hs⟩ := hw.glue_compact (E := E) hc (fun h => hK h rfl)
  exact ⟨s, mem_of_superset (mem_interior_iff_mem_nhds.mp hxK) hs⟩

/-- Reconstruction from localized packets. -/
lemma glue_loc (f : X d → E) (hx : x ≠ 0) :
    glue χ (fun i => loc χ i f) x = f x := /-impl-/ by
  have hs := sum_patch_χ_sq hx
  have sm : Summable (fun i => patch i χ x ^ 2) :=
    summable_of_hasFiniteSupport ((window_χ.finite x).subset (by simp [Function.support]))
  rw [glue, ← (Equiv.neg ℤ).tsum_eq]
  conv_rhs => rw [← one_smul ℝ (f x), ← hs, ← sm.tsum_smul_const]
  refine tsum_congr (fun i => ?_)
  simp only [Equiv.neg_apply, neg_neg]
  by_cases hi : patch i χ x = 0
  · simp [hi]
  have hm := window_χ.in_cube (subset_tsupport _ hi)
  rw [patch, patch, window_χ.loc_apply _ _ hm, patch, smul_smul, sq, zpow_neg]
  rw [inv_smul_smul₀ (by positivity)]

lemma Window.continuous_glue (hw : Window φ)
    {u : ℤ → X d → E} (hu : ∀ i, Continuous (u i)) (x : X d) (hx : x ≠ 0) :
    ContinuousAt (glue φ u) x := /-impl-/ by
  obtain ⟨s, hs⟩ := hw.glue_local (E := E) hx
  have hc := hw.smooth.continuous
  apply ContinuousAt.congr _ (hs.mono (fun y hy => (hy u).symm))
  unfold patch; fun_prop

lemma patch_glue (φ : X d → ℝ) (u : ℤ → X d → E) (j : ℤ) :
    patch j (glue φ u) = glue φ fun i => u (i + j) := /-impl-/ by
  funext x; rw [patch, glue, ← (Equiv.addRight j).tsum_eq]
  simp only [glue, Equiv.coe_addRight, patch, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    show ∀ i, -(i + j) + j = -i from fun i => by omega]

lemma per_glue (φ : X d → ℝ) {u : ℤ → X d → E}
    (hu : Function.Periodic u (k : ℤ)) : Per k (glue φ u) := /-impl-/ by
  intro x; simpa [patch, hu _] using congrFun (patch_glue φ u k) x

lemma Window.glue_add (hw : Window φ) (u v : ℤ → X d → E) :
    glue φ (u + v) = glue φ u + glue φ v := /-impl-/ by
  funext x; by_cases hx : x = 0
  · simp [hx, hw.glue_zero]
  obtain ⟨_, hs⟩ := hw.glue_local (E := E) hx
  simp [hs.self_of_nhds, patch, Finset.sum_add_distrib]

lemma Window.glue_smul (hw : Window φ) (a : ℝ) (u : ℤ → X d → E) :
    glue φ (a • u) = a • glue φ u := /-impl-/ by
  funext x; by_cases hx : x = 0
  · simp [hx, hw.glue_zero]
  obtain ⟨_, hs⟩ := hw.glue_local (E := E) hx
  simp [hs.self_of_nhds, patch, Finset.smul_sum, smul_comm a]

lemma Window.glue_sub (hw : Window φ) (u v : ℤ → X d → E) :
    glue φ (u - v) = glue φ u - glue φ v := /-impl-/ by
  rw [sub_eq_add_neg, hw.glue_add, ← neg_one_smul ℝ v, hw.glue_smul, neg_one_smul, sub_eq_add_neg]

end glue

/-! ## Norm algebra -/

/-- `Has.cont` is an API convenience, recovered here via gluing. -/
lemma has_of_loc (hp : Per k f) (h : ∀ i, Torus.Has s (loc χ i f)) :
    Has k s f := by
  exact ⟨hp, fun x hx =>
    (window_χ.continuous_glue (fun i => (h i).cont) x hx).congr
      ((eventually_ne_nhds hx).mono (fun _ => glue_loc f)), h⟩

lemma bd_of_loc {a : ℤ → ℝ} (hp : Per k f) (h : ∀ i, Torus.Bd s (loc χ i f) (a i)) :
    Bd k s f (periodNorm k a) := by
  exact ⟨has_of_loc hp (fun i => (h i).has),
    periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..) (fun i => (h i).le)⟩

lemma hnorm_nonneg (k : ℕ) (s : ℝ) (f : X d → E) : 0 ≤ hnorm k s f := by
  exact periodNorm_nonneg ..

lemma Bd.has (hf : Bd k s f r) : Has k s f := hf.1

lemma Bd.le (hf : Bd k s f r) : hnorm k s f ≤ r := hf.2

lemma Has.bd (hf : Has k s f) : Bd k s f (hnorm k s f) := ⟨hf, le_rfl⟩

lemma Bd.ub (hf : Bd k s f r) (hk : 0 < k) : Ub s f r := by
  intro i
  refine (hf.has.has i).bd.mono ((le_periodNorm ?_ hk i).trans hf.le)
  exact (hf.has.per.loc_periodic χ).comp (Torus.hnorm s)

lemma Ub.has (hf : Ub s f r) (hp : Per k f) : Has k s f := by
  exact has_of_loc hp (fun i => (hf i).has)

lemma Ub.cont (hf : Ub s f r) (x : X d) (hx : x ≠ 0) : ContinuousAt f x := by
  exact (hf.has (per_zero_length f)).cont x hx

lemma Ub.bd (hf : Ub s f r) (hp : Per k f) : Bd k s f (√k * r) := by
  simpa [periodNorm_const, abs_of_nonneg (hf 0).nonneg] using bd_of_loc hp hf

lemma Bd.nonneg (hf : Bd k s f r) : 0 ≤ r := by
  exact (hnorm_nonneg ..).trans hf.le

lemma Bd.mono (hf : Bd k s f r) (h : r ≤ q) : Bd k s f q := by
  exact ⟨hf.has, hf.le.trans h⟩

/-- Default envelope. -/
def locEnv (s : ℝ) (f : X d → E) (i : ℤ) := Torus.hnorm s (loc χ i f)

lemma Has.base (h : Has k s f) (i : ℤ) : Torus.Bd s (loc χ i f) (locEnv s f i) := (h.has i).bd

lemma Per.periodic_locEnv (hf : Per k f) (s : ℝ) : Function.Periodic (locEnv s f) (k : ℤ) :=
  (hf.loc_periodic χ).comp _

lemma ub_zero (s : ℝ) : Ub s (0 : X d → E) 0 := by
  intro i; rw [window_χ.loc_zero]; exact Torus.bd_zero _

lemma bd_zero (k : ℕ) (s : ℝ) : Bd k s (0 : X d → E) 0 := by
  simpa using (ub_zero (d := d) (E := E) s).bd (k := k) (fun _ => rfl)

lemma Bd.lower (hf : Bd k s f r) (h : t ≤ s) : Bd k t f r := by
  exact (bd_of_loc hf.has.per (fun i => (hf.has.base i).lower h)).mono hf.le

lemma Bd.add (hf : Bd k s f r) (hg : Bd k s g q) : Bd k s (f + g) (r + q) := by
  refine (bd_of_loc (a := fun i => locEnv s f i + locEnv s g i) ?_ ?_).mono
    ((periodNorm_add_le ..).trans (add_le_add hf.le hg.le))
  · intro x; simp [hf.has.per _, hg.has.per _]
  · intro i; rw [window_χ.loc_add]; exact (hf.has.base i).add (hg.has.base i)

lemma Bd.neg (hf : Bd k s f r) : Bd k s (-f) r := by
  refine (bd_of_loc (a := locEnv s f) ?_ ?_).mono hf.le
  · intro x; simp [hf.has.per _]
  · intro i; rw [window_χ.loc_neg]; exact (hf.has.base i).neg

lemma Bd.sub (hf : Bd k s f r) (hg : Bd k s g q) : Bd k s (f - g) (r + q) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Bd.smul (hf : Bd k s f r) (a : ℝ) : Bd k s (a • f) (‖a‖ * r) := by
  refine (bd_of_loc (a := fun i => ‖a‖ * locEnv s f i) ?_ ?_).mono ?_
  · intro x; simp [hf.has.per _]
  · intro i; rw [window_χ.loc_smul]; exact (hf.has.base i).smul a
  · rw [periodNorm_mul, abs_norm]; exact mul_le_mul_of_nonneg_left hf.le (norm_nonneg _)

lemma Bd.clm (hf : Bd k s f r) (A : E →L[ℝ] F) :
    Bd k s (fun x => A (f x)) (‖A‖ * r) := by
  refine (bd_of_loc (a := fun i => ‖A‖ * locEnv s f i) ?_ ?_).mono ?_
  · exact fun x => congrArg A (hf.has.per x)
  · intro i; rw [window_χ.loc_clm]; exact (hf.has.base i).clm A
  · rw [periodNorm_mul, abs_norm]; exact mul_le_mul_of_nonneg_left hf.le (norm_nonneg _)

lemma Bd.congr (hf : Bd k s f r) (h : ∀ x, x ≠ 0 → f x = g x) : Bd k s g r := by
  refine (bd_of_loc (a := locEnv s f) (hf.has.per.congr h) ?_).mono hf.le
  intro i; rw [← window_χ.loc_congr i h]; exact hf.has.base i

lemma Bd.patch (hf : Bd k s f r) (i : ℤ) : Bd k s (patch i f) r := by
  refine (bd_of_loc (a := fun j => locEnv s f (j + i)) (hf.has.per.patch i) ?_).mono ?_
  · intro j; rw [loc_patch]; exact hf.has.base _
  · rw [periodNorm_shift (hf.has.per.periodic_locEnv s)]; exact hf.le

lemma Ub.nonneg (hf : Ub s f r) : 0 ≤ r := by
  exact (hf 0).nonneg

lemma Ub.mono (hf : Ub s f r) (h : r ≤ q) : Ub s f q := by
  exact fun i => (hf i).mono h

lemma Ub.lower (hf : Ub s f r) (h : t ≤ s) : Ub t f r := by
  exact fun i => (hf i).lower h

lemma Ub.add (hf : Ub s f r) (hg : Ub s g q) : Ub s (f + g) (r + q) := by
  intro i; rw [window_χ.loc_add]; exact (hf i).add (hg i)

lemma Ub.sub (hf : Ub s f r) (hg : Ub s g q) : Ub s (f - g) (r + q) := by
  intro i; rw [window_χ.loc_sub]; exact (hf i).sub (hg i)

lemma Ub.neg (hf : Ub s f r) : Ub s (-f) r := by
  intro i; rw [window_χ.loc_neg]; exact (hf i).neg

lemma Ub.smul (hf : Ub s f r) (a : ℝ) : Ub s (a • f) (‖a‖ * r) := by
  intro i; rw [window_χ.loc_smul]; exact (hf i).smul a

lemma Ub.clm (hf : Ub s f r) (A : E →L[ℝ] F) :
    Ub s (fun x => A (f x)) (‖A‖ * r) := by
  intro i; rw [window_χ.loc_clm]; exact (hf i).clm A

lemma Ub.congr (hf : Ub s f r) (h : ∀ x, x ≠ 0 → f x = g x) : Ub s g r := by
  intro i; rw [←window_χ.loc_congr i h]; exact hf i

lemma Ub.patch (hf : Ub s f r) (i : ℤ) : Ub s (patch i f) r := by
  intro j; rw [loc_patch]; exact hf _

lemma has_zero (k : ℕ) (s : ℝ) : Has k s (0 : X d → E) := by
  exact (bd_zero k s).has

lemma Has.lower (hf : Has k s f) (h : t ≤ s) : Has k t f := by
  exact (hf.bd.lower h).has

lemma Has.add (hf : Has k s f) (hg : Has k s g) : Has k s (f + g) := by
  exact (hf.bd.add hg.bd).has

lemma Has.sub (hf : Has k s f) (hg : Has k s g) : Has k s (f - g) := by
  exact (hf.bd.sub hg.bd).has

lemma Has.neg (hf : Has k s f) : Has k s (-f) := by
  exact hf.bd.neg.has

lemma Has.smul (hf : Has k s f) (a : ℝ) : Has k s (a • f) := by
  exact (hf.bd.smul a).has

lemma Has.clm (hf : Has k s f) (A : E →L[ℝ] F) :
    Has k s (fun x => A (f x)) := by
  exact (hf.bd.clm A).has

lemma Has.congr (hf : Has k s f) (h : ∀ x, x ≠ 0 → f x = g x) : Has k s g := by
  exact (hf.bd.congr h).has

lemma Has.patch (hf : Has k s f) (i : ℤ) : Has k s (patch i f) := by
  exact (hf.bd.patch i).has

@[simp] lemma hnorm_zero (k : ℕ) (s : ℝ) : hnorm k s (0 : X d → E) = 0 := by
  exact le_antisymm (bd_zero k s).le (hnorm_nonneg ..)

lemma Has.hnorm_add_le (hf : Has k s f) (hg : Has k s g) :
    hnorm k s (f + g) ≤ hnorm k s f + hnorm k s g := by
  exact (hf.bd.add hg.bd).le

lemma Has.hnorm_neg (hf : Has k s f) : hnorm k s (-f) = hnorm k s f := by
  simp only [hnorm, window_χ.loc_neg, (hf.has _).hnorm_neg]

lemma Has.hnorm_smul (hf : Has k s f) (a : ℝ) : hnorm k s (a • f) = ‖a‖ * hnorm k s f := by
  simp only [hnorm, window_χ.loc_smul, (hf.has _).hnorm_smul, periodNorm_mul, abs_norm]

lemma Per.hnorm_patch (hf : Per k f) (s : ℝ) (i : ℤ) : hnorm k s (DSS.patch i f) = hnorm k s f := by
  simp_rw [hnorm, loc_patch]
  exact periodNorm_shift (hf.periodic_locEnv s) i

lemma hnorm_congr (k : ℕ) (s : ℝ) (h : ∀ x, x ≠ 0 → f x = g x) : hnorm k s f = hnorm k s g := by
  simp only [hnorm, window_χ.loc_congr _ h]

variable {ι : Type*} {S : Finset ι} {u : ι → X d → E}

lemma bd_sum {b : ι → ℝ} (h : ∀ i ∈ S, Bd k s (u i) (b i)) :
    Bd k s (∑ i ∈ S, u i) (∑ i ∈ S, b i) := by
  rw [← S.sum_attach u, ← S.sum_attach b]
  exact Finset.sum_hom_rel (bd_zero ..) fun i _ _ => (h _ i.property).add

lemma has_sum (h : ∀ i ∈ S, Has k s (u i)) :
    Has k s (∑ i ∈ S, u i) := by
  exact (bd_sum (fun i hi => (h i hi).bd)).has

lemma ub_sum {b : ι → ℝ} (h : ∀ i ∈ S, Ub s (u i) (b i)) :
    Ub s (∑ i ∈ S, u i) (∑ i ∈ S, b i) := by
  rw [← S.sum_attach u, ← S.sum_attach b]
  exact Finset.sum_hom_rel (ub_zero s) fun i _ _ => (h _ i.property).add

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
