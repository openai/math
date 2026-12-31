module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Periodic cutoffs

Smooth spatially periodic cutoffs for periodic closed sets, by realizing the
torus in `ℂ³`. Also, periodization from the centered cube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-! ## The torus map -/

private def cis (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

private lemma cis_eq_iff (x y : ℝ) : cis x = cis y ↔ ∃ n : ℤ, x = y + n := by
  rw [cis, cis, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← add_mul, mul_left_inj' (mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)]
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.ofReal_inj]

private lemma smooth_cis : ContDiff ℝ ∞ cis :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private def wrap (x : V 4) : ℝ × (Fin 3 → ℂ) := (x 0, fun i => cis (sp x i))

private lemma smooth_wrap : ContDiff ℝ ∞ wrap :=
  (contDiff_apply ℝ ℝ 0).prodMk
    (contDiff_pi.mpr fun i => smooth_cis.comp (contDiff_apply ℝ ℝ i.succ))

private lemma wrap_add (x : V 4) (n : Freq) : wrap (x + latt4 n) = wrap x := by
  rw [wrap, wrap, time_add_latt4, sp_add_latt4]
  exact Prod.ext rfl (funext fun i => (cis_eq_iff _ _).mpr ⟨n i, rfl⟩)

private lemma of_wrap_eq {x y : V 4} (h : wrap x = wrap y) : ∃ n, x = y + latt4 n := by
  have ht : x 0 = y 0 := congrArg Prod.fst h
  choose n hn using fun i => (cis_eq_iff (sp x i) (sp y i)).mp
    (congrFun (congrArg Prod.snd h) i)
  have hs : sp x = sp y + latt n := funext hn
  exact ⟨n, (tx_sp x).symm.trans (by rw [ht, hs, tx_add_latt, tx_sp])⟩

private lemma isClosed_image_wrap {s : Set (V 4)} (hs : IsPeriodicSet4 s) (hc : IsClosed s) :
    IsClosed (wrap '' s) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  -- Reduce to compactness in a closed slab.
  obtain ⟨I, hI, hn⟩ := exists_compact_mem_nhds z.1
  have hk := (isCompact_slabReps hI).inter_left hc
  apply image_mono inter_subset_left (s := s ∩ slabReps I)
  apply (hk.image smooth_wrap.continuous).isClosed.closure_subset
  rw [mem_closure_iff_frequently] at hz ⊢
  refine (hz.and_eventually (continuous_fst.continuousAt hn)).mono ?_
  rintro _ ⟨⟨x, hx, rfl⟩, ht⟩
  refine ⟨reduce4 x, ⟨hs.reduce4_mem.mpr hx, reduce4_mem_slabReps ht⟩, ?_⟩
  obtain ⟨n, hn⟩ := exists_reduce4 x
  rw [hn, wrap_add]

private lemma cd_include : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) :=
  (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)

public theorem isClosed_copies4 {s : Set (V 4)} (hs : IsCompact s) : IsClosed (copies4 s) := by
  have he : copies4 s = wrap ⁻¹' (wrap '' s) := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, wrap_add x n⟩
    · rintro ⟨y, hy, he⟩
      obtain ⟨n, rfl⟩ := of_wrap_eq he
      exact ⟨n, hy⟩
  rw [he]
  exact (hs.image smooth_wrap.continuous).isClosed.preimage smooth_wrap.continuous

public theorem isClosed_copies {s : Set (V 3)} (hs : IsCompact s) : IsClosed (copies s) := by
  have he : copies s = tx 0 ⁻¹' (copies4 (tx 0 '' s)) := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, _, hn, tx_add_latt ..⟩
    · rintro ⟨n, y, hy, he⟩
      have h : x + latt n = y := by
        rw [← sp_tx 0 (x + latt n), tx_add_latt, ← he, sp_tx]
      exact ⟨n, h.symm ▸ hy⟩
  rw [he]
  exact (isClosed_copies4 (hs.image cd_include.continuous)).preimage cd_include.continuous

/-! ## Cutoffs -/

/-- Smooth cutoff, constant on neighborhoods of the two sets. -/
public theorem exists_contDiff_cutoff_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ s, χ x = 1) ∧ ∀ᶠ x in 𝓝ˢ t, χ x = 0 := by
  obtain ⟨f, h₀, h₁, hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ E) (n := ⊤) ht hs hd.symm
  exact ⟨f, f.contMDiff.contDiff, hb, h₁, h₀⟩

/-- Spatially periodic cutoff in spacetime. -/
public theorem exists_contDiff_cutoff4 (s t : Set (V 4))
    (hs : IsPeriodicSet4 s) (hcs : IsClosed s) (ht : IsPeriodicSet4 t) (hct : IsClosed t)
    (hd : Disjoint s t) :
    ∃ χ : V 4 → ℝ, PerOn univ χ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ s, χ x = 1) ∧ ∀ᶠ x in 𝓝ˢ t, χ x = 0 := by
  have hd' : Disjoint (wrap '' s) (wrap '' t) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨n, rfl⟩ := of_wrap_eq he
    exact disjoint_left.mp hd hx ((ht x n).mp hy)
  obtain ⟨χ, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_image_wrap hs hcs) (isClosed_image_wrap ht hct) hd'
  have hp : PerOn univ wrap := PerOn.mk fun x _ n => wrap_add x n
  exact ⟨χ ∘ wrap, hp.comp χ, hc.comp smooth_wrap, fun _ => hb _,
    (smooth_wrap.continuous.tendsto_nhdsSet (mapsTo_image wrap s)).eventually h₁,
    (smooth_wrap.continuous.tendsto_nhdsSet (mapsTo_image wrap t)).eventually h₀⟩

public theorem exists_contDiff_cutoff4_of_isCompact {s t : Set (V 4)}
    (hs : IsCompact s) (ht : IsPeriodicSet4 t) (hc : IsClosed t) (hd : Disjoint s t) :
    ∃ χ : V 4 → ℝ, PerOn univ χ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ s, χ x = 1) ∧ ∀ᶠ x in 𝓝ˢ t, χ x = 0 := by
  have hd' : Disjoint (copies4 s) t := by
    rw [disjoint_left]
    rintro x ⟨n, hn⟩ hx
    exact disjoint_left.mp hd hn ((ht x n).mpr hx)
  obtain ⟨χ, hp, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff4 _ _
    (isPeriodicSet4_copies4 s) (isClosed_copies4 hs) ht hc hd'
  exact ⟨χ, hp, hc, hb, h₁.filter_mono (nhdsSet_mono (subset_copies4 s)), h₀⟩

/-- Periodic cutoff in space. -/
public theorem exists_contDiff_cutoff (s t : Set (V 3))
    (hs : IsPeriodicSet s) (hcs : IsClosed s) (ht : IsPeriodicSet t) (hct : IsClosed t)
    (hd : Disjoint s t) :
    ∃ χ : V 3 → ℝ, IsPeriodic χ ∧ ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ s, χ x = 1) ∧ ∀ᶠ x in 𝓝ˢ t, χ x = 0 := by
  have hsp : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  have hp {s : Set (V 3)} (hs : IsPeriodicSet s) : IsPeriodicSet4 (sp ⁻¹' s) := by
    intro x n
    rw [mem_preimage, mem_preimage, sp_add_latt4, hs _ n]
  have hn (s : Set (V 3)) : Tendsto (tx 0) (𝓝ˢ s) (𝓝ˢ (sp ⁻¹' s)) :=
    cd_include.continuous.tendsto_nhdsSet (fun _ hx => by rwa [mem_preimage, sp_tx])
  obtain ⟨χ, hpχ, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff4 _ _
    (hp hs) (hcs.preimage hsp) (hp ht) (hct.preimage hsp) (hd.preimage _)
  exact ⟨χ ∘ tx 0, hpχ 0 trivial, hc.comp cd_include, fun _ => hb _,
    (hn s).eventually h₁, (hn t).eventually h₀⟩

public theorem exists_contDiff_cutoff_at {s : Set (V 3)} {x : V 3}
    (hs : IsPeriodicSet s) (hos : IsOpen s) (hx : x ∈ s) :
    ∃ χ : V 3 → ℝ, IsPeriodic χ ∧ ContDiff ℝ ∞ χ ∧ (∀ y, χ y ∈ Icc 0 1) ∧
      (∀ᶠ y in 𝓝 x, χ y = 1) ∧ ∀ᶠ y in 𝓝ˢ sᶜ, χ y = 0 := by
  have hd : Disjoint (copies {x}) sᶜ := by
    rw [disjoint_left]
    rintro y ⟨n, hn⟩ hy
    exact hy ((hs y n).mp (by rwa [mem_singleton_iff.mp hn]))
  obtain ⟨χ, hp, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff _ _
    (isPeriodicSet_copies _) (isClosed_copies isCompact_singleton) hs.compl hos.isClosed_compl hd
  have hx' : x ∈ copies {x} := subset_copies _ rfl
  exact ⟨χ, hp, hc, hb, h₁.filter_mono (nhds_le_nhdsSet hx'), h₀⟩

@[expose] public section

/-! ## Periodization -/

variable {I : Set ℝ} {E : Type*}

def periodize (f : V 3 → E) (x : V 3) : E := f (reduce x)

def periodize4 (f : V 4 → E) (x : V 4) : E := f (reduce4 x)

lemma isPeriodic_periodize (f : V 3 → E) : IsPeriodic (periodize f) :=
  isPeriodic_reduce.comp f

lemma perOn_periodize4 (f : V 4 → E) : PerOn I (periodize4 f) :=
  perOn_reduce4.comp f

lemma periodize_eq (f : V 3 → E) {x : V 3} (hx : ‖x‖ < 1 / 2) : periodize f x = f x :=
  congrArg f (reduce_eq hx)

lemma periodize4_eq (f : V 4 → E) {x : V 4} (hx : ‖sp x‖ < 1 / 2) : periodize4 f x = f x :=
  congrArg f (reduce4_eq hx)

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}

/-- A smooth field (on a slab), constant away from a smaller cube,
is still smooth after periodization. -/
lemma contDiffOn_periodize4 {f : V 4 → E} (hf : ContDiffOn ℝ k f (slab I))
    {r : ℝ} (hr : r < 1 / 2) {a : E} (ha : ∀ x ∈ slab I, r < ‖sp x‖ → f x = a) :
    ContDiffOn ℝ k (periodize4 f) (slab I) := by
  intro x hx
  rcases lt_or_ge ‖sp (reduce4 x)‖ (1 / 2) with h | h
  · obtain ⟨n, hn⟩ := exists_reduce4 x
    rw [hn] at h
    have hc : ContDiffOn ℝ k (fun y => f (y + latt4 n)) (slab I) :=
      hf.comp (contDiffOn_id.add contDiffOn_const) (fun _ => (add_latt4_mem_slab n).mpr)
    have he : periodize4 f =ᶠ[𝓝 x] fun y => f (y + latt4 n) :=
      (reduce4_eventuallyEq h).mono fun _ hy => congrArg f hy
    exact (hc x hx).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
  · have c : Continuous (fun x : V 4 => ‖sp (reduce4 x)‖) := by
      simp_rw [sp_reduce4]
      exact continuous_norm_reduce.comp (txCLE 3).symm.continuous.snd
    have ev : ∀ᶠ y in 𝓝 x, r < ‖sp (reduce4 y)‖ :=
      (isOpen_lt continuous_const c).eventually_mem (hr.trans_le h)
    have he : periodize4 f =ᶠ[𝓝[slab I] x] (fun _ => a) := by
      filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      exact ha _ (reduce4_mem_slabReps hy').1 hy
    exact contDiffWithinAt_const.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma contDiff_periodize4 {f : V 4 → E} (hf : ContDiff ℝ k f)
    {r : ℝ} (hr : r < 1 / 2) {a : E} (ha : ∀ x, r < ‖sp x‖ → f x = a) :
    ContDiff ℝ k (periodize4 f) :=
  contDiffOn_univ.mp (contDiffOn_periodize4 (I := univ) hf.contDiffOn hr (fun x _ => ha x))

lemma contDiff_periodize {f : V 3 → E} (hf : ContDiff ℝ k f)
    {r : ℝ} (hr : r < 1 / 2) {a : E} (ha : ∀ x, r < ‖x‖ → f x = a) :
    ContDiff ℝ k (periodize f) := by
  have h := contDiff_periodize4 (hf.comp (txCLE 3).symm.contDiff.snd) hr
    (fun x => ha (sp x))
  have i : ContDiff ℝ k (tx 0 : V 3 → V 4) :=
    (txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine contDiffOn_univ.mp ((h.comp i).contDiffOn.congr (fun x _ => ?_))
  change f (reduce x) = f (sp (reduce4 (tx 0 x)))
  rw [sp_reduce4, sp_tx]

end

/-! ## Smooth periodic extension of the local identity -/

open Metric

/-- Extend the identity from a small ball, into an arbitrarily slightly
larger ball. Periodic in the space variables. -/
lemma exists_contDiff_periodic_local_id_ball4 (x : V 4) {r R : ℝ}
    (hr : r < 1 / 2) (hR : 0 < R) (h : r < R) :
    ∃ f, PerOn univ f ∧ ContDiff ℝ ∞ f ∧
      (∀ y, f y ∈ ball x R) ∧ EqOn f id (closedBall x r) := by
  obtain ⟨t, hrt, ht⟩ := exists_between (lt_min hr h)
  have hd : Disjoint (closedBall (0 : V 4) r) (ball 0 t)ᶜ :=
    disjoint_compl_right_iff_subset.mpr (closedBall_subset_ball hrt)
  obtain ⟨χ, hc, hb, h₁, h₀⟩ := exists_contDiff_cutoff_of_isClosed
    isClosed_closedBall isOpen_ball.isClosed_compl hd
  let u (z : V 4) := χ z • z
  have hzero : ∀ z, t ≤ ‖z‖ → u z = 0 := by
    intro z hz
    have hz' : z ∈ (ball 0 t)ᶜ := by rwa [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    have he := (h₀.filter_mono (nhds_le_nhdsSet hz')).self_of_nhds
    exact smul_eq_zero_of_left he _
  have hsp (z : V 4) : ‖sp z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z i.succ
  have c : ContDiff ℝ ∞ (periodize4 u) :=
    contDiff_periodize4 (hc.smul contDiff_id) (lt_min_iff.mp ht).1
      (fun z hz => hzero z (hz.le.trans (hsp z)))
  refine ⟨fun y => periodize4 u (y - x) + x, ?_,
    (c.comp (contDiff_id.sub contDiff_const)).add contDiff_const, ?_, ?_⟩
  · refine PerOn.mk fun y _ n => ?_
    rw [add_sub_right_comm, periodize4, reduce4_add_latt4, periodize4]
  · intro y
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, periodize4]
    generalize reduce4 (y - x) = z
    rcases le_or_gt t ‖z‖ with hz | hz
    · rwa [hzero z hz, norm_zero]
    · calc
        ‖u z‖ ≤ ‖χ z‖ * ‖z‖ := norm_smul_le _ _
        _ ≤ ‖z‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hb z).2
        _ < R := hz.trans (lt_min_iff.mp ht).2
  · intro y hy
    have hyle : ‖y - x‖ ≤ r := by rwa [← dist_eq_norm]
    have hy' : y - x ∈ closedBall 0 r := by rwa [mem_closedBall, dist_zero_right]
    have he := (h₁.filter_mono (nhds_le_nhdsSet hy')).self_of_nhds
    change periodize4 u (y - x) + x = y
    rw [periodize4_eq u ((hsp _).trans_lt (hyle.trans_lt hr))]
    change χ (y - x) • (y - x) + x = y
    rw [he, one_smul, sub_add_cancel]

lemma exists_contDiff_periodic_local_id_ball (x : V 3) {r R : ℝ}
    (hr : r < 1 / 2) (hR : 0 < R) (h : r < R) :
    ∃ f, IsPeriodic f ∧ ContDiff ℝ ∞ f ∧
      (∀ y, f y ∈ ball x R) ∧ EqOn f id (closedBall x r) := by
  obtain ⟨f, hp, hc, hb, he⟩ := exists_contDiff_periodic_local_id_ball4 (tx 0 x) hr hR h
  have hsp (z : V 4) : ‖sp z‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => norm_le_pi_norm z i.succ
  refine ⟨fun y => sp (f (tx 0 y)), (hp 0 trivial).comp sp,
    (txCLE 3).symm.contDiff.snd.comp (hc.comp cd_include), ?_, ?_⟩
  · intro y
    rw [mem_ball, dist_eq_norm, ← sp_tx 0 x]
    exact (hsp (f (tx 0 y) - tx 0 x)).trans_lt (by rw [← dist_eq_norm]; exact hb _)
  · intro y hy
    have hy' : tx 0 y ∈ closedBall (tx 0 x) r := by
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hy
      refine le_trans ?_ hy
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      intro i
      rw [Pi.sub_apply]
      cases i using Fin.cases with
      | zero => rw [tx_zero, tx_zero, sub_self, norm_zero]; exact norm_nonneg _
      | succ j => rw [tx_succ, tx_succ]; exact norm_le_pi_norm (y - x) j
    exact (congrArg sp (he hy')).trans (sp_tx 0 y)

lemma exists_contDiff_periodic_local_id4 {s : Set (V 4)} {x : V 4} (hs : s ∈ 𝓝 x) :
    ∃ f, PerOn univ f ∧ ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ s) ∧ f =ᶠ[𝓝 x] id := by
  obtain ⟨R, hR, hs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) hR)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr'
  obtain ⟨f, hp, hc, hb, he⟩ := exists_contDiff_periodic_local_id_ball4 x h₁ hR h₂
  exact ⟨f, hp, hc, fun y => hs (hb y), he.eventuallyEq_of_mem (closedBall_mem_nhds x hr)⟩

lemma exists_contDiff_periodic_local_id {s : Set (V 3)} {x : V 3} (hs : s ∈ 𝓝 x) :
    ∃ f, IsPeriodic f ∧ ContDiff ℝ ∞ f ∧ (∀ y, f y ∈ s) ∧ f =ᶠ[𝓝 x] id := by
  obtain ⟨R, hR, hs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) hR)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hr'
  obtain ⟨f, hp, hc, hb, he⟩ := exists_contDiff_periodic_local_id_ball x h₁ hR h₂
  exact ⟨f, hp, hc, fun y => hs (hb y), he.eventuallyEq_of_mem (closedBall_mem_nhds x hr)⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
