module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Compact tapes at the wedge

We require *all* (standard) seminorms. All pages fit in one box, and
clear the lower barrier with a buffer. For the size estimate we can
charge an amplitude and an exponential of elapsed time.

Also introduce some basic time-amplitude and weight conventions for
the wedge-wide estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-- A high weight for the remainder after subtracting the cusp. -/
def Turf.prominence (θ : Turf) : ℕ := θ.S + 10^6 * θ.B

/-- Low weight, allowing also for variation and the elapsed-time charge. -/
def Turf.underfoot (θ : Turf) : ℕ := θ.S - 10 * θ.B

namespace Wedge
open Ultra
open scoped FastInstances FastInstances.Normed Weyl.Fast

/-- Page clears the lower barrier. -/
def Clears (r : Frame.Rates) (lo : ℝ) (p : Page) : Prop :=
  ∀ y ∈ tsupport p, (lo + 5) * r.rho (sp y) ≤ y 0

structure Taped (B : Budget) (r : Hy Frame.Rates) (lo : Hy ℝ)
    (cost : Hy (ℤ → ℝ → ℝ)) (p : Hy (ℤ → Page)) : Prop where
  box : ∃ Q : ℝ, 0 < Q ∧ Ev (∀ j, tsupport (p j) ⊆ Page.box Q)
  clears : Ev (∀ j, Clears r lo (p j))
  size (k : ℕ) (j : Hy ℤ) (t : Hy ℝ) : Weyl.size k (p j) ≲[B] cost j t

/-- Allow charging elapsed time. -/
def tab (θ : Turf) (P : ℝ) (r : Frame.Rates) (A : ℝ → ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  A t * Real.exp (θ.B * r.κ * |t - j * P|)

/-- Positive continuous amplitude, locally comparable. -/
structure Steady (A : Hy (ℝ → ℝ)) : Prop where
  pos : Ev (∀ t, 0 < A t)
  cont : Ev (Continuous A)
  ratio (s t : Hy ℝ) : s - t ≲ 1 → A s ≲ A t

/-- Grows slowly towards the past. -/
structure Breath (κ : Hy ℝ) (A : Hy (ℝ → ℝ)) : Prop extends Steady A where
  past (s t : Hy ℝ) : Ev (s ≤ t) → A s ≲ A t * Real.exp (0.1 * κ * (t - s))

section Clears

variable {r : Frame.Rates} {lo : ℝ} {p q : Page}

lemma Clears.subset (hp : Clears r lo p) (h : tsupport q ⊆ tsupport p) :
    Clears r lo q :=
  fun y hy => hp y (h hy)

lemma clears_zero (r : Frame.Rates) (lo : ℝ) : Clears r lo 0 := by
  intro y hy
  change y ∈ tsupport (0 : V 3 → V 2) at hy
  simp at hy

lemma Clears.add (hp : Clears r lo p) (hq : Clears r lo q) :
    Clears r lo (p + q) := by
  intro y hy
  exact (tsupport_add p q hy).elim (hp y) (hq y)

lemma Clears.smul (hp : Clears r lo p) (c : ℝ) : Clears r lo (c • p) :=
  hp.subset (tsupport_smul_subset_right (fun _ => c) p)

open Filter Set
open scoped Topology

lemma rho_pos_box {Q : ℝ} (hQ : 0 < Q) (hr : r.Weights)
    {y : V 3} (hy : y ∈ Page.box Q) : 0 < r.rho (sp y) :=
  hr.rho_pos (norm_pos_iff.mp ((inv_pos.mpr hQ).trans_le hy.1.1))

/-- Comoving pages in a fixed box see angular radius comparable to one. -/
lemma box_rho_bounds {Q : ℝ} (hQ : 0 < Q) (hr : r.Weights) :
    ∃ l u : ℝ, 0 < l ∧ ∀ᶠ r' in 𝓝 r, ∀ y ∈ Page.box Q, r'.rho (sp y) ∈ Icc l u := by
  obtain ⟨K, nhds, cpt, hw⟩ := exists_mem_nhds_isCompact_mapsTo continuous_id hr.eventually
  let f (p : Frame.Rates × V 3) := p.1.rho (sp p.2)
  have hc : ContinuousOn f (K ×ˢ Page.box Q) := by
    intro p hp
    have hsp : ContinuousAt (fun p => (p.1, sp p.2)) p :=
      (continuous_fst.prodMk (continuous_sp.comp continuous_snd)).continuousAt
    exact (ContinuousAt.comp (f := fun p => (p.1, sp p.2)) (x := p)
      ((hw hp.1).continuousAt_rho (sp p.2)) hsp).continuousWithinAt
  have hcpt := cpt.prod (Page.isCompact_box Q)
  obtain ⟨u, hu⟩ := hcpt.bddAbove_image hc
  obtain ⟨l, hl, hl'⟩ := hcpt.exists_forall_le' hc
    (show ∀ p ∈ K ×ˢ Page.box Q, 0 < f p from fun p hp => rho_pos_box hQ (hw hp.1) hp.2)
  exact ⟨l, u, hl, mem_of_superset nhds fun r' hr' y hy =>
    ⟨hl' (r', y) ⟨hr', hy⟩, hu ⟨(r', y), ⟨hr', hy⟩, rfl⟩⟩⟩

lemma box_longitude {Q : ℝ} (hQ : 0 < Q) (hr : r.Weights) :
    ∃ C : ℝ, ∀ᶠ r' in 𝓝 r, ∀ y ∈ Page.box Q, |y 0| ≤ C * r'.rho (sp y) := by
  obtain ⟨l, _, hl, hl'⟩ := box_rho_bounds hQ hr
  refine ⟨Q / l, ?_⟩
  filter_upwards [hl'] with _ h y hy
  exact hy.2.trans ((div_mul_cancel₀ Q hl.ne').ge.trans
    (mul_le_mul_of_nonneg_left (h y hy).1 (div_nonneg hQ.le hl.le)))

lemma clears_eventually {Q : ℝ} (hQ : 0 < Q) (hr : r.Weights) :
    ∀ᶠ lo in atBot, ∀ᶠ r' in 𝓝 r, ∀ p : Page, tsupport p ⊆ Page.box Q → Clears r' lo p := by
  obtain ⟨C, hc⟩ := box_longitude hQ hr
  filter_upwards [eventually_le_atBot (-C - 5)] with lo hlo
  filter_upwards [hc, hr.eventually] with r' hc hr' p hp y hy
  refine (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp hlo)
    (rho_pos_box hQ hr' (hp hy)).le).trans ?_
  rw [neg_mul]
  exact (abs_le.mp (hc y (hp hy))).1

end Clears

variable {r : Hy Frame.Rates} {lo P κ : Hy ℝ} {A : Hy (ℝ → ℝ)}

namespace Taped

variable {B B' : Budget} {M M' : Hy (ℤ → ℝ → ℝ)} {p q : Hy (ℤ → Page)}

lemma mono (h : Taped B r lo M p)
    (hle : ∀ j : Hy ℤ, ∀ t : Hy ℝ, M j t ≲[B] M' j t) :
    Taped B r lo M' p :=
  ⟨h.box, h.clears, fun k j t => (h.size k j t).trans (hle j t)⟩

lemma weaken (h : Taped B r lo M p) (hle : B ≤ B') :
    Taped B' r lo M p :=
  ⟨h.box, h.clears, fun k j t => (h.size k j t).mono hle⟩

lemma zero : Taped B r lo M 0 where
  box := ⟨1, one_pos, .of_forall fun _ => by
    change tsupport (0 : V 3 → V 2) ⊆ Page.box 1
    simp⟩
  clears := .of_forall fun _ => clears_zero _ _
  size k j t := by simp only [Pi.zero_apply, map_zero]; exact .zero

lemma add (hp : Taped B r lo M p) (hq : Taped B r lo M q) :
    Taped B r lo M (p + q) where
  box := by
    obtain ⟨Q, hQ, hp⟩ := hp.box
    obtain ⟨R, hR, hq⟩ := hq.box
    refine ⟨max Q R, hQ.trans_le (le_max_left ..), ?_⟩
    filter_upwards [hp, hq] with _ hp hq j
    exact (tsupport_add _ _).trans (Set.union_subset
      ((hp j).trans (Page.box_mono hQ (le_max_left ..)))
      ((hq j).trans (Page.box_mono hR (le_max_right ..))))
  clears := by
    filter_upwards [hp.clears, hq.clears] with _ hp hq j using (hp j).add (hq j)
  size k j t := .trans
    (.of_le (.of_forall (apply_nonneg _ _)) (.of_forall (map_add_le_add _ _ _)))
    ((hp.size k j t).add (hq.size k j t))

lemma smul (h : Taped B r lo M p) (c : Hy ℝ) :
    Taped B r lo (fun j t => c * M j t) (c • p) where
  box := by
    obtain ⟨Q, hQ, hp⟩ := h.box
    exact ⟨Q, hQ, hp.mono fun hp j => (tsupport_smul_subset_right (fun _ => c) (p j)).trans (hp j)⟩
  clears := h.clears.mono fun hp j => (hp j).smul _
  size k j t := by
    simp only [Pi.smul_apply, map_smul_eq_mul, Real.norm_eq_abs]
    exact .mul (.abs .rfl) (h.size k j t)

lemma to_tab {θ : Turf} (h : Taped B r lo (fun _ => A) p)
    (hκ : Ev (0 ≤ r.κ)) :
    Taped B r lo (tab θ P r A) p := by
  apply h.mono
  intro j t
  refine .of_abs_le (hκ.mono ?_)
  intro _ hκ
  rw [tab, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hκ) (abs_nonneg _)))

/-- For a fixed page repeated. -/
lemma const (r₀ : Frame.Rates) (lo₀ : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (p₀ : Page) (hp : tsupport p₀ ⊆ Page.box Q) (hc : Clears r₀ lo₀ p₀) :
    Taped B r₀ lo₀ 1 (fun _ => p₀) where
  box := ⟨Q, hQ, .of_forall fun _ => hp⟩
  clears := .of_forall fun _ => hc
  size k _ _ := .const (Weyl.size k p₀)

end Taped

lemma Steady.one : Steady 1 where
  pos := .of_forall fun _ => one_pos
  cont := .of_forall continuous_const
  ratio _ _ _ := .rfl

lemma Steady.mul (h : Steady A) {C : Hy ℝ} (hc : Ev (0 < C)) :
    Steady (fun t => C * A t) where
  pos := by
    filter_upwards [h.pos, hc] with _ hp hc t using mul_pos hc (hp t)
  cont := h.cont.mono fun h => continuous_const.mul h
  ratio s t hst := .mul .rfl (h.ratio s t hst)

lemma Breath.mul (h : Breath κ A) {C : Hy ℝ} (hc : Ev (0 < C)) :
    Breath κ (fun t => C * A t) where
  toSteady := h.toSteady.mul hc
  past s t hst := by
    simpa only [mul_assoc] using (Bound.mul (Bound.refl C) (h.past s t hst))

lemma Steady.exp {ν : Hy ℝ} (hν : ν ≲ 1) :
    Steady (fun t => Real.exp (ν * t)) where
  pos := .of_forall fun _ => Real.exp_pos _
  cont := .of_forall ((continuous_const.mul continuous_id').rexp)
  ratio s t hst := by
    have h : ν * (s - t) ≲ 1 := by simpa only [mul_one] using hν.mul hst
    obtain ⟨C, _, hm⟩ := h
    refine .of_at (Real.exp C) ?_
    filter_upwards [hm] with _ hm
    rw [abs_one, mul_one, mul_sub] at hm
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hm))

lemma Breath.exp {ν : Hy ℝ} (hν : ν ≲ 1) (hle : Ev (-(0.1 * κ) ≤ ν)) :
    Breath κ (fun t => Real.exp (ν * t)) where
  toSteady := .exp hν
  past s t hst := by
    refine .of_le (.of_forall (Real.exp_pos _).le) ?_
    filter_upwards [hle, hst] with _ hle hst
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add', ← mul_sub, ← neg_sub t,
      mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_neg hle).trans_eq (neg_neg _)) (sub_nonneg.mpr hst)

lemma Breath.one (hκ : Ev (0 ≤ κ)) : Breath κ 1 := by
  have h : Ev (-(0.1 * κ) ≤ 0) := hκ.mono fun h =>
    neg_nonpos.mpr (mul_nonneg (by norm_num) h)
  change Breath κ (fun _ => 1)
  simpa only [zero_mul, Real.exp_zero] using (Breath.exp .zero h)

end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
