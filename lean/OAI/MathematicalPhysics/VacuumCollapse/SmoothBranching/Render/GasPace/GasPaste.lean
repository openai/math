module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPaceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Paste

/-!
# Preparing an approximate solution by pasting

We stitch the metrics directly, but stitch packed launch data to stay on
profile. This gives a slowly growing bound for the difference between
the approximate field and any station (slow growth in log radius relative
to the scale of that station).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set Filter Ultra
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

variable {α δ : ℝ} {m n : ℕ} {K : Set Seed} {f : ℤ → Seed}

open Gas Paste

public theorem Slow.nonneg (h : Slow α m K δ f) : 0 ≤ δ :=
  seedC_solid.valid.nonneg (h.step 0)

public theorem Slow.slide (h : Slow α m K δ f) (i : ℤ) :
    Slow α m K δ (fun j => f (j + i)) where
  mem j := h.mem _
  step j := by rw [add_right_comm j 1]; exact h.step _

public def raw (f : ℤ → Seed) : Seed :=
  (paste 1 (fun i => (f i).1),
   unpack 1 (paste 1 (fun i => pack (f i).2)))

lemma raw_sub (f g : ℤ → Seed) : raw (f - g) = raw f - raw g := by
  apply Prod.ext
  · exact paste_sub 1 (fun i => (f i).1) (fun i => (g i).1)
  · simp only [raw, Pi.sub_apply, Prod.snd_sub, map_sub]
    rw [← map_sub, ← paste_sub]; rfl

lemma raw_ball (α : ℝ) (m : ℕ) :
    ∃ B > 0, ∀ ⦃f r⦄, (∀ i, scale α m (f i) r) → scale α m (raw f) (B * r) := by
  obtain ⟨A, ha⟩ := paste_bound 4 (show 0 < 1 from one_pos) m
  obtain ⟨C, hc, hc'⟩ := pack_bound 3 m 1 one_ne_zero
  obtain ⟨D, hd⟩ := paste_bound (3+3) (show 0 < 1 from one_pos) m
  obtain ⟨E, he, he'⟩ := unpack_bound 3 m 1 one_ne_zero
  refine ⟨max A (E * D * C), ha.pos.trans_le (le_max_left ..), ?_⟩
  intro f r hr
  have hr0 := seedC_solid.valid.nonneg (hr 0)
  refine ⟨(cdGauge_valid _).mono (ha.bound (fun i => (hr i).1))
    (mul_le_mul_of_nonneg_right (le_max_left ..) hr0),
    fun h => Bool.noConfusion h, phaseGauge_valid.mono ?_
      (mul_le_mul_of_nonneg_right (le_max_right ..) hr0)⟩
  rw [mul_assoc, mul_assoc]
  exact he' (hd.bound (fun i => hc' (hr i).2.2))

public lemma raw_delta (α : ℝ) (m : ℕ) :
    ∃ B > 0, ∀ ⦃f g d⦄, (∀ i, scale α m (f i - g i) d) →
      scale α m (raw f - raw g) (B * d) := by
  obtain ⟨B, hB, hb⟩ := raw_ball α m
  exact ⟨B, hB, fun _ _ _ h => raw_sub .. ▸ hb h⟩

lemma pack_loops {y : Launch} (h : Loops 1 y) : Loops 1 (pack y) := by
  rw [Loops, ← pack_scroll, h]

/-- Simplify the log weights for pasting. -/
lemma paste_log {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    ∃ B > 0, ∀ ⦃f : ℤ → V d → E⦄ ⦃δ⦄,
      (∀ i, Loops 1 (f i)) → (∀ i, f i 0 = 0) → (∀ i, cdGauge m (f (i+1) - f i) δ) →
      ∀ i : ℤ, ∀ x, cnorm m (scroll i (paste 1 f) - f i) x ≤ B * (1 + |ell x|) * δ := by
  obtain ⟨C, hc⟩ := paste_bound d (show 0 < 1 from one_pos) m
  let D := max 1 (Cyl.shift (1 : ℕ))⁻¹
  have hD : 0 < D := one_pos.trans_le (le_max_left ..)
  have hpos := mul_pos hc.pos hD
  refine ⟨_, hpos, ?_⟩
  intro f δ hl hz hf i x
  have hd := (hf 0).2
  by_cases hx : x = 0
  · subst x
    simp only [cnorm, rad_zero, zero_smul, Pi.sub_apply, scroll_apply,
      (dy_eq_zero _).mpr rfl, paste_zero hz, hz, sub_self]
    exact (cnorm_zero_fun (x := (0 : V d))).le.trans
      (mul_nonneg (mul_nonneg hpos.le (by positivity)) hd)
  have hh := hc.shadow one_pos hl hz hf i
    (show x ∈ band (-|ell x|) |ell x| from ⟨hx, neg_abs_le _, le_abs_self _⟩)
  rw [Nat.cast_one, mul_one, abs_abs] at hh
  rw [mul_assoc C]
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.pos.le) hd)
  rw [add_comm _ (1:ℝ), mul_add, mul_one, div_eq_inv_mul]
  exact add_le_add (le_max_left ..)
    (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

lemma joined_log :
    ∃ B > (0 : ℝ), ∀ x p : V 3, x ≠ 0 →
      1 + |ell (joined (x,p))| ≤ B * (1 + |ell x|) := by
  let S := vprod 3 3 '' ({x | rad x = 1} ×ˢ {y | rad y ≤ 1})
  have hs : IsCompact S :=
    ((isCompact_rad_eq 1).prod (isCompact_rad_le 1)).image (vprod 3 3).continuous
  have hn {z} (hz : z ∈ S) : z ≠ 0 := by
    obtain ⟨xy, ⟨hx, -⟩, rfl⟩ := hz
    rw [Ne, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hx
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn
    (fun _ hz => ((contDiffAt_ell (m := 0) (hn hz)).continuousAt.continuousWithinAt))
  refine ⟨1 + |B|, by positivity, fun x p hx => ?_⟩
  let z := joined (dir x,p)
  have hz : z ∈ S := by
    unfold z joined
    simpa only [rad_dir hx, one_smul] using
      show vprod 3 3 (dir x, dir p) ∈ S from
      mem_image_of_mem _ ⟨rad_dir hx, show rad (dir p) ≤ 1 by
        by_cases hp : p = 0
        · simp [hp]
        · exact (rad_dir hp).le⟩
  have hr := rad_pos_iff.mpr hx
  have he : joined (x,p) = rad x • z := by
    unfold z; rw [← joined_smul hr, rad_smul_dir]
  rw [he, ell, rad_smul, abs_of_pos hr, Real.log_mul hr.ne'
    (rad_pos_iff.mpr (hn hz)).ne']
  change 1 + |ell x + ell z| ≤ _
  rw [add_mul, one_mul, add_assoc]
  exact add_le_add le_rfl <| (abs_add_le ..).trans <| add_le_add le_rfl <|
    ((hB z hz).trans (le_abs_self B)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

namespace Kit
variable (h : Kit α m n K) {y : Seed}
include h

public lemma metric_cd (hy : y ∈ K) : IsCd m y.1 :=
  (h.compact.mem hy).choose_spec.1.1

lemma launch_cd (hy : y ∈ K) : IsPhase 1 m y.2 :=
  (h.compact.mem hy).choose_spec.2.2.1

lemma launch_eq (hy : y ∈ K) : unpack 1 (pack y.2) = y.2 :=
  unpack_pack (h.launch_cd hy).at_zero (h.launch_cd hy).profile

public lemma raw_const (hy : y ∈ K) : raw (fun _ => y) = y := by
  rw [raw, paste_const, paste_const, h.launch_eq hy]

public lemma raw_shift (hf : Slow α m K δ f) (i : ℤ) :
    raw (fun j => f (j + i)) = scroll i (raw f) := by
  have hl j := (h.plot (hf.mem j)).loops
  have hm := paste_shift one_pos (fun j => (hl j).fst)
    (fun j => (h.metric_cd (hf.mem j)).at_zero) i
  have hu := paste_shift one_pos (fun j => pack_loops (hl j).snd)
    (fun j => pack_at_zero (h.launch_cd (hf.mem j)).at_zero) i
  rw [raw, hm, hu, unpack_scroll, Nat.cast_one, mul_one]; rfl

public lemma raw_bound :
    ∃ B, ∀ ⦃f δ⦄, Slow α m K δ f → scale α m (raw f) B := by
  obtain ⟨_, _, hb⟩ := raw_ball α m
  obtain ⟨_, hu⟩ := h.compact.bound seedC_solid.valid
  exact ⟨_, fun _ _ hf => hb (fun i => hu _ (hf.mem i))⟩

public lemma raw_metric :
    ∃ B > 0, ∀ ⦃f δ⦄, Slow α m K δ f → ∀ i x,
      cnorm m (recenter i (raw f).1 - (f i).1) x ≤ B * (1 + |ell x|) * δ := by
  obtain ⟨B, hB, hb⟩ := paste_log (d := 4) (E := EAlg.Ten ℝ) m
  refine ⟨B, hB, ?_⟩
  intro f δ hf i x
  simp only [raw, ← scroll_field]
  exact hb (fun j => (h.plot (hf.mem j)).loops.fst)
    (fun j => (h.metric_cd (hf.mem j)).at_zero) (fun j => (hf.step j).1) i x

public lemma raw_launch :
    ∃ B > 0, ∀ ⦃f δ⦄, Slow α m K δ f → ∀ i x p,
      pnorm m (scroll i (raw f).2 - (f i).2) x p ≤ B * (1 + |ell x|) * δ := by
  obtain ⟨C, hc, hc'⟩ := pack_bound 3 m 1 one_ne_zero
  obtain ⟨A, hA, ha⟩ := paste_log (d := 3+3) (E := ℝ) m
  obtain ⟨D, hD, hd⟩ := unpack_bound_pointwise 3 m 1 one_ne_zero
  obtain ⟨J, hJ, hj⟩ := joined_log
  have hp := mul_pos (mul_pos (mul_pos hD hA) hJ) hc
  refine ⟨_, hp, ?_⟩
  intro f δ hf i x p
  let u j := pack (f j).2
  have hl j : Loops 1 (u j) := pack_loops (h.plot (hf.mem j)).loops.snd
  obtain ⟨M, hm⟩ := h.compact.bound seedC_solid.valid
  have hu j : cdGauge m (u j) (C * M) := hc' (hm _ (hf.mem j)).2.2
  have hs j : cdGauge m (u (j+1) - u j) (C * δ) := by
    unfold u
    rw [← map_sub]
    exact hc' (hf.step j).2.2
  let W := scroll i (paste 1 u) - u i
  have he : scroll i (raw f).2 - (f i).2 = unpack 1 W := by
    unfold W
    rw [map_sub, unpack_scroll, show unpack 1 (u i) = _ from h.launch_eq (hf.mem i)]
    rfl
  obtain ⟨_, hb⟩ := paste_bound (3+3) (show 0 < 1 from one_pos) m
  have hw : IsCd m W :=
    ((hb.bound hu).1.recenter i).sub (hu i).1
  rw [he]
  by_cases hx : x = 0
  · rw [hx, pnorm_at_zero (unpack_at_zero hw.at_zero)]
    exact mul_nonneg (mul_nonneg hp.le (by positivity)) hf.nonneg
  have hj' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hj x p hx) hA.le) (mul_nonneg hc.le hf.nonneg)
  refine (hd W x p hw hx).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((ha hl (fun j => (hu j).1.at_zero) hs i _).trans hj') hD.le).trans_eq ?_
  ring

public lemma tracks {δ : Hy ℝ} {f : Hy (ℤ → Seed)} (hd : Near (𝓝 0) δ)
    (hf : Ev (Slow α m K δ f)) :
    Tracks 1 (scale α m) K (raw f) := by
  obtain ⟨B, hb⟩ := h.raw_bound
  refine ⟨⟨B, hf.mono (fun h => hb h), Budget.base.of_bound (.const _)⟩, fun i => ?_⟩
  simp only [Nat.cast_one, mul_one]
  have hm : Ev (f i ∈ K) := hf.mono (fun h => h.mem i)
  obtain ⟨a, ha, hh⟩ := compact_shadow h.compact seedC_solid.valid hm
  have hzero (C : ℝ) : Near (𝓝 0) (C * δ) := by
    simpa only [mul_zero, Near] using hd.tendsto.const_mul C
  have ht : Near (𝓝 0) (scroll i (raw f) - f i) := by
    refine (Prod.tendsto_iff ..).mpr ⟨?_, ?_⟩
    · obtain ⟨C, _, hc⟩ := h.raw_metric
      simp only [Prod.fst_sub, scroll_fst, scroll_field, Prod.fst_zero]
      refine tendsto_pi_nhds.mpr fun x => squeeze_zero_norm' ?_
        (hzero (C * (1 + |ell x|))).tendsto
      exact hf.mono fun h => (norm_le_cnorm ..).trans (hc h i x)
    · obtain ⟨C, _, hc⟩ := h.raw_launch
      simp only [Prod.snd_sub, scroll_snd, Prod.snd_zero]
      refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun p =>
        squeeze_zero_norm' ?_ (hzero (C * (1 + |ell x|))).tendsto
      exact hf.mono fun h => abs_le_pnorm.trans (hc h i x p)
  refine ⟨a, ha, ?_⟩
  simpa only [sub_add_cancel, zero_add, Near] using ht.tendsto.add (seedC_solid.near hh).tendsto

end Kit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace
