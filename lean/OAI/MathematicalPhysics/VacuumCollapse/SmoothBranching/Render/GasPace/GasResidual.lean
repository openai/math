module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace.GasPaste
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Construction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Therm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Extension

/-!
# Residual estimate for gas pacing

A slowly paced field follows a stationary field with error bounded by
step size times a log weight, relative to any scale (pasting estimates).
That estimate persists for the operator. For the gas term this requires
a nonlocal estimate for the difference of two actual stresses; just as
for linearized stresses it follows from the weighted SB thermal estimates.
Thus on the open equation region the residual is bounded by step size,
without a weight (choose the appropriate scale at each point), giving
a globally small extension.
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

open Gas Finalize
variable {k : ℕ}

section Stress

variable {d d' : Hy Seed}

lemma modeled_base (h : Gas.Gate 1 k d) : Modeled Base d.1 :=
  h.modeled.mono fun _ h => h.base

lemma metric_bound (h : Gas.Gate 1 k d) : d.1 ≲g[cdGauge (k+2)] 1 :=
  src_fst (lower_src h.src (Nat.add_le_add_left (by decide) _))

lemma gravity_cd [TransferAPI] (h : Gas.Gate 1 k d) :
    Ev (IsCd k (grav d.1)) := by
  filter_upwards [(modeled_base h).ev_base, (metric_bound h).mem] with _ hg hm
  exact grav_isCd hg.1.good (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hm.choose_spec.1)

lemma gas_cd [StabilityAPI] (h : Gas.Gate 1 k d) : Ev (IsCd k (stressSeed d)) :=
  (out_snd h.bound).mem.mono fun h => h.choose_spec.1

lemma stress_cd [TransferAPI] [StabilityAPI] (h : Gas.Gate 1 k d) :
    Ev (IsCd k (stressOp d)) := by
  unfold stressOp
  filter_upwards [gravity_cd h, gas_cd h] with _ h g using h.sub g

variable {r : Hy ℝ} {x : Hy (V 4)}

lemma gravity_diff (h : Gas.Gate 1 k d) (h' : Gas.Gate 1 k d')
    (hg : SrcGrowth (k+8) (d - d') r) (hx : Ev (x ≠ 0)) :
    cnorm k (grav d.1 - grav d'.1) x ≲ r * (1 + |ell x|) := by
  obtain ⟨N, _, hn⟩ := det_bound_modeled (modeled_base h)
  obtain ⟨N', _, hn'⟩ := det_bound_modeled (modeled_base h')
  have v := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) (k+2)
  obtain ⟨M, _, hm⟩ := v.evValid.bound_one.mp (metric_bound h)
  obtain ⟨M', _, hm'⟩ := v.evValid.bound_one.mp (metric_bound h')
  obtain ⟨C, _, hc⟩ := (grav_controls k).lip (max M M') (max N N')
  refine Bound.trans ?_ ((hg.1 x hx).const_mul C)
  refine Bound.of_le (.of_forall (cnorm_nonneg ..)) ?_
  filter_upwards [hx, hn, hn', hm, hm'] with _ hx hn hn' hm hm'
  let s := Gravity.Source.metric (k+2)
  exact (hc hx (s.drop hx (v.mono hm (le_max_left ..)))
    ((hn _ hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)))
    (s.drop hx (v.mono hm' (le_max_right ..)))
    ((hn' _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)))
    ⟨(v.sub hm hm').1.contDiffAt hx, cnorm_mono (by omega)⟩).2

open Gas.Cabin in
lemma gas_diff [GasAPI] (h : Gas.Gate 1 k d) (h' : Gas.Gate 1 k d')
    (hg : SrcGrowth (k+8) (d - d') r) (hx : Ev (x ≠ 0)) :
    cnorm k (stressSeed d - stressSeed d') x ≲ r * (1 + |ell x|) := by
  have hm := (srcG_valid.evValid.sub h.src h'.src).mem
  obtain ⟨_, hp⟩ := prepare_growth hm hg (j := k) (by omega)
  exact (((warm_up h' (by omega)).sub plain_soft (warm_up h (by omega)) hp).growth _ hx).2

lemma cnorm_sub {u v : Tensor} {z : V 4} (hu : IsCd k u) (hv : IsCd k v) (hz : z ≠ 0) :
    cnorm k (u - v) z ≤ cnorm k u z + cnorm k v z := by
  have he := cnorm_add hu (hv.const_smul (-1 : ℝ)) hz
  rwa [cnorm_const_smul _ hv hz, abs_neg, abs_one, one_mul, neg_one_smul,
    ← sub_eq_add_neg] at he

lemma stress_diff [GasAPI] [TransferAPI] [StabilityAPI]
    (h : Gas.Gate 1 k d) (h' : Gas.Gate 1 k d')
    (hg : SrcGrowth (k+8) (d - d') r) (hx : Ev (x ≠ 0)) :
    cnorm k (stressOp d - stressOp d') x ≲ r * (1 + |ell x|) := by
  refine Bound.trans ?_ ((gravity_diff h h' hg hx).add (gas_diff h h' hg hx))
  refine Bound.of_le (.of_forall (cnorm_nonneg ..)) ?_
  filter_upwards [hx, gravity_cd h, gravity_cd h', gas_cd h, gas_cd h']
    with _ hx hm hm' hg hg'
  rw [stressOp, stressOp, sub_sub_sub_comm]
  exact cnorm_sub (hm.sub hm') (hg.sub hg') hx

end Stress

/-- Underspill. -/
public lemma extract_constants (p : ℝ → ℝ → Prop)
    (h : ∀ ε B : Hy ℝ, Near (𝓝 0) ε → (∀ b : ℝ, Ev (b ≤ B)) → Ev (p ε B)) :
    ∃ ε > 0, ∃ B > 0, p ε B := by
  let B : Hy ℝ := (UIdx.index : ℝ) + 1
  have hb (b : ℝ) : Ev (b ≤ B) := by
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact (ev_index n).mono fun hi => hn.trans
      ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
  have ht : Near (𝓝 0) (1 / B) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 ev_index)
  obtain ⟨_, hh⟩ := (h _ _ ht hb).exists
  exact ⟨_, by unfold B; positivity, _, by unfold B; positivity, hh⟩

namespace Kit
variable (h : Kit α m n K)
include h

public lemma garden : Garden (gasMode α) 1 m m K :=
  ⟨h.cut, one_pos, h.high.trans (by have := h.room; omega), le_rfl, h.compact,
    h.plot, fun _ hy => (h.gentle hy).damped.of_le (le_gasBudget _),
    fun _ hy _ => h.gentle hy⟩

lemma raw_growth {δ : Hy ℝ} {f : Hy (ℤ → Seed)}
    (hk : k ≤ m) (hf : Ev (Slow α m K δ f)) :
    SrcGrowth k (raw f - f 0) δ := by
  constructor
  · obtain ⟨C, _, hc⟩ := h.raw_metric
    intro x _
    refine Bound.trans ?_ (Bound.rfl.const_mul C)
    refine Bound.of_le (.of_forall (cnorm_nonneg ..)) ?_
    filter_upwards [hf] with _ hf
    have hh := hc hf 0 x
    rw [recenter_zero, mul_assoc, mul_comm (1 + _)] at hh
    rw [Prod.fst_sub]
    exact (cnorm_mono hk).trans hh
  · obtain ⟨C, _, hc⟩ := h.raw_launch
    intro x p _
    refine Bound.trans ?_ (Bound.rfl.const_mul C)
    refine Bound.of_le (.of_forall pnorm_nonneg) ?_
    filter_upwards [hf] with _ hf
    have hh := hc hf 0 x p
    rw [scroll_zero, mul_assoc, mul_comm (1 + _)] at hh
    rw [Prod.snd_sub]
    exact (pnorm_mono hk).trans hh

variable [TransferAPI]

lemma gate {d : Hy Seed} (hk : k + 8 ≤ m) (hd : Tracks 1 (scale α m) K d) :
    Gas.Gate 1 k d :=
  .of_higher (.inl rfl) ((h.garden.climate hd).gentle rfl)
    (seedC_srcG.gbound hd.bound) hk hk

variable [GasAPI] [StabilityAPI]

/-- Estimate with the log loss, along with regularity and the condition
for stress to respect dilations. -/
lemma stamp (hk : k + 8 ≤ m) :
    ∃ ε > 0, ∃ B > 0, ∀ ⦃δ f⦄, δ ≤ ε → Slow α m K δ f →
      Harmony (gasMode α) (raw f) ∧ IsCd k (stressOp (raw f)) ∧
      ∀ x ∈ region α, cnorm k (stressOp (raw f)) x ≤ B * (δ * (1 + |ell x|)) := by
  refine extract_constants _ ?_
  intro ε B he hb
  refine ev_forall.mpr fun δ => ev_forall.mpr fun f =>
    ev_imp.mpr fun hδ => ev_imp.mpr fun hf => ?_
  have ht := h.tracks he ((hf.and hδ).mono fun ⟨h, hδ⟩ => h.mono hδ)
  have hg := h.gate hk ht
  refine ev_and.mpr ⟨h.garden.harmony ht, ev_and.mpr ⟨stress_cd hg,
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩⟩
  have hm : Ev (f 0 ∈ K) := hf.mono fun h => h.mem 0
  have hg' := h.gate hk (Tracks.of_mem seedC_solid h.compact
    (fun _ hy => (h.plot hy).loops) hm)
  obtain ⟨C, _, hc⟩ := stress_diff hg hg' (h.raw_growth hk hf)
    (hx.mono fun hx => hx.1)
  filter_upwards [hf, hx, hm, hc, hb C] with _ hf hx hm hh hC
  have hz := Cap.eventuallyEq (h.plot hm).exactSeed hx
  have he : stressOp (raw f) - stressOp (f 0) =ᶠ[𝓝 x] stressOp (raw f) :=
    (EventuallyEq.rfl.sub hz).trans (EventuallyEq.of_eq (sub_zero _))
  have hpos := mul_nonneg hf.nonneg (show 0 ≤ 1 + |ell x| by positivity)
  rw [cnorm_congr he, abs_of_nonneg hpos] at hh
  exact ((le_abs_self _).trans hh).trans (mul_le_mul_of_nonneg_right hC hpos)

lemma region_bound (hk : k + 8 ≤ m) :
    ∃ ε > 0, ∃ B > 0, ∀ ⦃δ f⦄, δ ≤ ε → Slow α m K δ f →
      IsCd k (stressOp (raw f)) ∧
      ∀ x ∈ region α, cnorm k (stressOp (raw f)) x ≤ B * δ := by
  obtain ⟨ε, he, B, hB, hb⟩ := h.stamp hk
  refine ⟨ε, he, _, mul_pos hB (add_pos one_pos (shift_pos one_pos)), ?_⟩
  intro δ f hd hf
  obtain ⟨ha, hc, _⟩ := hb hd hf
  refine ⟨hc, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_dy_mem_band hx.1 0 one_pos
  rw [mul_one, zero_add] at hi
  have hh := (hb hd (hf.slide (-i))).2.2 (dy i x) ((dy_mem_region i).mpr hx)
  have eq : stressOp (scroll (-i) (raw f)) =
      scroll (-i) (stressOp (raw f)) :=
    ha.stressOp_dilate (by positivity)
  rw [h.raw_shift hf, eq, scroll_field, cnorm_recenter, dy_neg_dy,
    abs_of_nonneg hi.2.1, mul_comm δ, ← mul_assoc] at hh
  exact hh.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hi.2.2) hB.le) hf.nonneg

/-- An extension of the residual bounded by step size times a uniform constant. -/
public lemma residual (hk : k + 8 ≤ m) :
    ∃ ε > 0, ∃ B > 0, ∀ ⦃δ f⦄, δ ≤ ε → Slow α m K δ f →
      ∃ R, cdGauge k R (B * δ) ∧ Cap α (stressOp (raw f) - R) := by
  obtain ⟨ε, he, B, hB, hb⟩ := h.region_bound hk
  rcases h.cut with ha | ha
  · obtain ⟨C, hC, hc⟩ := extend_bound (E := EAlg.Ten ℝ) ha (le_refl k)
    refine ⟨ε, he, (C+1) * B, by positivity, ?_⟩
    intro δ f hd hf
    have hp := mul_nonneg hB.le hf.nonneg
    obtain ⟨hcd, hr⟩ := hb hd hf
    rw [mul_assoc]
    exact ⟨_, (cdGauge_valid _).mono (hc _ hcd _ hp hr)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp),
      cap_sub_extend _ ha.2⟩
  · refine ⟨ε, he, B, hB, ?_⟩
    intro δ f hd hf
    obtain ⟨hcd, hr⟩ := hb hd hf
    exact ⟨_, ⟨hcd, mul_nonneg hB.le hf.nonneg,
      fun hx => hr _ ((region_full ha).symm ▸ hx)⟩, by rw [sub_self]; exact .zero⟩

end Kit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPace
