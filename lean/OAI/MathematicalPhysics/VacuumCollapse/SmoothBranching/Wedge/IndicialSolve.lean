module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Indicial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of indicial inversion

For the primitive, we localize the integration interval to width comparable
to the local scale by moving the anchor nearly up to the lower barrier. For
the transport solve, a small zoom box around a base point serves as parameter
space; following backward dilation orbits shrinks it at the appropriate rate
to apply the pure estimates. The indicial gap lets us estimate this
parameter-dependent solve by the abstract retarded transport lemma.

Finally we verify that this inverts on both sides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false

noncomputable section
section
open scoped Extensions.Matrix RealArith
open Ultra Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Longitudinal lines -/

def put (x : V 4) (v : ℝ) := tx (x 0) (tx v (sp (sp x)))

section
variable (x : V 4) (v : ℝ)

@[simp] lemma put_zero : put x v 0 = x 0 := rfl
@[simp] lemma put_one : put x v 1 = v := rfl
@[simp] lemma put_tail : sp (sp (put x v)) = sp (sp x) := rfl

@[simp] lemma put_self : put x (x 1) = x := by
  simp only [put, ← show sp x 0 = x 1 from rfl, tx_sp]

lemma put_eq (s : ℝ) : put x (x 1 + s) = x + s • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [put, tx] <;> rfl

lemma deriv_put : HasDerivAt (put x) (Pi.single 1 1) v := by
  have h := (((hasDerivAt_id' v).sub_const (x 1)).smul_const (Pi.single 1 1 : V 4)).const_add x
  simpa only [← put_eq, add_sub_cancel, one_smul] using h

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Sector
variable {S : Sector} {x : V 4} {v : ℝ} {f : V 4 → E}

@[simp] lemma ρ_put (S : Sector) (x) (v) : S.ρ (sp (put x v)) = S.ρ (sp x) := rfl

lemma ord_domain : (put x ⁻¹' S.domain).OrdConnected :=
  ⟨fun _ ha _ hb _ hy => ⟨ha.1, ha.2.1, ha.2.2.1.trans_le hy.1, hy.2.trans_lt hb.2.2.2⟩⟩

lemma ord_lower : (put x ⁻¹' S.lower).OrdConnected :=
  ⟨fun _ ha _ hb _ hy => ⟨ha.1, ha.2.1, ha.2.2.1.trans_le hy.1, hy.2.trans_lt hb.2.2.2⟩⟩

section
omit [NormedSpace ℝ E]
lemma cont_put (hc : ContinuousOn f S.domain) :
    ContinuousOn (fun v => f (put x v)) (put x ⁻¹' S.domain) :=
  hc.comp (fun _ _ => (deriv_put _ _).continuousAt.continuousWithinAt) (fun _ => id)

lemma ii_put {a b : ℝ} (hc : ContinuousOn f S.domain)
    (ha : put x a ∈ S.domain) (hb : put x b ∈ S.domain) :
    IntervalIntegrable (fun v => f (put x v)) volume a b :=
  ((cont_put hc).mono (ord_domain.uIcc_subset ha hb)).intervalIntegrable

end

def base (S : Sector) := (S.bot + S.R * S.lo) / 2

lemma vprim_def : S.vprim f x = ∫ v in S.base..x 1, f (put x v) := rfl

namespace Valid
variable (hs : Valid S)
include hs

lemma base_lower (hx : x ∈ S.domain) : put x S.base ∈ S.lower :=
  ⟨hx.1, hx.2.1, left_lt_add_div_two.mpr hs.bot, (add_div_two_lt_right.mpr hs.bot).trans_le
    (mul_le_mul_of_nonpos_right hx.2.1.le hs.lo_neg.le)⟩

lemma to_lower (hx : x ∈ S.domain) (h0 : EqOn f 0 S.lower) (hv : put x v ∈ S.lower) :
    (∫ w in S.base..v, f (put x w)) = 0 :=
  (intervalIntegral.integral_congr (g := fun _ => (0 : E)) fun _ hw =>
    h0 (ord_lower.uIcc_subset (hs.base_lower hx) hv hw)).trans (by simp)

lemma vprim_lower (h0 : EqOn f 0 S.lower) : EqOn (S.vprim f) 0 S.lower :=
  fun x hx => hs.to_lower (hs.lower_subset hx) h0 (by simpa only [put_self])

lemma vprim_deriv [CompleteSpace E] (hc : ContinuousOn f S.domain) (hx : x ∈ S.domain) :
    HasDerivAt (fun v => S.vprim f (put x v)) (f x) (x 1) := by
  have hv : x 1 ∈ put x ⁻¹' S.domain := by simpa
  have ho := hs.isOpen_domain.preimage (continuous_iff_continuousAt.mpr
    (fun v => (deriv_put x v).continuousAt))
  simpa only [put_self] using! intervalIntegral.integral_hasDerivAt_right
    (ii_put hc (hs.lower_subset (hs.base_lower hx)) hv)
    ((cont_put hc).stronglyMeasurableAtFilter ho _ hv)
    ((cont_put hc).continuousAt (ho.mem_nhds hv))

lemma vprim_short (hc : ContinuousOn f S.domain) (h0 : EqOn f 0 S.lower)
    (hx : x ∈ S.domain) {d : ℝ} (hd : d ≤ 0) (ha : put x (x 1 + d) ∈ S.lower) :
    S.vprim f x = ∫ t in Icc d 0, f (x + t • Pi.single 1 1) := by
  have ha' := hs.lower_subset ha
  rw [vprim_def, ← intervalIntegral.integral_add_adjacent_intervals
    (ii_put hc (hs.lower_subset (hs.base_lower hx)) ha')
    (ii_put hc ha' (by simpa only [put_self])), hs.to_lower hx h0 ha, zero_add,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd]
  simpa only [put_eq, add_zero] using (intervalIntegral.integral_comp_add_left
    (a := d) (b := 0) (fun s => f (put x s)) (x 1)).symm

lemma short_start (hx : x ∈ S.band) : ∃ d ≤ 0, put x (x 1 + d) ∈ S.lower ∧
    -d ≤ (1 + S.hi - S.lo) * S.ρ (sp x) := by
  obtain ⟨a, ha, hb⟩ := exists_between (max_lt (hs.bot_lt hx.1.2.1.le)
    (sub_lt_self _ (hs.ρ_pos hx)))
  rw [max_lt_iff] at ha
  refine ⟨a - x 1, sub_nonpos.mpr (hb.le.trans (lo_le hx)), ?_, ?_⟩
  · rw [add_sub_cancel]
    exact ⟨hx.1.1, hx.1.2.1, ha.1, hb⟩
  · change -(a - sp x 0) ≤ _
    rarith [ha.2, hs.v_lt hx.1.2]

lemma short_seg (hx : x ∈ S.domain) {d t : ℝ} (ha : put x (x 1 + d) ∈ S.lower)
    (ht : t ∈ Icc d 0) : put x (x 1 + t) ∈ S.domain :=
  ord_domain.out (hs.lower_subset ha)
    (show put x (x 1) ∈ S.domain by simpa)
    ⟨add_le_add_right ht.1 _, add_le_of_nonpos_right ht.2⟩

lemma zoom_short (hc : ContinuousOn f S.domain) (h0 : EqOn f 0 S.lower)
    (hx : x ∈ S.domain) {d : ℝ} (hd : d ≤ 0) (ha : put x (x 1 + d) ∈ S.lower) :
    S.vprim f ∘ S.zoom x =ᶠ[𝓝 0] fun y => ∫ t in Icc d 0, f (S.zoom x y + t • Pi.single 1 1) := by
  rw [put_eq] at ha
  filter_upwards [(S.tendsto_zoom x).eventually (hs.isOpen_domain.eventually_mem hx),
    ((S.tendsto_zoom x).add_const _).eventually (hs.isOpen_lower.eventually_mem ha)] with y hy hb
  exact hs.vprim_short hc h0 hy hd (by simpa only [put_eq])

end Valid

lemma zoom_plus (S : Sector) (x y : V 4) (t : ℝ) :
    S.zoom x y + t • Pi.single 1 1 = S.zoom (put x (x 1 + t)) y := by
  rw [zoom, zoom, ρ_put, put_eq, add_right_comm]

end Sector

section
variable {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {f : Hy (V 4 → E)}

lemma WPure.cont (hf : WPure B S A b f) (hs : WValid S) :
    Ev (ContinuousOn f S.domain) :=
  (hf.cd_on hs 0).mono fun hc _ hx => (hc _ hx).continuousAt.continuousWithinAt

/-- Pure estimate for the primitive: shorten the integration path by
translating along it an amount frozen at the base point. -/
lemma WPure.vprim (hf : WPure B S A (b - 1) f) (hs : WValid S) :
    WPure B S A b (S.vprim f) := by
  refine ⟨fun x hx k => ?_, ?_⟩
  case refine_2 =>
    filter_upwards [hf.lower, hs.valid] with _ h0 hs using hs.vprim_lower h0
  obtain ⟨d, hd⟩ := ev_exists.mp ((hs.valid.and hx).mono fun h => h.1.short_start h.2)
  let a : Hy ℝ := A (x 0) * S.ρ (sp x) ^ (b - 1)
  have H : JetAt B k (a * volume.real (Icc d 0))
      (fun y => ∫ t in Icc d 0, f (S.zoom x y + t • Pi.single 1 1)) 0 := by
    refine .setIntegral_compact' (.of_forall fun [_] => isCompact_Icc) ?_ ?_
    · intro t ht
      filter_upwards [hf.cd_on hs k, hs.valid, hx, hd, ht] with _ hc hs hx hd ht
      refine ContDiffAt.comp (f := fun p : V 4 × ℝ => S.zoom x p.1 + p.2 • Pi.single 1 1)
        _ (hc _ ?_) (((S.contDiff_zoom x).contDiffAt.comp _ contDiffAt_fst).add
          (contDiffAt_snd.smul contDiffAt_const))
      simpa only [Sector.zoom_zero, put_eq] using hs.short_seg hx.1 hd.2.1 ht
    · intro t ht
      simp only [Sector.zoom_plus]
      apply hf.scaled hs (put x (x 1 + t)) _ k
      filter_upwards [hs.valid, hx, hd, ht] with _ hs hx hd ht
      exact hs.short_seg hx.1 hd.2.1 ht
  have hm : volume.real (Icc d 0) ≲ S.ρ (sp x) := by
    refine Bound.trans (y := (1 + S.hi - S.lo) * S.ρ (sp x)) ?_ ?_
    · refine .of_le (.of_forall measureReal_nonneg) ?_
      filter_upwards [hd] with _ hd
      rw [Real.volume_real_Icc, zero_sub, max_eq_left (neg_nonneg.mpr hd.1)]
      exact hd.2.2
    · simpa only [one_mul] using (((Bound.refl 1).add hs.hi.1).sub hs.lo.1).mul
        (Bound.refl (S.ρ (sp x)))
  refine (H.congr ?_).mono (B.of_bound (((Bound.refl a).mul hm).trans (.of_abs_le ?_)))
  · filter_upwards [hs.valid, hf.cont hs, hf.lower, hx, hd] with _ hs hc h0 hx hd
    exact hs.zoom_short hc h0 hx.1 hd.1 hd.2.1
  · filter_upwards [hs.valid, hx] with _ hs hx
    simp only [a, mul_assoc, Real.rpow_sub_one (hs.ρ_pos hx).ne',
      div_mul_cancel₀ _ (hs.ρ_pos hx).ne', le_refl]

end

/-! ## Backward orbits -/

namespace Sector

def path (S : Sector) (x : V 4) (s : ℝ) :=
  tx s (S.r.dil (s - x 0) * sp x)

def vector (S : Sector) (x : V 4) :=
  tx 1 (S.r.speed * sp x)

section
variable (S : Sector) (x y : V 4) (s t : ℝ)

@[simp] lemma time_path : S.path x s 0 = s := rfl

@[simp] lemma time_zoom : S.zoom x y 0 = x 0 + y 0 := by simp [zoom]

lemma sp_path : sp (S.path x s) = S.r.dil (s - x 0) * sp x := rfl

lemma sp_zoom :
    sp (S.zoom x y) = sp x + S.r.scale (S.ρ (sp x)) * sp y := rfl

@[simp] lemma path_self : S.path x (x 0) = x := by simp [path, S.r.dil_zero]

@[simp] lemma path_path : S.path (S.path x t) s = S.path x s := by
  simp [path, ← mul_assoc, ← S.r.dil_add]

lemma deriv_path : HasDerivAt (S.path x) (S.vector (S.path x s)) s := by
  apply hasDerivAt_pi.mpr
  refine Fin.cases (hasDerivAt_id _) (fun i => ?_)
  simp only [vector, tx_succ, Pi.mul_apply, sp_tx, path, Frame.Rates.dil]
  simpa only [one_mul, ← mul_assoc, mul_comm (S.r.speed i) (Real.exp _)] using
    ((((hasDerivAt_id' s).sub_const (x 0)).mul_const (S.r.speed i)).exp.mul_const (sp x i))

lemma cont_path : Continuous (S.path x) :=
  continuous_iff_continuousAt.mpr fun s => (S.deriv_path x s).continuousAt

end

structure Good (S : Sector) (x : V 4) (b : ℝ) (y : V 4) : Prop where
  mem : S.zoom x y ∈ S.domain
  small : |y 0| ≤ 1
  cmp : S.ρ (sp x) ≤ 2 * S.ρ (sp (S.zoom x y))
  power : S.ρ (sp (S.zoom x y)) ^ b ≤ 2 * S.ρ (sp x) ^ b

lemma Good.time {S : Sector} {x y : V 4} {b : ℝ} (h : Good S x b y) :
    x 0 + y 0 ∈ S.time := by rw [← time_zoom S]; exact h.mem.1

namespace Valid
variable {S : Sector} (h : Valid S) {x : V 4} {s t : ℝ}
include h

lemma ρ_path (x s) :
    S.ρ (sp (S.path x s)) = Real.exp ((s - x 0) * S.r.κ) * S.ρ (sp x) := by
  rw [sp_path, ← h.weights.scale_exp, h.ρ_scale (Real.exp_pos _)]

lemma zoom_path (x y s) :
    S.zoom (S.path x s) y = S.path (S.zoom x y) (s + y 0) := by
  rw [← tx_sp (S.zoom (S.path x s) y), time_zoom, time_path, sp_zoom, h.ρ_path, sp_path,
    path, time_zoom, add_sub_add_right_eq_sub, sp_zoom, S.r.scale_mul (Real.exp_pos _).le
      (h.ρ_nonneg _), h.weights.scale_exp, mul_assoc, mul_add]

lemma factor (hs : s ≤ t) :
    Real.exp ((s - t) * S.r.κ) ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h.κ.le)⟩

lemma path_mem (hp : IsLowerSet S.time) (hx : x ∈ S.domain) (hs : s ≤ x 0) :
    S.path x s ∈ S.domain := by
  refine ⟨hp hs hx.1, ?_⟩
  rw [sp_path, ← h.weights.scale_exp]
  exact h.scale_space (h.factor hs) hx.2

lemma path_lower (hp : IsLowerSet S.time) (hx : x ∈ S.lower) (hs : s ≤ x 0) :
    S.path x s ∈ S.lower := by
  refine ⟨hp hs hx.1, ?_⟩
  rw [sp_path, ← h.weights.scale_exp]
  exact h.scale_lowerSpace (h.factor hs) hx.2

lemma path_band (hp : IsLowerSet S.time) (hx : x ∈ S.band) (hs : s ≤ x 0) :
    S.path x s ∈ S.band := by
  rw [path, ← h.weights.scale_exp]
  exact h.scale_band (h.factor hs) (hp hs hx.1.1) hx

lemma good_path {y : V 4} {b : ℝ} (hp : IsLowerSet S.time)
    (hy : Good S x b y) (hs : s ≤ x 0) : Good S (S.path x s) b y := by
  refine ⟨?_, hy.small, ?_, ?_⟩
  · rw [h.zoom_path]
    exact h.path_mem hp hy.mem (by simpa)
  · rw [h.zoom_path, h.ρ_path, h.ρ_path, time_zoom, add_sub_add_right_eq_sub,
      mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hy.cmp (Real.exp_pos _).le
  · rw [h.zoom_path, h.ρ_path, h.ρ_path, time_zoom, add_sub_add_right_eq_sub]
    simp only [Real.mul_rpow (Real.exp_pos _).le (h.ρ_nonneg _)]
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hy.power (by positivity)

lemma eventually_good (hx : x ∈ S.band) (b : ℝ) : ∀ᶠ y in 𝓝 0, Good S x b y := by
  have hz := S.tendsto_zoom x
  have hc : Continuous (sp : V 4 → V 3) := continuous_pi fun i => continuous_apply _
  have hr := (h.continuous_ρ.tendsto _).comp ((hc.tendsto x).comp hz)
  simp only [Function.comp_def] at hr
  have hp := h.ρ_pos hx
  have hb := (hr.rpow_const (p := b) (Or.inl hp.ne'))
  have sm : ∀ᶠ y : V 4 in 𝓝 0, |y 0| < 1 :=
    ((continuous_apply _).abs.tendsto _).eventually (gt_mem_nhds (by simp))
  have twice {a : ℝ} (ha : 0 < a) : a < 2 * a := by rarith [ha]
  filter_upwards [hz.eventually (h.isOpen_domain.eventually_mem hx.1), sm,
      (hr.const_mul 2).eventually (lt_mem_nhds (twice hp)),
      hb.eventually (gt_mem_nhds (twice (Real.rpow_pos_of_pos hp b)))]
    with _ hy ha hc hd
  exact ⟨hy, ha.le, hc.le, hd.le⟩

lemma recenter {y : V 4} {b : ℝ} (hx : x ∈ S.band) (hy : Good S x b y) :
    ∃ L : V 4 →L[ℝ] V 4, ‖L‖ ≤ 2 ∧ ∀ z,
      S.zoom x z = S.zoom (S.zoom x y) (L (-y + z)) := by
  have hp := h.ρ_pos hx
  have hq : 0 < S.ρ (sp (S.zoom x y)) := by rarith [hp, hy.cmp]
  refine ⟨S.r.scaleL (S.ρ (sp x) / S.ρ (sp (S.zoom x y))), ?_, fun z => ?_⟩
  · exact (h.weights.norm_scaleL (div_pos hp hq)).trans
      (max_le ((div_le_iff₀ hq).mpr hy.cmp) (by norm_num))
  · rw [zoom_def, zoom_def S (S.zoom x y), ← ContinuousLinearMap.comp_apply,
      ← S.r.scaleL_mul hq.le (div_pos hp hq).le, mul_div_cancel₀ _ hq.ne', zoom_def,
      map_add, map_neg, add_assoc, add_neg_cancel_left]

end Valid
end Sector

section Hy
variable {B : Budget} {S : Hy Sector} {A c : Hy (ℝ → ℝ)} {b : Hy ℝ}
  {R : Hy (ℝ → Matrix ι ι ℝ)} {x y : Hy (V 4)}

namespace Indicial
variable (h : Indicial B S c R A b)
include h

lemma jet_good {g : Hy (V 4 → E)} (hg : WPure B S A b g)
    (hx : Ev (x ∈ S.band)) (hy : Ev (S.Good x b y)) :
    AllJetAt B (A (x 0) * S.ρ (sp x) ^ b) (g ∘ S.zoom x) y := by
  obtain ⟨L, hL⟩ := ev_exists.mp (((h.valid.valid.and hx).and hy).mono
    fun p => p.1.1.recenter p.1.2 p.2)
  have hL' : ‖L‖ ≲ 1 := ⟨2, by norm_num, hL.mono fun p => by simpa using p.1⟩
  have hl : AllJetAt B 1 (fun z => L (-y + z)) y := by
    refine .comp_add_left (-y) (.of_clm (B.of_bound hL') ?_)
    simp only [neg_add_cancel, map_zero, norm_zero]
    exact .zero
  have hj := hg.scaled h.valid _ (hy.mono fun hy => hy.mem)
  have hk := hl.comp_left (g := g ∘ S.zoom (S.zoom x y))
    (A := A (x 0 + y 0) * S.ρ (sp (S.zoom x y)) ^ b) (by simpa using hj)
  refine (hk.congr ?_).mono (.mul ?_ ?_)
  · filter_upwards [hL] with _ hL
    exact Eventually.of_forall fun z => congrArg g (hL.2 z)
  · exact h.local_bound _ _ (hy.mono fun hy => hy.time) (hx.mono fun hx => hx.1.1)
      (hy.mono fun hy => by simpa using hy.small)
  · refine B.of_bound ⟨2, by norm_num, ?_⟩
    filter_upwards [h.valid.valid, hy] with _ hs hy
    simp only [abs_of_nonneg (Real.rpow_nonneg (hs.ρ_nonneg _) _)]
    exact hy.power

lemma jet_shift (s : Hy ℝ) (hs : Ev (s + y 0 ∈ S.time)) :
    AllJetAt B 1 (fun z : V 4 => R (s + z 0)) y := by
  have hi : AllJetAt B 1 (fun z => -y + z) y :=
    .comp_add_left (-y) (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))
  refine .comp_centered (f := fun z : V 4 => s + z 0) (h.jet_R _ hs) ?_
  simp only [add_sub_add_left_eq_sub]
  simp only [sub_eq_neg_add]
  exact hi.apply 0

lemma cont_R : Ev (ContinuousOn R S.time) := by
  change Ev (∀ s ∈ S.time, ContinuousWithinAt R S.time s)
  exact ev_forall.mpr fun s => ev_imp.mpr fun hs =>
    (h.jet_R s hs 0).cd.mono fun hc => hc.continuousAt.continuousWithinAt

variable [RetAPI]

lemma gap_shift {d : Hy ℝ} (hd : Ev (|d| ≤ 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : Hy ℝ, Ev (t ∈ S.time) → Ev (t + d ∈ S.time) → Ev (s ≤ t) →
      ‖Micro.ampAlong (fun u => R (u + d)) s t‖ * A s ≲[B]
        Real.exp ((b * S.r.κ - ε) * (t - s)) * A t := by
  obtain ⟨ε, he, hg⟩ := h.gap
  refine ⟨ε, he, fun s t ht ht' hst => ?_⟩
  have hst' : Ev (s + d ≤ t + d) := hst.mono fun h => by simpa
  have hs : Ev (s ∈ S.time) := by
    filter_upwards [h.past, hst, ht] with _ hp hs ht using hp hs ht
  have hs' : Ev (s + d ∈ S.time) := by
    filter_upwards [h.past, hst', ht'] with _ hp hs ht using hp hs ht
  have H := hg (s + d) (t + d) ht' hst'
  simp only [add_sub_add_right_eq_sub] at H
  refine .trans ?_ (H.trans (.mul .rfl (h.local_bound _ _ ht' ht (by simpa))))
  refine .mul (.of_abs_le ?_) (h.local_bound _ _ hs hs' (by simpa))
  filter_upwards [h.past, h.cont_R, ht', hst] with _ hp hc ht hs
  have hc' := hc.mono (image_subset_iff.mpr (show Iic t ⊆ (· + d) ⁻¹' S.time from
    fun _ hu => hp (add_le_add_left hu d) ht))
  rw [RetAPI.amp_translate isPreconnected_Iic d hc' (fun _ _ => rfl) hs self_mem_Iic]

lemma ret_shift (hx : Ev (x ∈ S.band)) {d : Hy ℝ}
    (hd : Ev (|d| ≤ 1)) (hxd : Ev (x 0 + d ∈ S.time)) :
    Retarded B (Iic (x 0)) (fun s => A s * S.ρ (sp (S.path x s)) ^ b)
      (fun s => R (s + d)) where
  past := .of_forall fun [_] => isLowerSet_Iic _
  pos := by
    filter_upwards [h.valid.valid, h.pos, h.past, hx] with _ hs ha hp hx
    intro t ht
    exact mul_pos (ha _ (hp ht hx.1.1)) (Real.rpow_pos_of_pos
      (hs.ρ_pos (hs.path_band hp hx ht)) _)
  cont := by
    filter_upwards [h.cont_R, h.past, hxd] with _ hc hp hx
    exact hc.comp (continuousOn_id.add continuousOn_const) (fun _ ht => hp (by simpa) hx)
  decay := by
    obtain ⟨ε, he, hg⟩ := h.gap_shift hd
    refine ⟨ε, he, fun s t ht hst => ?_⟩
    have ht₁ : Ev (t ∈ S.time) := by
      filter_upwards [h.past, ht, hx] with _ hp ht hx using hp ht hx.1.1
    have ht₂ : Ev (t + d ∈ S.time) := by
      filter_upwards [h.past, ht, hxd] with _ hp ht hx using hp (add_le_add_left ht _) hx
    simp only [← mul_assoc]
    refine ((hg s t ht₁ ht₂ hst).mul .rfl).trans (.of_abs_le ?_)
    filter_upwards [h.valid.valid] with _ hs
    rw [← S.path_path x s t, hs.ρ_path, Sector.time_path,
      Real.mul_rpow (Real.exp_pos _).le (hs.ρ_nonneg _), ← Real.exp_mul, ← mul_assoc,
      mul_right_comm _ (A t), ← Real.exp_add,
      show (b * S.r.κ - ε) * (t - s) + (s - t) * S.r.κ * b = -ε * (t - s) from by ring]

lemma ret_path (hx : Ev (x ∈ S.band)) :
    Retarded B (Iic (x 0)) (fun s => A s * S.ρ (sp (S.path x s)) ^ b) R := by
  have ht : Ev (x 0 ∈ S.time) := hx.mono fun hx => hx.1.1
  simpa only [add_zero] using h.ret_shift hx (d := 0) (.of_forall (by simp)) (by simpa)

/-- Parameter-dependent retarded solution, evaluated on a zoom neighborhood.
The coefficient estimates apply along each backward path, uniformly including
the parameter derivatives by coherence of the neighborhood (`good_path`). -/
lemma vret {g : Hy (V 4 → ι → ℝ)} (hg : WPure B S A b g) :
    WPure B S A b (Sector.vret S.r R g) where
  lower := by
    filter_upwards [h.valid.valid, h.past, hg.lower] with _ hs hp h0
    intro x hx
    unfold Sector.vret ret
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s js
    change _ *ᵥ g (S.path x s) = _
    rw [h0 (hs.path_lower hp hx js), Pi.zero_apply, Matrix.mulVec_zero]
  band x hx := by
    let r : Hy (V 4 → ℝ → Matrix ι ι ℝ) := fun y s => R (s + y 0)
    let f : Hy (V 4 → ℝ → ι → ℝ) := fun y s => g (S.zoom (S.path x s) y)
    have hn : Ev ({y | S.Good x b y} ∈ 𝓝 0) := by
      filter_upwards [h.valid.valid, hx] with _ hs hx using hs.eventually_good hx b
    have hr (y : Hy (V 4)) (hy : Ev (S.Good x b y)) :
        Retarded B (Iic (x 0)) (fun s => A s * S.ρ (sp (S.path x s)) ^ b) (r y) :=
      h.ret_shift hx (hy.mono fun p => p.small) (hy.mono fun p => p.time)
    have hj : AllJetAt B (A (x 0) * S.ρ (sp (S.path x (x 0))) ^ b)
        (fun y => ret (r y) (f y) (x 0)) 0 := by
      refine RetAPI.jet hn hr ?_ ?_ ?_ _ (.of_forall self_mem_Iic)
      · intro y hy
        change Ev (S.Good x b y) at hy
        filter_upwards [h.valid.valid, h.past, hg.cont h.valid, hy] with _ hs hp hc hy
        refine hc.comp ?_ (fun _ ht => (hs.good_path hp hy ht).mem)
        simp only [hs.zoom_path]
        exact ((S.cont_path _).comp (continuous_id.add continuous_const)).continuousOn
      · intro y hy s ht
        apply h.jet_shift
        change Ev (S.Good x b y) at hy
        filter_upwards [h.past, hy, ht] with _ hp hy ht using hp (add_le_add_left ht _) hy.time
      · intro y hy s ht
        apply h.jet_good (x := S.path x s) hg
        · filter_upwards [h.valid.valid, h.past, hx, ht] with _ hs hp hx ht
          exact hs.path_band hp hx ht
        · filter_upwards [h.valid.valid, h.past, hy, ht] with _ hs hp hy ht
          exact hs.good_path hp hy ht
    simp only [Sector.path_self] at hj
    apply hj.congr
    filter_upwards [h.valid.valid, h.past, h.cont_R, hn] with _ hs hp hc hn
    filter_upwards [hn] with y hy
    change S.Good x b y at hy
    change ret R (fun s => g (S.path (S.zoom x y) s)) (S.zoom x y 0) = _
    rw [Sector.time_zoom]
    exact (RetAPI.translate (x 0) (y 0) (hc.mono fun _ ht => hp ht hy.time)
      (fun _ _ => rfl) (fun s _ => congrArg g (hs.zoom_path x y s))).symm

end Indicial
end Hy

/-! ## Transport derivative and longitudinal derivative -/

namespace Sector

variable {S : Sector} {c : ℝ → ℝ} {R : ℝ → Matrix ι ι ℝ} {u g : V 4 → ι → ℝ}
  {x : V 4} {v : ℝ}

def transD (S : Sector) (R : ℝ → Matrix ι ι ℝ) (u : V 4 → ι → ℝ) (x : V 4) :=
  fderiv ℝ u x (S.vector x) - R (x 0) *ᵥ u x

section
open SmoothBranching.Extensions
omit [DecidableEq ι]

lemma comp_put {f : V 4 → E} (h : DifferentiableAt ℝ f (put x v)) :
    HasDerivAt (fun w => f (put x w)) (pd 1 f (put x v)) v :=
  h.hasFDerivAt.comp_hasDerivAt _ (deriv_put x v)

lemma deriv_transD (hc : c (x 0) ≠ 0) (h : ContDiffAt ℝ 2 u (put x v)) :
    HasDerivAt (fun w => S.transD R u (put x w))
      ((c (x 0))⁻¹ • lzero S.r c R u (put x v)) v := by
  simp only [transD, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ (n := 3),
    Fin.sum_univ_succ (n := 2), vector, tx_zero, tx_succ, Pi.mul_apply, one_smul, lzero,
    put_zero, inv_smul_smul₀ hc]
  have hp (i) := comp_put ((h.pd (m := 1) i le_rfl).differentiableAt one_ne_zero)
  apply HasDerivAt.fun_sub
  · rw [add_assoc]
    apply (hp 0).fun_add
    rw [← add_assoc, add_comm (S.r.κ • _)]
    apply HasDerivAt.fun_add
    · simpa only [mul_one] using!
        ((hasDerivAt_id' v).const_mul S.r.κ).smul (hp 1)
    · apply HasDerivAt.fun_sum
      intro i _
      exact (hp i.succ.succ).const_smul (S.r.speed i.succ * sp (sp x) i)
  · exact (mulVecB (R (x 0))).hasFDerivAt.comp_hasDerivAt _
      (comp_put (h.differentiableAt (by simp)))

lemma transD_path {s : ℝ} (h : DifferentiableAt ℝ u (S.path x s)) :
    HasDerivAt (fun t => u (S.path x t))
      (R s *ᵥ u (S.path x s) + S.transD R u (S.path x s)) s := by
  rw [transD, time_path, add_sub_cancel]
  exact h.hasFDerivAt.comp_hasDerivAt _ (S.deriv_path x s)

lemma Valid.transD_lower (hs : Valid S) (h : EqOn u 0 S.lower) :
    EqOn (S.transD R u) 0 S.lower := by
  intro x hx
  rw [transD, (h.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)).fderiv_eq, h hx]
  simp

lemma Valid.equation (hs : Valid S) (hc : ∀ t ∈ S.time, c t ≠ 0)
    (hu : ∀ x ∈ S.domain, ContDiffAt ℝ 2 u x) (h0 : EqOn u 0 S.lower)
    (hg : ContinuousOn (fun x => (c (x 0))⁻¹ • g x) S.domain) :
    EqOn (lzero S.r c R u) g S.domain ↔
      EqOn (S.transD R u) (S.vprim (fun x => (c (x 0))⁻¹ • g x)) S.domain := by
  constructor
  · intro e x hx
    have ha := hs.lower_subset (hs.base_lower hx)
    have hv : put x (x 1) ∈ S.domain := by simpa
    rw [vprim_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => S.transD R u (put x v)) _ (ii_put hg ha hv), put_self,
      hs.transD_lower h0 (hs.base_lower hx), Pi.zero_apply, sub_zero]
    intro v hv'
    have hm := ord_domain.uIcc_subset ha hv hv'
    rw [← e hm]
    exact deriv_transD (hc _ hx.1) (hu _ hm)
  · intro e x hx
    have hv : put x (x 1) ∈ S.domain := by simpa
    have hd := deriv_transD (S := S) (R := R) (hc _ hx.1) (hu _ hv)
    rw [put_self] at hd
    apply smul_right_injective _ (inv_ne_zero (hc _ hx.1))
    refine hd.unique ((hs.vprim_deriv hg hx).congr_of_eventuallyEq ?_)
    exact (e.eventuallyEq_of_mem (hs.isOpen_domain.mem_nhds hv)).comp_tendsto
      (deriv_put x (x 1)).continuousAt

end

lemma vret_path (S : Sector) (R : ℝ → Matrix ι ι ℝ) (g : V 4 → ι → ℝ) (x : V 4) :
    (fun s => Sector.vret S.r R g (S.path x s)) =
      ret R (fun s => g (S.path x s)) := by
  funext s
  change ret R (fun t => g (S.path (S.path x s) t)) s = _
  simp only [path_path]

end Sector

namespace Indicial

variable [RetAPI]
variable {B : Budget} {S : Hy Sector} {A c : Hy (ℝ → ℝ)} {b : Hy ℝ}
  {R : Hy (ℝ → Matrix ι ι ℝ)} {x : Hy (V 4)}
  {f g u v : Hy (V 4 → ι → ℝ)} (h : Indicial B S c R A b)
include h

omit [RetAPI] in
lemma ret_bound (hx : Ev (x ∈ S.band)) (hg : WPure B S A b g) :
    RetBound B (Iic (x 0)) (fun s => A s * S.ρ (sp (S.path x s)) ^ b)
      (fun s => g (S.path x s)) := by
  intro s hs
  apply hg.val h.valid (S.path x s)
  filter_upwards [h.valid.valid, h.past, hx, hs] with _ hv hp hx hs using hv.path_mem hp hx.1 hs

omit [RetAPI] in
lemma ret_eq (hx : Ev (x ∈ S.band)) (hu : WPure B S A b u)
    (e : Ev (EqOn (S.transD R u) g S.domain)) :
    Ev (RetEq (Iic (x 0)) R (fun s => g (S.path x s)) (fun s => u (S.path x s))) := by
  filter_upwards [h.valid.valid, h.past, hu.cd_on h.valid 1, e, hx] with _ hs hp hc he hx
  intro s ht
  have hm := hs.path_mem hp hx.1 ht
  dsimp only
  rw [← he hm]
  exact (Sector.transD_path ((hc _ hm).differentiableAt (by simp))).hasDerivWithinAt

lemma transD_unique (hu : WPure B S A b u) (hv : WPure B S A b v)
    (eu : Ev (EqOn (S.transD R u) g S.domain)) (ev : Ev (EqOn (S.transD R v) g S.domain)) :
    Ev (EqOn u v S.domain) := by
  change Ev (∀ x ∈ S.domain, u x = v x)
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  rcases domain_cases hx with hx | hx
  · filter_upwards [hu.lower, hv.lower, hx] with _ hu hv hx using (hu hx).trans (hv hx).symm
  · have he := (h.ret_path hx).unique (h.ret_eq hx hu eu) (h.ret_bound hx hu)
      (h.ret_eq hx hv ev) (h.ret_bound hx hv)
    filter_upwards [he] with _ he
    simpa only [Sector.path_self] using he self_mem_Iic

lemma transD_vret (hg : WPure B S A b g) :
    Ev (EqOn (S.transD R (Sector.vret S.r R g)) g S.domain) := by
  have hu := h.vret hg
  change Ev (∀ x ∈ S.domain, _)
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  rcases domain_cases hx with hx | hb
  · filter_upwards [h.valid.valid, hu.lower, hg.lower, hx] with _ hs hu hg hx
    exact (hs.transD_lower hu hx).trans (hg hx).symm
  · have hc : Ev (ContinuousOn (fun s => g (S.path x s)) (Iic (x 0))) := by
      filter_upwards [h.valid.valid, h.past, hg.cont h.valid, hx] with _ hs hp hc hx
      exact hc.comp (S.cont_path x).continuousOn (fun _ ht => hs.path_mem hp hx ht)
    have he := ((h.ret_path hb).solve hc (h.ret_bound hb hg)).1
    filter_upwards [he, hu.cd h.valid 1 x hx] with _ he hcd
    rw [← S.vret_path] at he
    rw [← S.path_self x] at hcd
    have hd := (Sector.transD_path (R := R) (hcd.differentiableAt (by simp))).hasDerivWithinAt
      (s := Iic (x 0))
    have hq := uniqueDiffOn_Iic (x 0) _ self_mem_Iic
    have hE := (hd.derivWithin hq).symm.trans ((he _ self_mem_Iic).derivWithin hq)
    simpa only [Sector.path_self, add_right_inj] using hE

/-! ## Inversion -/

section
omit [RetAPI]

lemma divide (hf : WPure B S A (b - 1) f) :
    WPure B S A (b - 1) (fun x => (c (x 0))⁻¹ • f x) :=
  (WBand.of_time h.valid h.jet_inv).smul_pure' hf h.valid

lemma equation (hu : WPure B S A b u) (hf : WPure B S A (b - 1) f) :
    Ev (EqOn (lzero S.r c R u) f S.domain) ↔
      Ev (EqOn (S.transD R u) (S.vprim (fun x => (c (x 0))⁻¹ • f x)) S.domain) := by
  apply eventually_congr
  filter_upwards [h.valid.valid, h.ne, hu.cd_on h.valid 2, hu.lower,
    (h.divide hf).cont h.valid] with _ hs hc hu h0 hg
  exact hs.equation hc hu h0 hg

end

lemma solve_aux (hf : WPure B S A (b - 1) f) :
    WPure B S A b (S.lift0 c R f) ∧
    Ev (EqOn (lzero S.r c R (S.lift0 c R f)) f S.domain) := by
  simp only [Sector.lift0_def]
  have hg := (h.divide hf).vprim h.valid
  exact ⟨h.vret hg, (h.equation (h.vret hg) hf).mpr (h.transD_vret hg)⟩

lemma unique_aux (hu : WPure B S A b u) (hv : WPure B S A b v)
    (e : Ev (EqOn (lzero S.r c R u) (lzero S.r c R v) S.domain)) :
    Ev (EqOn u v S.domain) :=
  h.transD_unique hu hv ((h.equation hu (h.lzero hv)).mp e)
    ((h.equation hv (h.lzero hv)).mp (.of_forall fun [_] _ _ => rfl))

end Indicial

public theorem indicialAPI [RetAPI] : IndicialAPI where
  solve := Indicial.solve_aux
  unique := Indicial.unique_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.indicialAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
