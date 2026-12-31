module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathProbe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore

/-!
# Testing in packet space

We test the equation on the analysis side by T paths. Also we test the
packet potential itself on these paths; this is related to the
light budget along rays.

For the equation, after
separating out pointwise errors controlled by the energy and
a phase mismatch, this reduces to testing on the synthesis side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake
open scoped Real ComplexConjugate

/-! ## Rates -/

section

variable {r : Rake}

theorem rate_nil : Veil.rate [] r = 0 := rfl

theorem rate_cons (u : PartVeil) (v : Veil) :
    Veil.rate (u :: v) r = u.rate r + v.rate r := by
  funext t j
  simp only [Veil.rate_eq, List.map_cons, List.sum_cons, Pi.add_apply]

theorem rate_one (u : PartVeil) :
    Veil.rate [u] r = u.rate r := by rw [rate_cons, rate_nil, add_zero]

theorem cont_rate_of_parts {v : Veil} (h : ∀ u ∈ v, Continuous (u.rate r)) :
    Continuous (v.rate r) := by
  induction v with
  | nil => rw [rate_nil]; exact continuous_const
  | cons u v ih =>
      rw [rate_cons]
      exact (h _ (by simp)).add (ih (fun _ hu => h _ (by simp [hu])))

private theorem cont_trace {u : PartVeil} {C : ℝ} (s : Sense)
    (hl : ∀ t x ξ t' x' ξ', ‖u.sym s t x ξ - u.sym s t' x' ξ'‖ ≤
      C * ((|t - t'| + dist x x') / u.R + ‖ξ - ξ'‖))
    {x : ℝ → S3} {ξ : ℝ → V 3} (hx : Continuous x) (hξ : Continuous ξ) :
    Continuous (fun t => u.sym s t (x t) (ξ t)) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_dist_tendsto_zero.mpr ?_
  let f := fun t' => C * ((|t' - t| + dist (x t') (x t)) / u.R + ‖ξ t' - ξ t‖)
  have hc : Continuous f := by unfold f; fun_prop
  exact squeeze_zero (fun _ => dist_nonneg) (g := f)
    (fun _ => by rw [dist_eq_norm]; exact hl ..) (by simpa [f] using hc.tendsto t)

end

section

variable [Request] [Design] [Scene] {r : Hy Rake} {p R c : Hy ℝ}

theorem cont_part_rate (hr : Ev (r.Structured p R c)) {u : Hy PartVeil} (hu : PartVeil.Basic u) :
    Ev (Continuous (u.rate r)) := by
  filter_upwards [hr, hu.lip] with i hr hl
  refine continuous_pi fun j => ?_
  unfold PartVeil.rate PartVeil.val
  exact (cont_trace _ (hl _) (hr.pos_cont ..)
    ((hr.freq_cont ..).const_smul u.p⁻¹)).const_smul u.R⁻¹

theorem cont_rate (hr : Ev (r.Structured p R c)) {v : Hy Veil} (hv : Veil.Basic v) :
    Ev (Continuous (v.rate r)) := by
  have hp : Ev (∀ u ∈ v, Continuous (u.rate r)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => cont_part_rate hr (hv.pieces u hu)
  exact hp.mono cont_rate_of_parts

end

/-! ## Cutoffs -/

theorem slot_iff {c R t} : t ∈ probeSlot c R ↔ |t - c| ≤ 0.002 * R :=
  ⟨fun ht => abs_le.mpr (by constructor <;> linarith only [ht.1, ht.2]),
    fun h => by rw [abs_le] at h; constructor <;> linarith⟩

structure Cut (χ : ℝ → ℂ) (c R B : ℝ) : Prop where
  rad : R ∈ Set.Ioc 0 1
  path : Tpath χ
  supp : PathSupp c (0.002 * R) χ
  bound (t) : ‖χ t‖ ≤ B
  deriv (t) : ‖deriv χ t‖ ≤ B / R

namespace Cut
variable {c R B : ℝ} {χ : ℝ → ℂ} (hχ : Cut χ c R B)
include hχ

theorem nonneg : 0 ≤ B := (norm_nonneg _).trans (hχ.bound 0)
theorem pos : 0 < R := hχ.rad.1
theorem supp_R : PathSupp c R χ := hχ.supp.mono (by linarith only [hχ.pos])
theorem supp_one : PathSupp c 1 χ := hχ.supp_R.mono hχ.rad.2

theorem atom : Tatom R χ ≤ 2 * B := bump_atom hχ.rad le_rfl hχ.supp_R hχ.bound hχ.deriv

theorem norm : T R χ ≤ 2 * B := (T_le_atom _ hχ.path).trans hχ.atom

end Cut

section

variable [Request] [Design] [Scene]

def HasCut (χ : Hy (ℝ → ℂ)) (c R : Hy ℝ) : Prop :=
  ∃ B : Hy ℝ, B ≲[faint] 1 ∧ Ev (Cut χ c R B)

theorem hasCut {χ : Hy (ℝ → ℂ)} {c R : Hy ℝ} (hc : ProbeCut χ c R)
    (hR : Ev (R ∈ Set.Ioc 0 1)) : HasCut χ c R := by
  obtain ⟨B, hB, -, he⟩ := uniform_le faint (fun _ => True)
    (fun t => ‖χ t‖ + R * ‖deriv χ t‖) (fun _ => 1) (.of_forall fun _ _ => zero_le_one)
    (fun t _ => (hc.size t).add (hc.deriv t))
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hR, hc.path, hc.supp] with i h hR hp hs
  simp only [forall_true_left, mul_one] at h
  refine ⟨hR, hp, hs, fun t => ?_, fun t => ?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg hR.1.le (norm_nonneg _))).trans (h t)
  · rw [le_div_iff₀ hR.1, mul_comm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (h t)

end

theorem T_test (R : ℝ) {r : Rake} {χ : ℝ → ℂ} (hχ : Tpath χ)
    {f : ℝ → r.Fiber} (hf : Tpath f) :
    T R (star χ • f) ≤ √2 * T R χ * T R f := by
  rw [← T_conj R hχ]
  exact T_bilinear R hχ.conj hf R (ContinuousLinearMap.lsmul ℝ ℂ)
    (fun x y => (norm_smul x y).le)

theorem star_supp {c b} {χ : ℝ → ℂ} (hs : PathSupp c b χ) : PathSupp c b (star χ) :=
  fun t ht => hs t (fun he => ht (by simp [he]))

/-- Restrict LP to support. -/
theorem lp_slot {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {c R} (hs : PathSupp c (0.002 * R) f) :
    lpNorm f 2 (volume.restrict (probeSlot c R)) = lpNorm f 2 volume := by
  rw [Tcook.lp_two hf.aestronglyMeasurable, Tcook.lp_two hf.aestronglyMeasurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  rw [slot_iff, not_le] at ht
  simp [hs.eq_zero ht]

theorem Cut.lp_test {r : Rake} {c R B} {χ : ℝ → ℂ} (hχ : Cut χ c R B)
    {f : ℝ → r.Fiber} (hf : Tpath f) :
    lpNorm (star χ • f) 2 volume ≤ B * lpNorm f 2 (volume.restrict (probeSlot c R)) := by
  rw [← lp_slot (f := star χ • f) (hχ.path.continuous.star.smul hf.continuous)
    (smul_supp (star_supp hχ.supp) f)]
  apply Tcook.lp_mono_mul hχ.nonneg (hf.memLp.restrict _)
  intro t
  rw [Pi.smul_apply', norm_smul, Pi.star_apply, norm_star]
  exact mul_le_mul_of_nonneg_right (hχ.bound t) (norm_nonneg _)

/-! ## The error pointwise -/

def track [Press] [UIdx] [Period] (w v : Veil) (r : Rake) (x : Wave) (t : ℝ) : r.Fiber :=
  WithLp.toLp 2 (w.mismatch v r t (atTime x t))

theorem continuous_act {r : Rake} {c : Rate r} {a : ℝ → r.Fiber}
    (hc : Continuous c) (ha : Continuous a) :
    Continuous fun t => c t • a t := by
  exact (PiLp.continuous_toLp ..).comp
    (hc.mul ((PiLp.continuous_ofLp ..).comp ha))

theorem equation_cont {r : Rake} {v : Veil} (hc : Continuous (v.rate r))
    {a : ℝ → r.Fiber} (ha : Tpath a) : Continuous (v.equation r a) := by
  unfold Veil.equation
  exact (continuous_act continuous_const ha.continuous_deriv).add
    (continuous_act hc ha.continuous)

theorem equation_supp {r : Rake} (v : Veil) {c R} {a : ℝ → r.Fiber} (hs : PathSupp c R a) :
    PathSupp c R (v.equation r a) := by
  intro t ht
  contrapose! ht
  rw [Veil.equation, hs.eq_zero ht, hs.deriv.eq_zero ht, smul_zero, smul_zero, add_zero]

section

variable [Press] [UIdx] [Period] {w v : Veil} {r : Rake} {p : ℝ} {x : Wave}

theorem norm_track (t) : ‖track w v r x t‖ = wnorm 1 (w.mismatch v r t (atTime x t)) := by
  rw [track, norm_toLp]

variable [TimeAPI] [BaseAPI] (hw : LocalTime w.op w.space)
include hw

theorem track_eq (hr : r.Tight p) (hx : Fits (full 1) x) (t) :
    track w v r x t = r.coeff (w.op x) t - v.rate r t • r.coeff x t := by
  rw [track, Veil.mismatch, MatOp.sub_ap, (hr.matrix_rowFin _).mul_ap,
    (MatOp.RowFin.diag _).mul_ap, coeff_apply, coeff_apply,
    hw.exact_slice (sliceable_of_one (floor1 hx)), WithLp.toLp_sub]
  congr 1
  ext i; dsimp; rw [MatOp.diag_ap]

theorem track_cont (hr : r.Tight p) (hx : Fits (full 1) x) (hwx : Fits (full 1) (w.op x))
    (hc : Continuous (v.rate r)) : Continuous (track w v r x) := by
  rw [funext (track_eq (v := v) hw hr hx)]
  exact (coeff_cont hr hwx).sub (continuous_act hc (coeff_cont hr hx))

variable [KitPt] [JointAPI] {C B c R : ℝ} {χ : ℝ → ℂ}
  (h : Shuttle r p C) (hx : Fits (full 2) x) (hχ : Cut χ c R B)
include h hx hχ

theorem equation_sub (t) :
    v.equation r (χ • r.coeff x) t - χ t • r.coeff (opPath x + w.op x) t =
      deriv χ t • (r.iSign • r.coeff x t) +
      χ t • (WithLp.toLp 2 (r.residual t (atTime x t)) - track w v r x t) := by
  rw [Veil.equation, deriv_smul (hχ.path.differentiable _)
    ((coeff_diff h.tight hx).differentiable one_ne_zero _), Pi.smul_apply', smul_add,
    smul_comm r.iSign, smul_comm r.iSign, smul_comm (v.rate r t),
    transport h.tight h.harness hx, map_add, Pi.add_apply, track_eq hw h.tight (floor2 hx)]
  simp only [smul_add, smul_sub]
  abel

theorem equation_error (t) :
    ‖v.equation r (χ • r.coeff x) t - χ t • r.coeff (opPath x + w.op x) t‖ ≤
      ((C+1) * B) * (‖track w v r x t‖ + edge x t / R) := by
  rw [equation_sub hw h hx hχ]
  have hs := (slice_fits (floor2 hx) t).self
  calc
    _ ≤ B / R * edge x t + B * (C * edge x t + ‖track w v r x t‖) := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, norm_labels r.norm_iSign, norm_smul, edge_eq]
      refine add_le_add (mul_le_mul (hχ.deriv t) (h.tight.coeff_bound hs) (norm_nonneg _)
        (div_nonneg hχ.nonneg hχ.pos.le))
        (mul_le_mul (hχ.bound _) ((norm_sub_le ..).trans ?_) (norm_nonneg _) hχ.nonneg)
      rw [norm_toLp]
      exact add_le_add ((h.residual t).ap hs).wnorm_le le_rfl
    _ ≤ B / R * edge x t + B * (C * (edge x t / R) + (C+1) * ‖track w v r x t‖) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ hχ.pos).mpr
          (mul_le_of_le_one_right (edge_nonneg ..) hχ.rad.2)) h.nonneg)
        (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left h.nonneg))) hχ.nonneg)
    _ = _ := by ring

/-! ## Test inequality -/

theorem probe_diff (hpath : Fits (full 1) (opPath x)) (hwx : Fits (full 1) (w.op x))
    (hc : Continuous (v.rate r)) {f : ℝ → r.Fiber} (hf : Tpath f) :
    ‖(∫ t, inner ℂ (f t) (v.equation r (χ • r.coeff x) t)) -
        pair (r.rebuild c (star χ • f)) (opPath x + w.op x)‖ ≤
      (C+1) * B * ∫ t in probeSlot c R, ‖f t‖ * (‖track w v r x t‖ + edge x t / R) := by
  let a := v.equation r (χ • r.coeff x)
  let b := χ • r.coeff (opPath x + w.op x)
  have hF := hpath.add hwx
  have he : (fun t => inner ℂ ((star χ • f) t) (r.coeff (opPath x + w.op x) t)) =
      fun t => inner ℂ (f t) (b t) := by
    funext t
    simp only [Pi.smul_apply', Pi.star_apply, inner_smul_left, b, inner_smul_right]
    simp
  have ca : Continuous a := equation_cont hc (h.path hχ.path hx)
  have cb : Continuous b := hχ.path.continuous.smul (coeff_cont h.tight hF)
  have sa : PathSupp c (0.002 * R) a := equation_supp _ (smul_supp hχ.supp _)
  have sb : PathSupp c (0.002 * R) b := smul_supp hχ.supp _
  have test : Tpath (star χ • f) := hχ.path.conj.smul hf
  rw [rebuild_pair h.tight test ((smul_supp (star_supp hχ.supp_one) f).mono (by norm_num))
      (floor1 hF),
    he, ← integral_sub (hf.integrable_inner ℂ ca) (hf.integrable_inner ℂ cb),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := probeSlot c R),
    ← integral_const_mul]
  · apply norm_integral_le_of_norm_le
    · have ct := track_cont hw h.tight (floor2 hx) hwx hc
      exact (continuous_const.mul (hf.continuous.norm.mul (ct.norm.add
        ((edge_cont (floor2 hx)).div_const R)))).continuousOn.integrableOn_Icc
    · exact .of_forall fun t => by
        rw [← inner_sub_right, mul_left_comm _ ‖f t‖]
        exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
          (equation_error hw h hx hχ t) (norm_nonneg _))
  · intro t ht
    rw [slot_iff, not_le] at ht
    change inner ℂ (f t) (a t) - _ = _
    rw [sa.eq_zero ht, sb.eq_zero ht, sub_self]

end

private theorem test_pair [KitPt] [Period] [TimeAPI] [JointAPI] [BaseAPI]
    {r : Rake} {p C c R B : ℝ} (h : Shuttle r p C)
    {χ : ℝ → ℂ} (hχ : Cut χ c R B) {f : ℝ → r.Fiber} (hf : Tpath f)
    {F g : Wave} (hF : Fits 1 F) (hg : Fits 1 g) :
    ‖pair (r.rebuild c (star χ • f)) F‖ ≤
      (C * lipCost * (√2 * (2*B))) * (T R f * Xdual opPath (F-g)) +
      B * (lpNorm f 2 (volume.restrict (probeSlot c R)) * wnorm 1 g) := by
  have hp : Tpath (star χ • f) := hχ.path.conj.smul hf
  have hs := smul_supp (star_supp hχ.supp_one) f
  have hs' := hs.mono (by norm_num : (1 : ℝ) ≤ 2)
  have hv := rebuild_fits h.tight hp hs'
  refine (norm_le_norm_sub_add _ (pair (r.rebuild c (star χ • f)) g)).trans ?_
  rw [← pair_sub_right]
  apply add_le_add
  · rw [← mul_assoc _ (T R f), mul_assoc _ (√2 * (2 * B))]
    refine (pair_le_Xr opPath 1 hv (hF.sub hg)).trans
      (mul_le_mul_of_nonneg_right (((X_le_Xr opPath R hv).trans (h.synthesis R hp hs)).trans
        (mul_le_mul_of_nonneg_left ((T_test R hχ.path hf).trans ?_)
          (mul_nonneg h.nonneg lipCost_nonneg))) (XdualR_nonneg ..))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ.norm
      (Real.sqrt_nonneg _)) (T_nonneg ..)
  · rw [← mul_assoc]
    exact ((floor1 hv).self.mono ((h.rebuild_norm hp hs').trans (hχ.lp_test hf))).pair_le_one
      hg.self

variable [Request] [Design] [Scene]

theorem press_maps [Press] [PressAPI] {v : Hy Veil} (hv : Veil.Basic v) (s : ℝ) :
    Ev (MMaps (full s) (full s) v.op) := by
  simpa [Lane.wt] using ((PressAPI.shift hv).bound s).maps

theorem path_maps [Kit] [GraphAPI] :
    Ev (MMaps (full 2) (full 1) opPath) := by
  have h := (shift_path.bound 1).maps
  norm_num [Lane.wt] at h
  exact h

theorem probe [Press] [PressAPI] [Kit] [GraphAPI] [JointAPI] [TimeAPI] [BaseAPI]
    {r : Hy Rake} {p c R : Hy ℝ} (h : Warp r p)
    {χ : Hy (ℝ → ℂ)} (hc : HasCut χ c R)
    {w v : Hy Veil} (hw : Veil.Basic w) (hv : Ev (Continuous (v.rate r)))
    {x g : Hy Wave} (hx : Ev (Fits (full 2) x)) (hg : Ev (Fits 1 g))
    {f : Paths r} (hf : Ev (Tpath f)) :
    ‖∫ t, inner ℂ (f t) (v.equation r (χ • r.coeff x) t)‖ ≲[faint]
      T R f * Xdual opPath (opPath x + w.op x - g) +
      lpNorm f 2 (volume.restrict (probeSlot c R)) * wnorm 1 g +
      ∫ t in probeSlot c R, ‖f t‖ * (‖track w v r x t‖ + edge x t / R) := by
  obtain ⟨B, hB, hcut⟩ := hc
  obtain ⟨C, hC, hs⟩ := h
  let z : Hy ℂ := ∫ t, inner ℂ (f t) (v.equation r (χ • r.coeff x) t)
  let X₁ : Hy ℝ := T R f * Xdual opPath (opPath x + w.op x - g)
  let X₂ : Hy ℝ := lpNorm f 2 (volume.restrict (probeSlot c R)) * wnorm 1 g
  let X₃ : Hy ℝ := ∫ t in probeSlot c R, ‖f t‖ * (‖track w v r x t‖ + edge x t / R)
  have h1 : Ev (0 ≤ X₁) := .of_forall (mul_nonneg (T_nonneg ..) (XdualR_nonneg ..))
  have h2 : Ev (0 ≤ X₂) := .of_forall (mul_nonneg lpNorm_nonneg (wnorm_nonneg ..))
  have h3 : Ev (0 ≤ X₃) := hcut.mono fun hc => integral_nonneg fun _ =>
    mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (div_nonneg (edge_nonneg ..) hc.pos.le))
  have he : Ev (‖z‖ ≤ ((C+1)*B)*X₃ + (C*lipCost*(√2*(2*B))*X₁ + B*X₂)) := by
    filter_upwards [hs, hcut, hx, hg, hf, hv, PressAPI.rules, press_maps hw 1, path_maps]
      with i h hc hx hg hf hv hr hm hp
    have hpath := hp.ap hx
    have hwx := hm.ap (floor2 hx)
    exact (norm_le_norm_sub_add ..).trans (add_le_add
      (probe_diff (hr.localTime w) h hx hc hpath hwx hv hf)
      (test_pair h hc hf (floor1 (hpath.add hwx)) hg))
  change ‖z‖ ≲[faint] X₁ + X₂ + X₃
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _)) he).trans
  aprice [h1, h2, h3, hB, hC]

omit [Request] [Design] [Scene] in
theorem inner_sign (r : Rake) (x y : r.Fiber) :
    inner ℂ (r.iSign • x) (r.iSign • y) = inner ℂ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, label_smul_apply]
  rw [map_mul, mul_mul_mul_comm, Complex.mul_conj', r.norm_iSign]; simp

omit [Request] [Design] [Scene] in
theorem eq_nil (r : Rake) (a : ℝ → r.Fiber) (t) :
    Veil.equation [] r a t = r.iSign • deriv a t := by
  rw [Veil.equation, rate_nil, Pi.zero_apply, zero_smul, add_zero]

variable [Press] [PressAPI] [Kit] [Stage] [GraphAPI] [Harness.Path]
  [JointAPI] [TimeAPI] [BaseAPI] [RakeData] [RakeBasic] [Yard] [RakeDynamics]

theorem probeThm : ProbeAPI where
  test {_ _ tc} h {_} hc {_ _} hw hv {_ _} hx hg {_} hf := by
    have hb := probe (warp_rake h tc) (hasCut hc (h.R_pos.and h.R_le)) hw
      (cont_rate (RakeBasic.structured h tc) hv) hx hg hf
    simpa only [norm_track, edge_eq] using hb
  soft_bound {r _ R _ E G a} hR ha hs hd hA hn test k := by
    refine soft_bound hR ha hs hd hA hn ?_ k
    intro f hf L hL
    have hb := test (fun t => r.iSign • f t) (hf.mono fun h => h.labels r.iSign)
      L (hL.mono fun h t => (norm_labels r.norm_iSign _).le.trans (h t))
    simp only [eq_nil, inner_sign] at hb
    refine hb.trans (.of_le ?_ ?_)
    · filter_upwards [hn, hL] with i hn hL using
        add_nonneg (mul_nonneg hn.1 (T_nonneg ..))
          (mul_nonneg hn.2 ((norm_nonneg _).trans (hL 0)))
    · filter_upwards [hn, hf] with i hn hf
      have h := T_labels R hf zero_le_one fun j => (r.norm_iSign j).le
      rw [one_mul] at h
      exact add_le_add (mul_le_mul_of_nonneg_left h hn.1) le_rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Path.probeThm

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake
open scoped Real ComplexConjugate

/-! ## Cost of the rate as a functional

Insert a small time cutoff ("curtain") supported in the
ray tracking region. -/

def curtain (c R : ℝ) : ℝ → ℝ := lip c (0.0021 * R) (0.003 * R)

def muted {r : Rake} (p : Rate r) (c R : ℝ) : Rate r := fun t => curtain c R t • p t

section
variable {r : Rake}

theorem muted_zero (c R) : muted (r := r) 0 c R = 0 :=
  funext fun _ => smul_zero ..

theorem muted_add (p q : Rate r) (c R) : muted (p+q) c R = muted p c R + muted q c R :=
  funext fun _ => smul_add ..

theorem muted_entry (p : Rate r) (c R t j) :
    muted p c R t j = curtain c R t * p t j := Complex.real_smul ..

variable {R : ℝ} (hR : 0 < R)
include hR

theorem curtain_supp (c) : PathSupp c (0.003 * R) (curtain c R) :=
  lip_supp c (by linarith) (by positivity)

theorem curtain_path (c) : Tpath (curtain c R) :=
  lip_path c (by linarith) (by positivity)

theorem curtain_abs (c t) : |curtain c R t| ≤ 1 := lip_abs _ (by linarith) _

theorem muted_supp (p : Rate r) (c j) : HasCompactSupport (muted p c R · j) :=
  (show PathSupp c (0.003 * R) _ from fun t h => curtain_supp hR c t
    (fun he => h (by rw [muted_entry, he]; simp))).compact

theorem muted_eq (p : Rate r) {c t} (ht : |t - c| ≤ 0.0021 * R) :
    muted p c R t = p t := by
  rw [muted, curtain, lip_one _ (by linarith) ht, one_smul]

theorem curtain_atom (hR' : R ≤ 1) (c) : Tatom R (curtain c R) ≤ 2 * 5000 :=
  bump_atom ⟨hR, hR'⟩ le_rfl ((curtain_supp hR c).mono (by linarith))
    (fun t => (curtain_abs hR c t).trans (by norm_num))
    (fun t => (lip_d c (by linarith) t).trans
      ((div_le_div_iff₀ (by linarith) hR).mpr (by linarith)))

end

structure Heard {r : Rake} (p : Rate r) (R K B : ℝ) : Prop where
  K0 : 0 ≤ K
  B0 : 0 ≤ B
  cont : Continuous p
  bound (t j) : ‖p t j‖ ≤ B
  test (j) (f : ℝ → ℂ) (hf : Tpath f) : ‖∫ t, p t j * f t‖ ≤ K * Tatom R f

namespace Heard
variable {r : Rake} {p q : Rate r} {R K L B C : ℝ}

theorem zero (r : Rake) (R) : Heard (r := r) 0 R 0 0 where
  K0 := le_rfl
  B0 := le_rfl
  cont := continuous_const
  bound t j := by simp
  test j f _ := by simp

variable (h : Heard p R K B)
include h

theorem cont' (j) : Continuous (p · j) := continuous_pi_iff.mp h.cont j

theorem integrable (j) {f : ℝ → ℂ} (hf : Tpath f) : Integrable (fun t => p t j * f t) :=
  ((h.cont' j).mul hf.continuous).integrable_of_hasCompactSupport hf.supp.mul_left

theorem cost (j) {f : ℝ → ℂ} (hf : Tpath f) : ‖∫ t, p t j * f t‖ ≤ K * T R f := by
  refine T_elim R (fun f => ‖∫ t, p t j * f t‖) ?_ h.K0 (h.test j) hf
  intro a b ha hb
  simp only [Pi.add_apply, mul_add, integral_add (h.integrable j ha) (h.integrable j hb)]
  exact norm_add_le ..

theorem add (g : Heard q R L C) : Heard (p + q) R (K + L) (B + C) where
  K0 := add_nonneg h.K0 g.K0
  B0 := add_nonneg h.B0 g.B0
  cont := h.cont.add g.cont
  bound t j := (norm_add_le ..).trans (add_le_add (h.bound t j) (g.bound t j))
  test j f hf := by
    simp only [Pi.add_apply, add_mul, integral_add (h.integrable j hf) (g.integrable j hf)]
    exact (norm_add_le ..).trans (add_le_add (h.test j f hf) (g.test j f hf))

theorem clip (hc : ∀ t j, conj (p t j) = p t j)
    (hs : ∀ j, HasCompactSupport (p · j)) : Clip p R K B where
  K0 := h.K0
  B0 := h.B0
  real := hc
  cont := h.cont'
  supp := hs
  bound := h.bound
  test j f hf := by
    have h₁ := h.cost j hf.conj
    rw [T_conj _ hf] at h₁
    simp only [RCLike.inner_apply]
    exact h₁.trans (mul_le_mul_of_nonneg_left (T_le_atom R hf) h.K0)

theorem form {a b : ℝ → r.Fiber} (ha : Tpath a) (hb : Tpath b) :
    ‖∫ t, inner ℂ (a t) (p t • b t)‖ ≤ (K * √2) * (T R b * T R a) := by
  let c j := fun t => b t j * conj (a t j)
  have hc (j) : Tpath (c j) := (hb.component j).mul (ha.component j).conj
  have he : (fun t => inner ℂ (a t) (p t • b t)) = fun t => ∑ j, p t j * c j t := by
    funext t
    simp only [PiLp.inner_apply, RCLike.inner_apply, label_smul_apply, mul_assoc, c]
  rw [he, integral_finsetSum _ (fun j _ => h.integrable j (hc j))]
  let ca j := T R fun t => a t j
  let cb j := T R fun t => b t j
  calc
    _ ≤ (K * √2) * ∑ j, cb j * ca j := by
      rw [Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => (h.cost j (hc j)).trans ?_)
      have hm := T_mul R (hb.component j) (ha.component j).conj R
      rw [T_conj R (ha.component j), mul_assoc] at hm
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm h.K0
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt ..).trans
      (mul_le_mul (T_components R hb) (T_components R ha)
        (Real.sqrt_nonneg _) (T_nonneg ..))) (mul_nonneg h.K0 (Real.sqrt_nonneg _))

end Heard

theorem heard_list {r : Rake} {v : Veil} {c R K B : ℝ}
    (h : ∀ u ∈ v, Heard (muted (u.rate r) c R) R K B) :
    Heard (muted (v.rate r) c R) R (v.length * K) (v.length * B) := by
  induction v with
  | nil =>
    rw [rate_nil, muted_zero, List.length_nil, Nat.cast_zero, zero_mul, zero_mul]
    exact Heard.zero ..
  | cons u v ih =>
    rw [rate_cons, muted_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1,
      add_mul, add_mul, one_mul, one_mul]
    exact (h u (by simp)).add (ih (fun _ hg => h _ (by simp [hg])))

theorem real_rate {r : Rake} {v : Veil} (h : ∀ u ∈ v, u.Symmetric) (t j) :
    conj (v.rate r t j) = v.rate r t j := by
  induction v with
  | nil => rw [rate_nil]; simp
  | cons u v ih =>
    rw [rate_cons, Pi.add_apply, Pi.add_apply, map_add, ih (fun _ hg => h _ (by simp [hg])),
      PartVeil.rate, PartVeil.val, Complex.real_smul, map_mul, Complex.conj_ofReal,
      (h u (by simp)).real]

theorem ltwo {f : ℝ → ℂ} (hf : Tpath f) (R) :
    √(PartVeil.ltwo f * PartVeil.ltwo (deriv f)) ≤ Tatom R f := by
  rw [PartVeil.ltwo, PartVeil.ltwo, ← Tcook.lp_two hf.memLp.aestronglyMeasurable,
    ← Tcook.lp_two hf.memLp_deriv.aestronglyMeasurable, Tatom]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) lpNorm_nonneg)

variable [Request] [Design] [Scene]
open scoped Years.TimePrice

theorem rake_scale {u : Hy PartVeil} (h : PartVeil.Scale u) : RakeScale u.p u.R where
  p_pos := h.p_pos
  R_pos := h.R_pos
  R_le := h.R_le
  high := by price [h.high, huge.one_strict]
  p_poly := h.p_poly

theorem muted_poly {u : Hy PartVeil} (hu : PartVeil.Basic u) (r : Hy Rake)
    {c R : Hy ℝ} (hR : Ev (0 < R)) (t : Hy ℝ) (j : [UIdx] → r.Label) :
    ‖muted (u.rate r) c R t j‖ ≲[coarse] 1 := by
  have he : Ev (‖muted (u.rate r) c R t j‖ ≤ u.R⁻¹ * N ^ (0.0001 : ℝ)) := by
    filter_upwards [hu.bound, hu.R_pos, hR] with i h hr hR
    rw [muted_entry, norm_mul, Complex.norm_real, Real.norm_eq_abs, PartVeil.rate, PartVeil.val,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _))
      (curtain_abs hR ..)).trans (mul_le_mul_of_nonneg_left (h ..) (inv_nonneg.mpr hr.le))
  price [he, huge.same_poly, hu.high, hu.R_pos, hu.p_poly]

section

variable [Yard] [Kit] [RakeData] [RakeBasic] [RakeDynamics]

theorem muted_test {u : Hy PartVeil} {L : Hy ℝ} (hL : Ev (1 ≤ L))
    (hu : PartVeil.LightOn u (Ray.flow Yard.dome) L)
    {p R c : Hy ℝ} (hp : RakeScale p R) (j : [UIdx] → (rake p R c).Label)
    (f : Hy (ℝ → ℂ)) (hf : Ev (Tpath f)) :
    ‖∫ t, muted (u.rate (rake p R c)) c R t j * f t‖ ≲[faint] L * Tatom R f := by
  let r : Hy Rake := rake p R c
  let t₀ : Hy ℝ := c - 0.003 * R
  let s : Hy Sense := r.side j
  let q : Hy (S3 × V 3) := (r.center t₀ j, r.mom t₀ j)
  let g : Hy (ℝ → ℂ) := curtain c R • f
  have hg : Ev (Tpath g) := by
    filter_upwards [hf, hp.R_pos] with i hf hR using (curtain_path hR c).smul hf
  have hq : Ev (q.2 ≠ 0) := by
    filter_upwards [RakeBasic.structured hp c, hp.R_pos, hp.p_pos] with i h hR hp
    have ht : |t₀ - c| ≤ 0.003 * R := abs_le.mpr (by dsimp [t₀]; constructor <;> linarith)
    exact norm_pos_iff.mp ((div_pos hp (by norm_num)).trans_le (h.freq_band _ ht _ _).1)
  have hs : Ev (Function.support g ⊆ Set.Icc t₀ (t₀ + 0.01)) := by
    filter_upwards [hp.R_pos, hp.R_le] with i hR hR'
    intro t ht
    have hm := abs_le.mp (curtain_supp hR c t (fun he => ht (by simp [g, he])))
    constructor <;> dsimp [t₀] <;> linarith only [hm, hR']
  have he : Ev ((fun t => muted (u.rate r) c R t j * f t) =
      fun t => u.ray (Ray.flow Yard.dome) s t₀ q t * g t) := by
    filter_upwards [RakeDynamics.rays hp c] with i h
    funext t
    dsimp only [PartVeil.ray, s, q, r, center, mom, g]
    rw [muted_entry, PartVeil.rate, h t₀ t, Pi.smul_apply', Complex.real_smul]
    ring
  have hb := hu s t₀ q hq g (hg.mono (·.diff)) hs
  have he' : Ev (L * √(PartVeil.ltwo g * PartVeil.ltwo (deriv g)) ≤
      L * (√2 * (2 * 5000) * Tatom R f)) := by
    filter_upwards [hL, hp.R_pos, hp.R_le, hf, hg] with i hL hR hR' hf hg
    have h := Tatom_bilinear R (curtain_path hR c) hf R
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun a b => (norm_smul a b).le)
    exact mul_le_mul_of_nonneg_left (((ltwo hg R).trans h).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (curtain_atom hR hR' c) (Real.sqrt_nonneg _))
        (Tatom_nonneg ..))) (zero_le_one.trans hL)
  have hd : Ev (‖∫ t, muted (u.rate r) c R t j * f t‖ =
      ‖∫ t, u.ray (Ray.flow Yard.dome) s t₀ q t * g t‖) :=
    he.mono fun h => by rw [h]
  change ‖∫ t, muted (u.rate r) c R t j * f t‖ ≲[faint] L * Tatom R f
  aprice [hd, hb, he', hL]

def HeardAt (v : Hy Veil) (r : Hy Rake) (c R L : Hy ℝ) : Prop :=
  ∃ K B : Hy ℝ, K ≲[faint] L ∧ B ≲[coarse] 1 ∧ Ev (Heard (muted (v.rate r) c R) R K B)

theorem heard [RakePositive] {v : Hy Veil} (hv : Veil.Basic v) {L : Hy ℝ}
    (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {p R : Hy ℝ} (hp : RakeScale p R) (c : Hy ℝ) :
    HeardAt v (rake p R c) c R L := by
  let r : Hy Rake := rake p R c
  let : ∀ [UIdx], Nonempty r.Label :=
    ⟨⟨⟨0, RakePositive.pos p R c⟩, .pos, 0, 0⟩⟩
  have hc : Ev (∀ u ∈ v, Continuous (u.rate r)) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu =>
      cont_part_rate (RakeBasic.structured hp c) (hv.pieces u hu)
  obtain ⟨B, hB, hB₀, hb⟩ := uniform_le coarse
    (fun z : PartVeil × ℝ × r.Label => z.1 ∈ v)
    (fun z => ‖muted (z.1.rate r) c R z.2.1 z.2.2‖)
    (fun _ => 1) (.of_forall fun _ _ => zero_le_one)
    (fun z hz => muted_poly (hv.pieces _ hz) r hp.R_pos z.2.1 z.2.2)
  obtain ⟨C, hC, hC₀, he⟩ := uniform_le faint
    (fun z : PartVeil × r.Label × (ℝ → ℂ) => z.1 ∈ v ∧ Tpath z.2.2)
    (fun z => ‖∫ t, muted (z.1.rate r) c R t z.2.1 * z.2.2 t‖)
    (fun z => L * Tatom R z.2.2)
    (hL.mono fun h _ _ => mul_nonneg (zero_le_one.trans h) (Tatom_nonneg ..))
    (fun z hz => muted_test hL (hl _ (hz.mono (·.1))) hp z.2.1 z.2.2 (hz.mono (·.2)))
  refine ⟨v.length * (C * L), v.length * B, by aprice [hv.length, hC],
    by aprice [hv.length, hB, Budget.subpow_le_poly 0 m⁻¹], ?_⟩
  filter_upwards [hC₀, hB₀, hL, hc, hb, he, hp.R_pos] with i cp bp lp cc b e hR
  apply heard_list
  intro u hu
  refine ⟨mul_nonneg cp.le (zero_le_one.trans lp), bp.le,
    (curtain_path hR c).continuous.smul (cc u hu), fun t j => ?_, fun j f hf => ?_⟩
  · simpa using b (u,t,j) hu
  · rw [mul_assoc]
    exact e (u,j,f) ⟨hu,hf⟩

end

theorem HeardAt.toneable {v : Hy Veil} {r : Hy Rake} {c R L : Hy ℝ}
    (h : HeardAt v r c R L) (hs : Veil.Scalar v)
    (hR : Ev (R ∈ Set.Ioc 0 1)) (hL : Ev (1 ≤ L)) : Toneable v r R c L := by
  obtain ⟨K, B, hK, hB, hh⟩ := h
  have hs' : Ev (∀ u ∈ v, u.Symmetric) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => hs u hu
  refine ⟨muted (v.rate r) c R, K, B, hR, hL, ?_, hR.mono fun h _ => muted_eq h.1 _, hK, hB⟩
  filter_upwards [hs', hh, hR] with i hs h hR
  exact h.clip (fun t j => by rw [muted_entry, map_mul, Complex.conj_ofReal, real_rate hs])
    (muted_supp hR.1 _ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path
