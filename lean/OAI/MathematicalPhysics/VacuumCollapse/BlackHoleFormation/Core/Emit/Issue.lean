module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenContact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Hyperbolic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The long-period station

We test the short-period windows of the long-period echo-limit station.
The lengths at successive short seams don't have to have a fixed ratio,
but their ratios are all close to the base ratio, and the long-period
ratio is exactly the desired one.

The strict tests continue to hold on individual short windows,
and we get a closed orbit around a cycle of any length by hyperbolic
continuation at the base. The tests concatenate; the orbit at the
long period is null and has a genuinely split return derivative.
Thus we get the common pre-probe badge and emitter tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Concatenation of emitter tests

Propagation of strict tests through arbitrarily many consecutive short
windows, and recovery of a hyperbolic return on a closed orbit.
-/

section

open Set SmoothBranching.Slope SmoothBranching.Emitter

/-- Uniform affine-frequency test. -/
@[expose] public def Freq (D : Set (V 3)) (g : MatField) (s t : ℝ) : Prop :=
  ∀ w, Stays g s w t D → b g s w = 0 → theta g s w t < 1 / 2

/-- Composable emitter tests on one window, with a candidate red ray starting
at `z`, length scale ratio `r` and growth bound `R`. -/
public structure Leg (D : Set (V 3)) (p : Z →L[ℝ] V 5) (g : MatField)
    (s : ℝ) (z : Z) (t r R : ℝ) : Prop where
  lt : s < t
  pos : 0 < r
  R_one : 1 < R
  freq : Freq D g s t
  stay : Stays g s z t (interior D)
  gain : b g s z = 0 → Gain p (fderiv ℝ (b g s) z) (Dflow g s z t)
  D_lt : ‖Dflow g s z t‖ < R
  strong : theta g s z t < r
  slow : r * R < 1
  blow : r ^ 2 < theta g s z t
  jac : r ^ 3 * R ^ 2 < theta g s z t

variable {D : Set (V 3)} {p : Z →L[ℝ] V 5} {g : MatField}
  {s t u r R r' R' : ℝ} {z : Z}

private lemma db_flow [ContactAPI] (h : Lives g s z t) (h0 : b g s z = 0) (v : Z) :
    fderiv ℝ (b g t) (flow g s z t) (Dflow g s z t v) =
      theta g s z t ^ 2 * fderiv ℝ (b g s) z v :=
  congrArg Prod.snd (h.normal_Dflow h0 v)

private lemma db_window [ContactAPI] (g : MatField) (a L s : ℝ) (z v : Z) :
    fderiv ℝ (b (Coord.window g a L) s) z v =
      (L ^ 2)⁻¹ * fderiv ℝ (b g (a + s)) z v := by
  change (normal (Coord.window g a L) s z v).2 = _
  rw [normal_window]
  rfl

variable [Slope.API] [AffAPI]

private lemma Freq.trans (h : Freq D g s t) (h' : Freq D g t u) (ht : t ∈ uIcc s u) :
    Freq D g s u := by
  intro w hw h0
  have a := hw.sub ht
  have b' : Stays g t (flow g s w t) u D :=
    a.symm.trans (by rw [a.lives.flow_back]; exact hw)
  rw [a.lives.theta_comp hw.lives]
  have lt := h' _ b' (by rw [a.lives.b_flow, h0, zero_mul])
  exact (mul_lt_of_lt_one_right (theta_pos ..)
    (lt.trans (by norm_num))).trans (h _ a h0)

namespace Leg

variable [ContactAPI]

public lemma trans (h : Leg D p g s z t r R) (h' : Leg D p g t (flow g s z t) u r' R') :
    Leg D p g s z u (r * r') (R * R') := by
  have a := h.stay.trans h'.stay
  have ht := h.stay.lives.theta_comp a.lives
  have hd := h.stay.lives.Dflow_flow a.lives
  have hf := h.freq.trans h'.freq
    (Icc_subset_uIcc ⟨h.lt.le, h'.lt.le⟩)
  refine ⟨h.lt.trans h'.lt, mul_pos h.pos h'.pos, one_lt_mul h.R_one.le h'.R_one,
    hf, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    rw [← hd]
    refine (h.gain hn).comp (h'.gain (by rw [h.stay.lives.b_flow, hn, zero_mul]))
      (fun v hv => ?_)
    rw [db_flow h.stay.lives hn, hv, mul_zero]
  · rw [← hd, mul_comm R]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans_lt
      (mul_lt_mul'' h'.D_lt h.D_lt (norm_nonneg _) (norm_nonneg _))
  · rw [ht]
    exact mul_lt_mul'' h.strong h'.strong (theta_pos ..).le (theta_pos ..).le
  · rw [mul_mul_mul_comm]
    exact (mul_le_of_le_one_right
      (mul_pos h.pos (zero_lt_one.trans h.R_one)).le h'.slow.le).trans_lt h.slow
  · rw [ht, mul_pow]
    exact mul_lt_mul'' h.blow h'.blow (sq_nonneg _) (sq_nonneg _)
  · rw [ht, mul_pow, mul_pow, mul_mul_mul_comm]
    exact mul_lt_mul'' h.jac h'.jac
      (mul_nonneg (pow_nonneg h.pos.le _) (sq_nonneg _))
      (mul_nonneg (pow_nonneg h'.pos.le _) (sq_nonneg _))

public lemma of_window {a L : ℝ} (h : Leg D p (Coord.window g a L) s z t r R) (hL : L ≠ 0) :
    Leg D p g (a + s) z (a + t) r R where
  lt := add_lt_add_right h.lt a
  pos := h.pos
  R_one := h.R_one
  freq := by
    intro w hw hn
    rw [← theta_window hL]
    exact h.freq w ((stays_window hL).mpr hw) (by rw [b_window, hn, mul_zero])
  stay := (stays_window hL).mp h.stay
  gain := by
    intro hn v hv ht
    rw [← Dflow_window hL]
    exact h.gain (by rw [b_window, hn, mul_zero]) v hv (by rw [db_window, ht, mul_zero])
  D_lt := by rw [← Dflow_window hL]; exact h.D_lt
  strong := by rw [← theta_window hL]; exact h.strong
  slow := h.slow
  blow := by rw [← theta_window hL]; exact h.blow
  jac := by rw [← theta_window hL]; exact h.jac

/-- Closing up modulo rescaling forces the candidate ray to be null:
its squared proper speed at the return seam scales with the square of
the affine parameter ratio, but also with the square of the length ratio.
This discrepancy also gives contraction transverse to the null cone. -/
public lemma closed {q : Profile} (s : Station q) (h : Leg q.D p s.g 0 s.z q.P r s.R)
    (hw : Coord.window s.g q.P r = s.g) (hf : flow s.g 0 s.z q.P = s.z) :
    b s.g 0 s.z = 0 ∧ s.Repeller := by
  let c := (r ^ 2)⁻¹ * theta s.g 0 s.z q.P ^ 2
  have c0 : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
  have c1 : c < 1 := (inv_mul_lt_one₀ (pow_pos h.pos _)).mpr
    (pow_lt_pow_left₀ h.strong (theta_pos ..).le (by decide))
  have hn : b s.g 0 s.z = 0 := by
    have hb := b_window s.g q.P r 0 (flow s.g 0 s.z q.P)
    rw [hw, add_zero, h.stay.lives.b_flow, hf, mul_comm (b ..), ← mul_assoc] at hb
    by_contra he
    exact c1.ne' (mul_right_cancel₀ he ((one_mul _).trans hb))
  have hc : ‖c‖ < 1 := (Real.norm_of_nonneg c0).trans_lt c1
  refine ⟨hn, (h.gain hn).split ?_ hc (fun v => ?_)⟩
  · simp [Z, V]
  · have hd := db_window s.g q.P r 0 (flow s.g 0 s.z q.P) (Dflow s.g 0 s.z q.P v)
    rw [hw, add_zero, db_flow h.stay.lives hn, hf, ← mul_assoc] at hd
    exact hd

end Leg

end

/-!
## Near the base station

Openness of the strict one-window tests; cyclic continuation.
-/

section

open Set Filter SmoothBranching.Slope SmoothBranching.Emitter
open scoped Topology Matrix.Norms.Elementwise

private def Winds (g : MatField) (z : Z) (T : ℝ) : Prop :=
  let x t := pos t (flow g 0 z t)
  StationWinds (Coord.K g ∘ x) (Coord.P g ∘ x) T

variable {ι : Type} {l : Filter ι} {f : ι → MatField} {g : MatField}
  {T : ℝ} {z : Z}

private lemma Winds.mono (h : Winds g z T) {T' : ℝ} (hle : T ≤ T') : Winds g z T' :=
  let ⟨u, v, hs, ht⟩ := h
  ⟨u, v, hs.trans (Icc_subset_Icc_right hle), ht⟩

-- Same phase argument as SB's Deck.curvature.

private lemma curvature {p : Profile} (s : Station p) (h : Winds s.g s.z p.P) :
    s.Curvature true where
  winds _ := h
  peak := by
    obtain ⟨u, v, hs, ht⟩ := h
    obtain ⟨t, ht, he⟩ := ht.covers 1 (by simp)
    refine ⟨t, Icc_subset_uIcc (hs ht), ?_⟩
    have hr := congrArg Complex.re he
    rw [Emitter.phase, Complex.div_ofReal_re, Complex.one_re] at hr
    exact (div_ne_zero_iff.mp (hr.symm ▸ one_ne_zero)).1

variable [Slope.API]

private lemma Winds.eventually (hw : Winds g z T) (hz : Lives g 0 z T)
    (ha : Along 2 l f g 0 z T) {y : ι → Z} (hy : Tendsto y l (𝓝 z))
    (hl : ∀ᶠ i in l, Lives (f i) 0 (y i) T) :
    ∀ᶠ i in l, Winds (f i) (y i) T := by
  obtain ⟨u, v, hs, h⟩ := hw
  let x i t := pos t (flow (f i) 0 (y i) t)
  let F i t := Complex.mk (Coord.K (f i) (x i t)) (Coord.P (f i) (x i t))
  refine (h.stable (l := l) (F := F) ?_ ?_).elim
    (fun _ hc => hc.2.mono fun i hi => ⟨u, v, hs, hi.2⟩)
  · intro t ht
    have ht' := Icc_subset_uIcc (hs ht)
    have hm := ha t ht'
    have hx : Tendsto (fun p => x p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (pos t (flow g 0 z t))) :=
      ((contDiff_pos (k := 1)).continuous.tendsto _).comp (tendsto_snd.prodMk_nhds
        ((hz.sub ht').tendsto_flow ((ha.sub ht').reindex tendsto_fst)
          tendsto_const_nhds (hy.comp tendsto_fst) tendsto_snd))
    have hg := hm.tends.tendsto.comp (tendsto_fst.prodMk hx)
    have hr := (hm.riemann (k := 0) (by decide)).tendsto.comp (tendsto_fst.prodMk hx)
    exact Curvature.tends_complex (Curvature.tends_k hm.metric.det_ne hg hr)
      (Curvature.tends_p hm.metric.det_ne hg hr)
  · filter_upwards [hl] with i hi t ht
    have hsub := hi.sub (Icc_subset_uIcc (hs ht))
    exact (Curvature.tends_complex hsub.finish.K_continuousAt
      hsub.finish.P_continuousAt).comp hsub.deriv_pos.continuousAt

variable [AffAPI] [CompactAPI]
  {p : Profile} {s : Station p}

-- As in the window bounds of Emitter.Lift, here for the strict bound.

private lemma freq_near (h : GoodBasic p s s.g p.ρ)
    (hc : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
      Coord.TendsMetricAt 2 l f s.g (tx t x)) :
    ∀ᶠ i in l, Freq p.D (f i) 0 p.P := by
  unfold Freq
  refine ev_all_ultra fun u hu y => Ultrafilter.eventually_imp.mpr fun hy =>
    Ultrafilter.eventually_imp.mpr fun hn => ?_
  have cv t ht x hx := (hc t ht x hx).filter_mono hu
  obtain ⟨C, _, hb⟩ := CompactAPI.bound h.compact cv h.temporal
  have mem : ∀ᶠ i in u, y i ∈ Metric.closedBall 0 C := by
    filter_upwards [hb, hy, hn] with i hi hs hn
    exact mem_closedBall_zero_iff.mpr
      (hi _ left_mem_uIcc _ hs.start hn.ge).1
  obtain ⟨w, _, ht⟩ := compact_lim (isCompact_closedBall ..) mem
  have hw := stays_of_tendsto h.compact cv h.temporal ht
    (hy.and (hn.mono fun _ h => h.ge))
  have h0 : b s.g 0 w = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((tendsCAt_b (z := w) (cv 0 left_mem_uIcc _ hw.start)).tendsto_apply
        (tendsto_const_nhds.prodMk_nhds ht)) tendsto_const_nhds hn
  exact (hw.lives.tendsto_theta (hw.along cv) tendsto_const_nhds ht
    tendsto_const_nhds).eventually (gt_mem_nhds (h.freq w hw h0))

private lemma leg_near (h : GoodBasic p s s.g p.ρ)
    (hs : s.θ < p.ρ) (hw : s.Curvature true)
    (hc : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
      Coord.TendsMetricAt 2 l f s.g (tx t x))
    {q : Z →L[ℝ] V 5}
    (hg : Gain q (fderiv ℝ (b s.g 0) s.z) (Dflow s.g 0 s.z p.P))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 p.ρ))
    {y : ι → Z} (hy : Tendsto y l (𝓝 s.z)) :
    ∀ᶠ i in l,
      Leg p.D q (f i) 0 (y i) p.P (r i) s.R ∧ Winds (f i) (y i) p.P := by
  have ha := h.stays.along hc
  have hz := h.stay.lives
  have ht := hz.tendsto_theta ha tendsto_const_nhds hy tendsto_const_nhds
  have hd := hz.tendsto_Dflow ha tendsto_const_nhds hy tendsto_const_nhds
  have hb : TendsCAt 2 l (fun i => b (f i) 0) (b s.g 0) s.z :=
    ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen
      (tendsCAt_b (hc 0 left_mem_uIcc _ h.stays.start))
  have ge := hg.eventually ((hb.fderiv_right (m := 0) (by decide)).tendsto_apply hy) hd
  have stay : ∀ᶠ i in l, Stays (f i) 0 (y i) p.P (interior p.D) :=
    (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
      (hy.prodMk_nhds tendsto_const_nhds))).eventually
        (h.stay.eventually_stays isOpen_interior ha)
  have w := Winds.eventually (hw.winds rfl) hz ha hy
    (stay.mono fun _ h => h.lives)
  filter_upwards [hr.eventually (lt_mem_nhds h.ρ_pos), freq_near h hc, stay, ge,
      hd.norm.eventually (gt_mem_nhds h.D_lt),
      ht.eventually_lt hr hs, (hr.mul_const _).eventually (gt_mem_nhds h.slow),
      (hr.pow 2).eventually_lt ht h.blow,
      ((hr.pow 3).mul_const _).eventually_lt ht h.jac, w] with
    i pos freq stay gain dlt strong slow blow jac winds
  exact ⟨⟨h.period, pos, h.R_one, freq, stay, fun _ => gain, dlt, strong, slow, blow, jac⟩, winds⟩

/-- Arbitrary cyclic concatenation of sufficiently late windows.
The trajectory has a fixed point after all short returns,
and passes uniform tests on each leg. -/
private lemma loop_near (h : GoodBasic p s s.g p.ρ)
    (hs : s.θ < p.ρ) (hw : s.Curvature true)
    (hc : ∀ t ∈ uIcc 0 p.P, ∀ x ∈ p.D,
      Coord.TendsMetricAt 2 l f s.g (tx t x))
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 p.ρ)) :
    ∃ q : Z →L[ℝ] V 5, ∃ U ∈ l,
      ∀ N : ℕ, 0 < N → ∀ i : ℕ → ι, (∀ m < N, i m ∈ U) →
        ∃ y : ℕ → Z, y N = y 0 ∧ ∀ m < N,
          flow (f (i m)) 0 (y m) p.P = y (m + 1) ∧
          Leg p.D q (f (i m)) 0 (y m) p.P (r (i m)) s.R ∧
          Winds (f (i m)) (y m) p.P := by
  obtain ⟨e, A, B, hA, hB, hd, he⟩ := h.hyperbolic
  obtain ⟨q, hq⟩ := Gain.of_split e hB hd he
  have ht := h.stay.lives.tendsCAt_slice (h.stays.along hc) tendsto_const_nhds tendsto_const_nhds
  let P i z := Leg p.D q (f i) 0 z p.P (r i) s.R ∧ Winds (f i) z p.P
  exact ⟨q, cycle (P := P) e ht h.fixed hA hB hd (leg_near h hs hw
    (fun t ht x hx => (hc t ht x hx).reindex tendsto_fst)
    hq (hr.comp tendsto_fst) tendsto_snd)⟩

end

/-! ## Short windows -/

open Refrain Reprise SmoothBranching.World SmoothBranching.Merger SmoothBranching.Slope SmoothBranching.Emitter Filter Set
open scoped Topology Matrix.Norms.Elementwise ContDiff

private lemma high {r : ℕ} : 3 ≤ (order r : ℕ∞ω) := by
  exact_mod_cast (show 3 ≤ order r by unfold order; omega)

private lemma low {r : ℕ} : 2 ≤ (order r : ℕ∞ω) := by
  exact_mod_cast (show 2 ≤ order r by unfold order; omega)

private lemma small {x : V 3} (hx : x ∈ disk) : rad x < 0.1302 :=
  lt_of_le_of_lt hx (by norm_num [rim])

private lemma disk_lt {x : V 3} (t : ℝ) (hx : x ∈ disk) :
    rad (sp (tx t x)) < 0.1302 := by
  rw [sp_tx]
  exact small hx

private lemma ev_rad {p : V 4} (hp : rad (sp p) < 0.1302) :
    ∀ᶠ q in 𝓝 p, rad (sp q) < 0.1302 :=
  ((continuous_rad.comp continuous_sp).tendsto p).eventually (gt_mem_nhds hp)

private lemma exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [two_mul, Real.exp_add, sq]

-- Passing from all base windows to stride windows

private lemma reindex [Stride] :
    Tendsto (fun k => (k.1, ((k.2 * Stride.reps : ℕ) : ℤ))) shallowI shallow :=
  tendsto_shallower.mpr tendsto_shallower_fst

variable [BaseStation] [Stride]

private def seam (m : ℕ) := m * Stride.T

private lemma stride_index (m : ℕ) :
    (((m * Stride.reps : ℕ) : ℤ) : ℝ) * BaseStation.P = seam m := by
  rw [Int.cast_natCast, Nat.cast_mul, mul_assoc]
  rfl

private lemma seam_step (m : ℕ) : seam (m + 1) = seam m + Stride.T := by
  unfold seam
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

variable [Reprise]

private def size (n m : ℕ) := Real.exp (stamp (c n) (seam m))

private def win (n m : ℕ) := Coord.window (gi n) (seam m) (size n m)

private lemma size_pos (n m : ℕ) : 0 < size n m := Real.exp_pos _

variable [Refrain]

section
variable [Target] {n : ℕ}

private lemma sliced (h : Valid n) (p : V 4) (hp : rad (sp p) < 0.1302) :
    Sliced (gi n p) :=
  (h.sliced_i p hp).smul (Real.exp_pos _)

private lemma size_zero (h : Valid n) : size n 0 = 1 := by
  unfold size seam
  simp [stamp, h.zero]

private lemma size_reps (h : Valid n) : size n (reps n) = Real.exp (-ρ n * T n) := by
  have z : stamp (c n) 0 = 0 := by simp [stamp, h.zero]
  exact congrArg Real.exp (by simpa only [zero_add, z, zero_sub, neg_mul] using! h.step 0)

private lemma win_zero (h : Valid n) : win n 0 = gi n := by
  ext p : 1
  unfold win seam
  simp [size_zero h, Coord.window]

private lemma periodic (h : Valid n) :
    Coord.window (gi n) (T n) (Real.exp (-ρ n * T n)) = gi n := by
  funext p
  simp only [gi, Coord.window, contracting]
  rw [add_comm (tx _ _), h.period_i p, Pi.add_apply, tx_zero, h.step, smul_smul,
    exp_sq, ← Real.exp_neg, ← Real.exp_add]
  rw [mul_sub, neg_mul, mul_neg, neg_neg, add_sub_cancel]

end

section
open SmoothBranching.Extensions
variable [Target] [RepriseOK]

-- Increments and window convergence, as in Merger.Shallow but
-- at the reprise itself.

private lemma increments (t : ℝ) :
    TendsCAt 2 shallowI
      (fun k s => stamp (c k.1) (seam k.2 + s) - stamp (c k.1) (seam k.2))
      (stamp 0) t := by
  have h := ((RepriseOK.tends_c t).of_le low).reindex reindex
  simp only [stride_index] at h
  refine (contDiffAt_id.tendsCAt.neg.add h).congr ?_ (.refl ..)
  filter_upwards with ⟨k, s⟩
  simp only [stamp, id_eq]
  abel

private lemma ratio :
    Tendsto (fun k => size k.1 (k.2 + 1) / size k.1 k.2) shallowI (𝓝 (Real.exp (-Stride.T))) := by
  unfold size
  simpa only [seam_step, Real.exp_sub, stamp, Pi.zero_apply, add_zero] using
    ((increments Stride.T).tendsto_apply tendsto_const_nhds).rexp

private lemma tends_win (p : V 4) (hp : rad (sp p) < 0.1302)
    (hm : Coord.IsMetricAt 2 BaseStation.gi p) :
    Coord.TendsMetricAt 2 shallowI (fun k => win k.1 k.2) BaseStation.gi p := by
  refine ⟨?_, hm, ?_⟩
  · have hi := ((RepriseOK.tends_i p hp).of_le low).reindex reindex
    simp only [stride_index] at hi
    have h : ContDiffAt ℝ 2 (fun q : V 4 => q 0) p := by fun_prop
    have h' := h.tendsCAt.andThen (increments (p 0))
    have he := h'.post (g := fun t => Real.exp (2 * t)) (by fun_prop)
    refine (he.smul hi).congr ?_ (.refl ..)
    filter_upwards with ⟨k, q⟩
    unfold win size
    simp only [Coord.window, gi, contracting]
    rw [smul_smul, exp_sq, Pi.add_apply, tx_zero, mul_sub, Real.exp_sub, div_eq_inv_mul]
  · filter_upwards [tendsto_snd.eventually (ev_rad hp),
      tendsto_fst.eventually (tendsto_shallower_fst.eventually RepriseOK.valid)]
      with ⟨k, q⟩ hq hk
    exact (sliced hk (tx (seam k.2) 0 + q) (by rwa [sp_add, sp_tx, zero_add])).isSymm.smul _

end

/-! ## Red ray of the reprise -/

private def Loop (n : ℕ) (z : Z) : Prop :=
  ∃ q R, Leg disk q (gi n) 0 z (T n) (Real.exp (-ρ n * T n)) R ∧
    flow (gi n) 0 z (T n) = z ∧ Winds (gi n) z (T n)

section
variable [Target] [BaseOK] [Slope.API] [AffAPI] [ContactAPI]

private lemma stitch {n : ℕ} (hn : Valid n) (q : Z →L[ℝ] V 5) (R : ℝ)
    (y : ℕ → Z) (hy : y (reps n) = y 0)
    (h : ∀ m < reps n,
      flow (win n m) 0 (y m) Stride.T = y (m + 1) ∧
      Leg disk q (win n m) 0 (y m) Stride.T (size n (m + 1) / size n m) R ∧
      Winds (win n m) (y m) Stride.T) :
    Loop n (y 0) := by
  have all (m : ℕ) (hm : 1 ≤ m) (hle : m ≤ reps n) :
      Leg disk q (gi n) 0 (y 0) (seam m) (size n m) (R ^ m) ∧
      flow (gi n) 0 (y 0) (seam m) = y m := by
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨f, g, -⟩ := h 0 hle
      rw [win_zero hn] at f g
      rw [size_zero hn, div_one] at g
      rw [pow_one, show seam 1 = Stride.T by unfold seam; simp]
      exact ⟨g, f⟩
    | succ m _ ih =>
      obtain ⟨leg, he⟩ := ih (Nat.le_of_succ_le hle)
      obtain ⟨f, g, -⟩ := h m hle
      have hne := (size_pos n m).ne'
      have g' := Leg.of_window g hne
      unfold win at f
      rw [flow_window hne] at f
      rw [add_zero, ← seam_step, ← he] at g' f
      have total := leg.trans g'
      rw [mul_div_cancel₀ _ hne, ← pow_succ] at total
      exact ⟨total, (leg.stay.lives.flow_flow total.stay.lives).symm.trans f⟩

  obtain ⟨g, f⟩ := all (reps n) (Refrain.pos n) le_rfl
  have hw := (h 0 (Refrain.pos n)).2.2
  rw [win_zero hn] at hw
  rw [size_reps hn] at g
  exact ⟨_, _, g, f.trans hy, hw.mono (stride_le n)⟩

private lemma loops [Stage] [RepriseOK] [CompactAPI] :
    ∀ᶠ n in atTop, ∃ z, Loop n z := by
  obtain ⟨p, s, hd, ht, hg, h, hs, hw⟩ := Stage.base
  have hc (t) (ht : t ∈ uIcc 0 p.P) (x) (hx : x ∈ p.D) :
      Coord.TendsMetricAt 2 shallowI (fun k => win k.1 k.2) s.g (tx t x) := by
    have hm := (h.conv t ht x hx).metric
    rw [hg] at hm ⊢
    exact tends_win _ (disk_lt t (hd ▸ hx)) hm
  have hr := ratio
  rw [← ht] at hr
  obtain ⟨q, U, hU, H⟩ := loop_near h hs hw hc hr
  filter_upwards [eventually_shallower.mp (show ∀ᶠ k in shallowI, k ∈ U from hU),
      RepriseOK.valid] with n hn hv
  obtain ⟨y, hy, hy'⟩ := H (reps n) (Refrain.pos n) (fun m => (n, m)) (fun m _ => hn m)
  rw [hd, ht] at hy'
  exact ⟨_, stitch hv q s.R y hy hy'⟩

end

/-! ## Issuing the badge -/

private def choice (n : ℕ) : Z := Classical.epsilon (Loop n)

/-- The common pre-probe badge: pick any successful loop for each index
(when available). Depends only on the reprise data and period choices. -/
@[instance_reducible] public def badge : Badge where
  x n := (choice n).1
  decay n := -(Real.log (theta (gi n) 0 (choice n) (T n)) / T n)

attribute [local instance] badge

private lemma ratio_scale (n : ℕ) (b : ℝ) :
    Tendsto (fun k : ℕ =>
      scale n b (↑(k + 1) * T n) / scale n b (k * T n))
      atTop (𝓝 (Real.exp (-ρ n * T n))) := by
  refine tendsto_const_nhds.congr' (.of_forall fun k => ?_)
  simp only [scale, Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_add, Real.exp_add]
  rw [← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne')]

variable [Target] [Run] [IField] [EField] [BaseOK] {n : ℕ} {b : ℝ}

private lemma conv (hv : Valid n) (ht : Track n b)
    (hs : ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
      Sliced (IField.phys n p))
    (p : V 4) (hp : rad (sp p) < 0.1302) :
    Coord.TendsMetricAt 3 atTop
      (fun k : ℕ => Coord.window (IField.phys n) (k * T n) (scale n b (k * T n)))
      (gi n) p := by
  have h := (ht.window_i p hp).of_le high
  refine ⟨h, ⟨h.contDiffAt, ?_, (sliced hv p hp).det_ne⟩, ?_⟩
  · filter_upwards [ev_rad hp] with q hq using (sliced hv q hq).isSymm
  · have em : Tendsto (fun z : ℕ × V 4 => z.1 * T n + z.2 0) (atTop ×ˢ 𝓝 p) atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_mul_const (T_pos n)).comp tendsto_fst).atTop_add
        (((continuous_apply _).tendsto p).comp tendsto_snd)
    filter_upwards [em.eventually (eventually_gt_atTop (-IField.margin)),
        tendsto_snd.eventually (ev_rad hp)]
      with ⟨k, q⟩ ht hq
    exact (hs (tx (k * T n) 0 + q) ht
      (by rwa [sp_add, sp_tx, zero_add])).isSymm.smul _

public theorem issued [Stage] [RepriseOK] [TracksReprise] [IShallow]
    [Slope.API] [AffAPI] [CompactAPI] [ContactAPI] :
    Issued where
  spec := by
    filter_upwards [loops, RepriseOK.valid, TracksReprise.often, IShallow.smooth]
      with n hn hv ht hs
    obtain ⟨b, ht⟩ := ht
    obtain ⟨q, R, h, hf, hw⟩ : Loop n (choice n) := Classical.epsilon_spec hn
    let s : Station (Badge.profile n) :=
      ⟨gi n, fun k => scale n b (k * T n), choice n, R⟩
    have closed := Leg.closed s h (periodic hv) hf
    have tends := conv hv ht (fun p h0 hp => (hs p h0 hp).2)
    obtain ⟨r, hr, fast⟩ := ht.rate_i
    exact ⟨s, {
      strong := h.strong
      curvature := curvature s hw
      scale_exact := ⟨Real.exp b, Real.exp_pos _, fun _ => rfl⟩
      periodic := fun x =>
        (inv_smul_eq_iff₀ (pow_ne_zero _ h.pos.ne')).mp (congrFun (periodic hv) x)
      sliced := fun x hx => sliced hv x (small hx)
      high := fun x hx => tends x (small hx)
      fast := ⟨r, hr, fun x hx => (fast x (small hx)).of_le high⟩
      compact := isCompact_disk
      period := T_pos n
      scale := fun _ => scale_pos ..
      ρ_pos := h.pos
      ratio := ratio_scale n b
      conv := fun t _ _ hx => (tends _ (disk_lt t hx)).of_le (by decide)
      temporal := fun t _ x hx => (sliced hv _ (disk_lt t hx)).spacelikeTime
      freq := h.freq
      stay := h.stay
      pos := rfl
      fixed := hf
      null := closed.1
      hyperbolic := closed.2
      R_one := h.R_one
      D_lt := h.D_lt
      slow := h.slow
      d_eq := (neg_neg _).symm
      blow := h.blow
      jac := h.jac }⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Emit.badge BlackHoleFormation.Core.Emit.issued
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
