module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
import Mathlib.Analysis.Calculus.SmoothSeries
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# Listening to an infinite tape

Smooth convergence up to the tip through the budgeted order and
much higher off the tip; classical and algebraic properties of
playback. See Hc4, V.F2.

* Each page has the pointwise derivative bounds from Flash. Strip
  out tape size and growth up to the observation time; we can also pay
  for derivatives with an inverse power of distance to tip, if we're
  working away from the tip. With the parameter margins, the bounds
  leave a summable exponential majorant in delay (deck). Use this
  with a local smooth M-test. The actual emitter is periodized;
  we use it locally where the images of the cutoff around other tips
  are absent.
* Consequently the sum has the same flat jet to order k at the tip
  as all the terms. This persists when differentiating in the inputs
  (of course then budget k+1).
* Early pages vanish: they would need to read within the hole of the
  transverse annulus. For short tape, late pages would read much
  too far out even along the axis, except very near the tip. These
  support arguments give local finiteness in some cases.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

namespace Build
open scoped SmoothBranching.Ultra.UPar

/-! Smooth M-test, local version for our extended total. -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Termwise differentiation of a series. -/
structure Tracks (k : ℕ) (f : ℤ → E → F) (g : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ k g x
  value : HasSum (fun i => f i x) (g x)
  fd : 1 ≤ k → HasSum (fun i => fderiv ℝ (f i) x) (fderiv ℝ g x)
  jet (j) : j ≤ k → HasSum (fun i => iteratedFDeriv ℝ j (f i) x) (iteratedFDeriv ℝ j g x)

variable [CompleteSpace F]

lemma tracks {f : ℤ → E → F} {g : E → F}
    {s : Set E} (hs : IsOpen s) (hp : IsPreconnected s)
    (hf : ∀ i, ContDiffOn ℝ k (f i) s)
    {u : ℤ → ℝ} (hu : Summable u)
    (hb : ∀ j ≤ k, ∀ i x, x ∈ s → ‖iteratedFDeriv ℝ j (f i) x‖ ≤ u i)
    (hg : ∀ x, x ∈ s → g x = Total fun i => f i x) :
    ∀ x ∈ s, Tracks k f g x := by
  induction k generalizing F
  all_goals
    have raw i x (hx : x ∈ s) : ‖f i x‖ ≤ u i := by simpa using hb 0 (Nat.zero_le _) i x hx
    have sm x hx := hu.of_norm_bounded (fun i => raw i x hx)
    have he : EqOn g (fun x => ∑' i, f i x) s := fun x hx =>
      (hg _ hx).trans (Total_eq (sm x hx))
    have val x (hx : x ∈ s) : HasSum (fun i => f i x) (g x) := by rw [he hx]; exact (sm x hx).hasSum
    have z x (hx : x ∈ s) :
        HasSum (fun i => iteratedFDeriv ℝ 0 (f i) x) (iteratedFDeriv ℝ 0 g x) := by
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (val x hx).map _ (continuousMultilinearCurryFin0 ℝ E F).symm.continuous
  case zero =>
    have h := (contDiffOn_zero (𝕜 := ℝ)).mpr ((continuousOn_tsum (fun i => (hf i).continuousOn) hu raw).congr he)
    intro x hx
    refine ⟨h.contDiffAt (hs.mem_nhds hx), val x hx, by simp, ?_⟩
    rintro _ (_|_)
    exact z _ hx
  case succ k ih _ _ _ =>
    have infd i := (contDiffOn_succ_iff_fderiv_of_isOpen hs).mp
      (show ContDiffOn ℝ (k + 1) (f i) s by exact_mod_cast hf i)
    have da i x (hx : x ∈ s) := ((infd i).1.differentiableAt (hs.mem_nhds hx)).hasFDerivAt
    have db i x (hx : x ∈ s) : ‖fderiv ℝ (f i) x‖ ≤ u i := by simpa using hb 1 (by omega) i x hx
    have dg x (hx : x ∈ s) :=
      (hasFDerivAt_tsum_of_isPreconnected hu hs hp da db hx (sm x hx) hx).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (hs.mem_nhds hx))
    have ht := ih (g := fderiv ℝ g) (fun i => (infd i).2.2) (by
      intro j hj i x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hb _ (by omega) i x hx) (by
      intro x hx
      have su : Summable (fun i => fderiv ℝ (f i) x) := hu.of_norm_bounded (fun i => db i x hx)
      have eq := Total_eq su
      exact (dg x hx).fderiv.trans eq.symm)
    have hc : ContDiffOn ℝ (k + 1 : ℕ) g s := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      exact ⟨fun x hx => (dg x hx).differentiableAt.differentiableWithinAt, by simp,
        fun x hx => (ht x hx).cd.contDiffWithinAt⟩
    intro x hx
    refine ⟨hc.contDiffAt (hs.mem_nhds hx), val x hx, fun _ => (ht x hx).value, ?_⟩
    rintro (_|j) hj
    · exact z x hx
    · simp only [iteratedFDeriv_succ_eq_comp_right]
      exact ((ht x hx).jet j (by omega)).map _
        (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.continuous

end

variable {θ : Turf} {k : ℕ} {P η cut R c : ℝ} {p : ℤ → Page}

private lemma Sbig (hθ : θ.Valid) : 100 ≤ (θ.S : ℝ) := by upar at hθ.tower

/-! Exponential envelope for the estimates and the tails. -/

def deck (θ : Turf) (P t : ℝ) (j : ℤ) :=
  Real.exp (-(θ.S : ℝ)⁻¹ * |j * P - t|)

lemma deck_pos (θ) (P t j) : 0 < deck θ P t j := Real.exp_pos _

lemma deck_shift {t u A : ℝ} (h : |t - u| ≤ A) (j) :
    deck θ P t j ≤ Real.exp ((θ.S : ℝ)⁻¹ * A) * deck θ P u j := by
  rw [deck, deck, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, ← mul_sub,
    neg_mul, ← mul_neg, neg_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub_abs_le_abs_sub _ _).trans (by simpa using h)

lemma deck_cap (hθ : θ.Valid) (hP : 0 < P) :
    ∃ C, ∀ t, Summable (deck θ P t) ∧ ∑' j, deck θ P t j ≤ C := by
  have hs := Sbig hθ
  have d0 : Summable (deck θ P 0) := by
    simp [summable_int_iff_summable_nat_and_neg, deck, abs_mul, abs_of_pos hP,
      mul_comm _ P, ← mul_assoc]
    simpa using Real.summable_exp_nat_mul_of_ge
      (show -(P * (θ.S : ℝ)⁻¹) < 0 from neg_neg_of_pos (by positivity)) (fun _ => le_rfl)
  let B := Real.exp ((θ.S : ℝ)⁻¹ * P)
  refine ⟨B * ∑' j, deck θ P 0 j, fun t => ?_⟩
  let k := ⌊t / P⌋
  let e := Equiv.subRight k
  have hk : |t - k * P| ≤ P := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hP).mp (Int.floor_le _)))]
    linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]
  have hb j : deck θ P t j ≤ B * deck θ P 0 (e j) := by
    simpa [deck, e, sub_mul, B] using deck_shift (θ := θ) (P := P) hk j
  have hd := (e.hasSum_iff.mpr d0.hasSum).mul_left B
  have sm := hd.summable.of_nonneg_of_le (fun j => (deck_pos θ P t j).le) hb
  exact ⟨sm, hasSum_le hb sm.hasSum hd⟩

lemma summable_deck (hθ : θ.Valid) (hP : 0 < P) (t : ℝ) :
    Summable (deck θ P t) := ((deck_cap hθ hP).choose_spec t).1

/-- Summability margin, optionally paying a power of distance to tip. -/
structure Reserve (θ : Turf) (k q : ℕ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η ≤ 0.001
  enough : k + η * θ.S ≤ θ.S - 6 + q * (0.999 * θ.α)
  kcap : k ≤ θ.S ^ 2
  qcap : q ≤ θ.S ^ 3

lemma reserve (hk : Reach θ k η) : Reserve θ k 0 η := by
  refine ⟨hk.nonneg, hk.small, by simpa using hk.enough, ?_, Nat.zero_le _⟩
  apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have en := hk.nonneg
  have : (k : ℝ) ≤ θ.S := by linarith [hk.enough, show 0 ≤ η * θ.S by positivity]
  exact_mod_cast this

lemma off_reserve (hθ : θ.Valid) (hn : 0 ≤ η) (he : η ≤ 0.001) :
    Reserve θ (θ.S ^ 2) (θ.S ^ 3) η := by
  refine ⟨hn, he, ?_, le_rfl, le_rfl⟩
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)))
  unfold Turf.α
  upar at hθ.tower

variable {q : ℕ}

private theorem rate_window (hθ : θ.Valid) (hk : Reserve θ k q η)
    {r : Rates} (hr : Bright θ r) {i : ℕ} (hi : i ≤ k) :
    let Q := q * (0.999 * θ.α);
    -((i + 0.01 - r.m - Q) * r.κ) ∈ Set.Icc (η + (θ.S : ℝ)⁻¹) (θ.S + Q) := by
  intro Q
  have hS := Sbig hθ
  have hκ := hr.valid.κ_pos
  have h0 : η * (θ.S : ℝ) + 1 ≤ -(i + 0.01 - r.m - Q) := by
    unfold Q
    linarith only [hk.enough, hr.m_bounds.1, show (i : ℝ) ≤ k by exact_mod_cast hi]
  have hκ' : (θ.S : ℝ)⁻¹ ≤ r.κ := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by rw [mul_comm]; exact hr.κ_lower)
  rw [← neg_mul]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right h0 hκ.le)
    rw [add_mul, mul_assoc, one_mul]
    exact add_le_add (le_mul_of_one_le_right hk.nonneg hr.κ_lower) hκ'
  · have h : -(i + 0.01 - r.m - Q) ≤ (θ.S : ℝ) + Q := by linarith only [hr.m_bounds.2, Nat.cast_nonneg (α := ℝ) i]
    have hn := hk.nonneg
    have hu : r.κ ≤ 1 := by
      rw [← one_le_inv₀ hκ]
      linarith only [hr.κ_bounds_inv.1, hS]
    exact (mul_le_of_le_one_right ((show 0 ≤ η * θ.S + 1 by positivity).trans h0) hu).trans h

lemma deck_exponent (hn : 0 ≤ η) (j : ℤ)
    {a κ t A M : ℝ} (hd : A ≤ j * P - t)
    (h : -(a * κ) ∈ Set.Icc (η + (θ.S : ℝ)⁻¹) M) :
    Real.exp (a * ((j * P - t) * κ)) * Real.exp (η * |j * P|) ≤
      Real.exp (M * (2 * |A|)) * Real.exp (η * |t|) * deck θ P t j := by
  rw [deck, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set o := (j : ℝ) * P
  have h1 := mul_le_mul_of_nonneg_right h.1 (abs_nonneg (o - t))
  have h2 := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub o t) hn
  have hm : 0 ≤ M := le_trans (by positivity) (h.1.trans h.2)
  have hc : |o - t| - (o - t) ≤ 2 * |A| := by
    rw [sub_le_iff_le_add, abs_le]
    constructor <;> linarith only [hd, neg_le_abs A, abs_nonneg A]
  have h3 := mul_le_mul h.2 hc (sub_nonneg.mpr (le_abs_self _)) hm
  linear_combination h1 + h2 + h3

lemma order_cap (hθ : θ.Valid) (hk : Reserve θ k q η) :
    k + q + 2 * width θ + θ.L ≤ θ.S ^ 4 := by
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hk.kcap hk.qcap) _) _)
  unfold width N
  upar at hθ.tower

lemma majorant [TransportAPI] (hθ : θ.Valid) (hc : 0 < cut) (P : ℝ) (hR : 0 < R)
    {H : Set (View θ)} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
    (hk : Reserve θ k q η)
    {b : ℝ} (hb : 0 < b) :
    ∃ C, 0 ≤ C ∧ ∀ z : Sample θ, z.2 ∈ H → b ≤ ‖z.xpos‖ ^ q →
      ∀ p c, Cusp.tape θ P η R p c → ∀ j : ℤ,
      jnorm k (flash θ cut (j * P) (p j)) z ≤
        C * Real.exp (η * |z.1 0|) * c * deck θ P (z.1 0) j := by
  obtain ⟨A, hA⟩ := early_flash hθ hc hR
  obtain ⟨C, hC, h⟩ := weighted_flash hθ hc hR hK hf (order_cap hθ hk)
  let M := θ.S + q * (0.999 * θ.α)
  let D := Real.exp (M * (2 * |A|))
  have hd : 0 < D := Real.exp_pos _
  refine ⟨b⁻¹ * (C * D), by positivity, fun z hz hw p c hp j => ?_⟩
  have ht := hf _ hz
  have hn := (tape_valid ..).nonneg hp
  have hin := (hp j).1
  rcases lt_or_ge (j * P - z.1 0) A with hlt|hlt
  · rw [jnorm_congr (hA _ hin (j * P) z hlt ht)]
    have := deck_pos θ P (z.1 0) j
    exact le_trans (jnorm_le_iff.mpr fun _ _ => by simp : jnorm _ _ _ ≤ 0) (by positivity)
  simp only [mul_assoc]
  rw [le_inv_mul_iff₀ hb]
  apply le_trans (mul_le_mul_of_nonneg_right hw (jnorm_nonneg ..))
  apply le_trans (h z hz (j * P) _ hin k le_rfl)
  apply mul_le_mul_of_nonneg_left _ hC
  apply le_trans (mul_le_mul_of_nonneg_left (hp j).2 (Real.exp_pos _).le)
  rw [mul_left_comm, mul_left_comm (Real.exp (η * |z.1 0|)) c, mul_left_comm D c, ← mul_assoc D]
  exact mul_le_mul_of_nonneg_left
    (deck_exponent hk.nonneg j hlt (rate_window hθ hk ht.bright le_rfl)) hn

/-! Local and periodic descriptions agree on good views. -/

variable {z : Sample θ}

def Central (z : Sample θ) : Prop := ‖sp z.1‖ < 0.7

lemma central (hx: ‖sp z.1‖ ≤ 0.6) : Central z :=
  hx.trans_lt (by norm_num)

lemma Central.eventually (h : Central z) : ∀ᶠ y in 𝓝 z, Central y :=
  (continuous_sp.comp continuous_fst).norm.continuousAt.eventually (gt_mem_nhds h)

lemma foldPos_central (z : Sample θ) : Central (foldPos z) := by
  unfold Central foldPos
  simp only [sp_tx]
  exact (PDE.norm_reduce_le _).trans_lt (by norm_num)

lemma exists_foldPos (z : Sample θ) : ∃ n, foldPos z = z + (PDE.latt4 n, 0) := by
  obtain ⟨n, h⟩ := PDE.exists_reduce4 z.1
  exact ⟨n, Prod.ext h (add_zero z.2).symm⟩

private lemma wall {x : V 3} (hx : ‖x‖ < 0.7) (hn : PDE.reduce x ≠ x) :
    0.12 ≤ ‖PDE.reduce x‖ := by
  by_contra! h
  obtain ⟨n, he⟩ := PDE.exists_reduce x
  have h1 : ‖PDE.latt n‖ < 1 := by
    rw [show PDE.latt n = PDE.reduce x - x from by rw [he]; abel]
    exact (norm_sub_le ..).trans_lt (by linarith)
  have e : n = 0 := by
    funext i
    have a : |(n i : ℝ)| < 1 := (norm_le_pi_norm (PDE.latt n) i).trans_lt h1
    have : |n i| < 1 := by exact_mod_cast a
    change n i = 0
    rw [abs_lt] at this
    omega
  simp [he, e, PDE.latt_zero] at hn

private lemma out {w : View θ} (hw : w.Well cut) {x}
    (hx : x ∉ w.frame.X '' Metric.closedBall 0 cut) :
    cut < ‖w.frame.inv x‖ := by
  by_contra! h
  exact hx ⟨_, by simpa using h, hw.ok.X_inv _⟩

private lemma wall_zero (hw : z.2.Well cut) (hx : 0.12 ≤ ‖sp z.1‖) (o) (f : Page) :
    flash θ cut o f z = 0 :=
  (far_flash hw.pos o f hw.ok (out hw (fun h =>
    (show ‖sp z.1‖ < 0.12 by simpa using hw.small h).not_ge hx))).self_of_nhds

lemma flash_foldPos (hw : z.2.Well cut) (hz : Central z) (o) (f : Page) :
    flash θ cut o f (foldPos z) = flash θ cut o f z := by
  by_cases hn : PDE.reduce (sp z.1) = sp z.1
  · simp [foldPos, hn]
  have h := wall hz hn
  rw [wall_zero (z := foldPos z) hw (by simpa [foldPos] using h),
    wall_zero hw (h.trans (PDE.norm_reduce_le_norm _))]

variable [Engine] [Mixing]

lemma emit_total (hp : Fed θ P p) (hw : z.2.Well cut) (hz : Central z) :
    emit θ cut P p z = Total (fun j : ℤ => flash θ cut (j * P) (p j) z) := by
  rw [emit_eq]
  simp only [mix, LinearMap.coe_mk, AddHom.coe_mk, clip_eq hp, flash_foldPos hw hz]

lemma emit_wall (hw : z.2.Well cut) (hz : Central z) (hx : cut < ‖z.xpos‖) (P p) :
    emit θ cut P p =ᶠ[𝓝 z] 0 := by
  rw [← emit_clip]
  filter_upwards [hz.eventually, continuousAt_snd.eventually hw.eventually,
    (Sample.cd_xpos hw.ok).continuousAt.norm.eventually (lt_mem_nhds hx)] with y hy hw hd
  rw [emit_total (clip_fed _) hw hy]
  simp_rw [fun o f => (far_flash hw.pos o f hw.ok hd).self_of_nhds]
  exact map_zero Total

lemma emit_periodic (θ) (cut P p) (n) :
    Function.Periodic (emit θ cut P p) (PDE.latt4 n, 0) := by
  rw [emit_eq]
  intro z
  simp [mix, foldPos, PDE.sp_add_latt4]

lemma emit_foldPos (cut P p) (z : Sample θ) :
    emit θ cut P p (foldPos z) = emit θ cut P p z := by
  obtain ⟨n, h⟩ := exists_foldPos z
  rw [h, emit_periodic]

lemma cd_of_foldPos {m : ℕ∞ω} (h : ContDiffAt ℝ m (emit θ cut P p) (foldPos z)) :
    ContDiffAt ℝ m (emit θ cut P p) z := by
  obtain ⟨n, e⟩ := exists_foldPos z
  rw [e] at h
  have hh := h.comp z (contDiffAt_id.add contDiffAt_const)
  rw [← funext (emit_periodic _ _ _ _ n)]
  exact hh

lemma jet_foldPos (cut P p k) (z : Sample θ) :
    iteratedFDeriv ℝ k (emit θ cut P p) (foldPos z) =
    iteratedFDeriv ℝ k (emit θ cut P p) z := by
  obtain ⟨n, h⟩ := exists_foldPos z
  rw [h, ← iteratedFDeriv_comp_add_right, funext (emit_periodic _ _ _ _ n)]

lemma fd_periodic (θ) (cut P p) (n) :
    Function.Periodic (fderiv ℝ (emit θ cut P p)) (PDE.latt4 n, 0) := by
  intro z
  rw [← fderiv_comp_add_right, funext (emit_periodic _ _ _ _ n)]

/-! Smooth playback. -/

variable [TransportAPI]

def series (θ) (cut P) (p : ℤ → Page) (j : ℤ) :=
  flash θ cut (j * P) (p j)

lemma emitter (hθ : θ.Valid) (hP : 0 < P) (hw : z.2.Well cut) (hz : Central z)
    (hR : 0 < R) (hp : Cusp.tape θ P η R p c) (hk : Reserve θ k q η)
    (hx : 0 < ‖z.xpos‖ ^ q) :
    Tracks k (series θ cut P p) (emit θ cut P p) z := by
  obtain ⟨K, hK, hn, hsub⟩ := exists_compact_subset (isOpen_iff_mem_nhds.mpr
    (fun w (h : w ∈ {w : View θ| w.Well cut}) => View.Well.eventually h)) hw
  obtain ⟨b, hb, hx'⟩ := exists_between hx
  let t := z.1 0
  have hT : Continuous (fun y : Sample θ => y.1 0) := (continuous_apply 0).comp continuous_fst
  have ev : ∀ᶠ y in 𝓝 z, y.2 ∈ K ∧ Central y ∧ b ≤ ‖y.xpos‖ ^ q ∧ |y.1 0 - t| ≤ 1 := by
    filter_upwards [continuousAt_snd (mem_interior_iff_mem_nhds.mp hn), hz.eventually,
      ((Sample.cd_xpos hw.ok).continuousAt.norm.pow q).eventually (le_mem_nhds hx'),
      hT.continuousAt (Metric.closedBall_mem_nhds t zero_lt_one)]
    exact fun y a b d e => ⟨a, b, d, e⟩
  obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff_ball.mp ev
  have hf w (ha : w ∈ K) : w.Fine := (show w.Well cut from hsub ha).toFine
  obtain ⟨C, hC, bound⟩ := majorant hθ hw.pos P hR hK hf hk hb
  refine tracks Metric.isOpen_ball (convex_ball z r).isPreconnected ?_
    (((summable_deck hθ hP t).mul_left (Real.exp ((θ.S : ℝ)⁻¹ * 1))).mul_left
      (C * Real.exp (η * (1 + |t|)) * c)) ?_ ?_ z (Metric.mem_ball_self hr)
  · intro j y hy
    exact ((cd_flash hθ _ _ _ (hf _ (hU y hy).1)).of_le (le_smooth _)).contDiffWithinAt
  · intro i hi j y hy
    obtain ⟨a, _, d, e⟩ := hU y hy
    apply le_trans (iteratedFDeriv_le_jnorm hi)
    apply le_trans (bound y a d _ _ hp j)
    have hc := (tape_valid ..).nonneg hp
    refine mul_le_mul ?_ (deck_shift e j) (deck_pos ..).le (by positivity)
    have := hk.nonneg
    gcongr
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans e)
  · intro y hy
    exact emit_total (fed hp hR hk.small) (hsub (hU y hy).1) (hU y hy).2.1

lemma emit_tracks (hθ : θ.Valid) (hP : 0 < P) (hw : z.2.Well cut) (hz : Central z)
    (hp : Fed θ P p) (hk : Plays θ P k p) :
    Tracks k (series θ cut P p) (emit θ cut P p) z := by
  rcases hk with hk | ⟨η, hk, _, hR, _, ht⟩
  · obtain ⟨_, hR, _, ht⟩ := hp
    exact emitter hθ hP hw hz hR ht (reserve hk) (by simp)
  · exact emitter hθ hP hw hz hR ht (reserve hk) (by simp)

omit [Engine] [Mixing] [TransportAPI] in
lemma clip_plays (hk : Plays θ P k p) : Plays θ P k (clip θ P p) := by
  rcases hk with hk | ⟨η, hk, _, hR, _, ht⟩
  · exact .inl hk
  · rw [clip_eq (fed ht hR hk.small)]
    exact plays ht hR hk

lemma emit_cd (hθ : θ.Valid) (hP : 0 < P) (hk : Plays θ P k p) (hw : z.2.Well cut) :
    ContDiffAt ℝ k (emit θ cut P p) z := by
  rw [← emit_clip]
  exact cd_of_foldPos (emit_tracks (z := foldPos z) hθ hP hw (foldPos_central z) (clip_fed p) (clip_plays hk)).cd

theorem sounds (hθ : θ.Valid) : Sounds θ cut where
  series hP _ hp z hw := by
    rw [← emit_foldPos]
    exact (emit_tracks (z := foldPos z) hθ hP hw (foldPos_central z) hp (plays_three hθ _ _)).value
  diff hP p z hw := (emit_cd hθ hP (plays_three hθ _ _) hw).differentiableAt (by decide)

variable {H : Set (View θ)}

lemma emit_bound (hθ : θ.Valid) (hP : 0 < P) (hR : 0 < R)
    (hK : IsCompact H) (hw : ∀ w ∈ H, w.Well cut)
    (hk : Reserve θ k q η) {b : ℝ} (hb : 0 < b) :
    ∃ C, ∀ z : Sample θ, z.2 ∈ H → Central z → b ≤ ‖z.xpos‖ ^ q →
      ∀ p c, Cusp.tape θ P η R p c →
        ContDiffAt ℝ k (emit θ cut P p) z ∧
        jnorm k (emit θ cut P p) z ≤ C * Real.exp (η * |z.1 0|) * c := by
  by_cases hc: 0 < cut
  swap
  · exact ⟨0, fun _ h => (hc (hw _ h).pos).elim⟩
  obtain ⟨D, hd⟩ := deck_cap hθ hP
  obtain ⟨C, hC, h⟩ := majorant hθ hc P hR hK (fun w hx => (hw w hx).toFine) hk hb
  refine ⟨D * C, fun z hz ha hx p c ht => ?_⟩
  have cap := hd (z.1 0)
  have hn := (tape_valid ..).nonneg ht
  have ht' := emitter hθ hP (hw _ hz) ha hR ht hk (hb.trans_le hx)
  refine ⟨ht'.cd, jnorm_le_iff.mpr (fun j hj => ?_)⟩
  rw [mul_assoc D, mul_assoc D, mul_comm D]
  apply le_trans _ (mul_le_mul_of_nonneg_left cap.2 (by positivity))
  exact (ht'.jet j hj).norm_le_of_bounded (cap.1.hasSum.mul_left _)
    (fun l => (iteratedFDeriv_le_jnorm hj).trans (h z hz hx p c ht l))

omit [Engine] [Mixing] [TransportAPI] in
lemma off_axis (hK : IsCompact H) {δ : ℝ} (hd : 0 < δ) :
    ∃ b>0, ∀ w ∈ H, w.frame.OK → ∀ x, δ ≤ dist x (w.frame.X 0) →
      b ≤ ‖w.frame.inv x‖ := by
  let d (p : View θ × V 3) := dist (p.1.frame.X p.2) (p.1.frame.X 0)
  have h : Continuous d := continuous_iff_continuousAt.mpr fun _ =>
    (Slot.cd_X (k := ∞) contDiffAt_fst.snd.fst.fst contDiffAt_snd).continuousAt.dist
      (Slot.cd_X (k := ∞) contDiffAt_fst.snd.fst.fst contDiffAt_const).continuousAt
  have he : H ×ˢ {0} ⊆ {p | d p < δ} := by rintro ⟨w, x⟩ ⟨_, rfl: x = 0⟩; simpa [d]
  obtain ⟨u, v, _, ov, hu, hv, hsub⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_lt h continuous_const) he
  obtain ⟨b, hb, bb⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hv (mem_singleton 0)))
  refine ⟨b, hb, fun w hw ho x hx => ?_⟩
  by_contra! hlt
  have a : d (w, w.frame.inv x) < δ := hsub ⟨hu hw, bb (by simpa using hlt)⟩
  simp [d, ho.X_inv, hx.not_gt] at a

lemma emit_eqJet (hθ : θ.Valid) (hP : 0 < P) (hk : Plays θ P k p) (hw : z.2.Well cut)
    (hx : sp z.1 = z.2.frame.X 0) :
    EqJet k (emit θ cut P p) 0 z := by
  have hz : Central z := by
    have h := hw.small (Set.mem_image_of_mem _ (Metric.mem_closedBall_self hw.pos.le))
    simp only [Metric.mem_ball, dist_zero_right] at h
    exact (hx.symm ▸ h).trans (by norm_num)
  have hp := clip_fed (θ := θ) (P := P) p
  have ht := emit_tracks hθ hP hw hz hp (clip_plays hk)
  obtain ⟨R, hR, _, hc⟩ := hp
  have vanish j : series θ cut P (clip θ P p) j =ᶠ[𝓝 z] 0 := by
    apply vanish_flash hθ _ _ hw.ok
    simp only [Sample.readout, Sample.xpos, hx, hw.ok.inv_X, mul_zero]
    intro he
    have a := ((hc j).1.tsupp he).1
    exact (inv_pos.mpr hR).not_ge (by simpa using a)
  rw [← emit_clip]
  refine ⟨ht.cd, contDiffAt_const, fun i hi => (ht.jet i hi).unique ?_⟩
  simp_rw [fun j => ((vanish j).iteratedFDeriv ℝ i).self_of_nhds]
  simp

/-! Local finiteness off axis (short tape) and with a last page. -/

section
omit [Engine] [Mixing] [TransportAPI]

lemma weak_dilate (hθ : θ.Valid) {δ} (hd : 0 < δ) :
    ∃ A : ℝ, ∀ r, Bright θ r → ∀ d>A, ‖r.dil (-d)‖ < δ := by
  have ha : 0 < 0.999 * θ.α := by unfold Turf.α; positivity
  have hS : 0 < (θ.S : ℝ) := by upar at hθ.tower
  refine ⟨max 0 (- (Real.log δ / (0.999 * θ.α)) * θ.S), fun r hr d ht => ?_⟩
  have h0 := (le_max_left ..).trans_lt ht
  apply lt_of_le_of_lt (hr.slow (neg_nonpos.mpr h0.le))
  rw [← Real.lt_log_iff_exp_lt hd, ← lt_div_iff₀' ha]
  apply lt_of_le_of_lt (b := -d / θ.S)
  · rw [le_div_iff₀ hS, mul_assoc, mul_comm r.κ]
    simpa using mul_le_mul_of_nonpos_left hr.κ_lower (neg_nonpos.mpr h0.le)
  · rw [div_lt_iff₀ hS, neg_lt, ← neg_mul]
    exact (le_max_right ..).trans_lt ht

open Sample

lemma late_flash (hθ : θ.Valid) (cut : ℝ) (hR : 0 < R) {δ} (hd : 0 < δ) :
    ∃ A : ℝ, ∀ p : Page, tsupport p ⊆ Page.box R → ∀ o (z : Sample θ),
      A < delay o z → δ ≤ ‖z.xpos‖ → z.2.Fine → flash θ cut o p =ᶠ[𝓝 z] 0 := by
  obtain ⟨A, hA⟩ := weak_dilate hθ (div_pos hd hR)
  refine ⟨A, fun p hp o z ht hx hw => vanish_flash hθ _ _ hw.ok (fun hg => ?_)⟩
  have he : z.xpos = z.2.r.dil (-(delay o z)) * readout o z := by
    rw [readout, ← mul_assoc, ← Rates.dil_add, neg_add_cancel, Rates.dil_zero, one_mul]
  rw [he] at hx
  exact (lt_div_iff₀ hR).mp (hA _ hw.bright _ ht) |>.not_ge
    ((hx.trans (norm_mul_le ..)).trans (mul_le_mul_of_nonneg_left
      (Page.norm_le_of_mem_box (hp hg)) (norm_nonneg _)))

lemma finiteness (hθ : θ.Valid) (hP : 0 < P) (hp : Fed θ P p) (hw : z.2.Well cut)
    (h: (∀ᶠ j in atTop, p j = 0) ∨ ShortTape p ∧ sp z.1 ≠ z.2.frame.X 0) :
    ∃ U ∈ 𝓝 z, ∀ᶠ j in cofinite, EqOn (series θ cut P p j) 0 U := by
  let V := {y : Sample θ | y.2.Fine ∧ |y.1 0 - z.1 0| ≤ 1}
  have hT : ContinuousAt (fun y : Sample θ => y.1 0) z := ((continuous_apply 0).comp continuous_fst).continuousAt
  have hV : V ∈ 𝓝 z :=
    (continuousAt_snd.eventually hw.toFine.eventually).and
      (hT.eventually
        (p := fun t => |t - z.1 0|≤1) (Metric.closedBall_mem_nhds _ zero_lt_one))
  obtain ⟨R, hR, _, hc⟩ := hp
  obtain ⟨A, hA⟩ := early_flash hθ hw.pos hR
  have early : ∀ᶠ j in atBot, EqOn (series θ cut P p j) 0 V := by
    filter_upwards [(eventually_lt_atBot ((A + z.1 0 - 1) / P)).intCast_atBot] with j hj
    intro y hy
    refine (hA _ (hc j).1 _ y ?_ hy.1).self_of_nhds
    unfold delay
    linarith [(lt_div_iff₀ hP).mp hj, (abs_le.mp hy.2).1]
  rw [Int.cofinite_eq]
  rcases h with h|⟨⟨S, hS, hs⟩, hn⟩
  · refine ⟨V, hV, eventually_sup.mpr ⟨early, h.mono fun j hj => ?_⟩⟩
    rw [series, hj, flash_zero]
    exact fun _ _ => rfl
  have hx : z.xpos ≠ 0 := fun he => hn (by rw [← he]; exact (hw.ok.X_inv _).symm)
  obtain ⟨d, hd, hx'⟩ := exists_between (norm_pos_iff.mpr hx)
  obtain ⟨B, hB⟩ := late_flash hθ cut hS hd
  refine ⟨V ∩ {y|d ≤ ‖y.xpos‖}, inter_mem hV ((cd_xpos hw.ok).continuousAt.norm (le_mem_nhds hx')),
    eventually_sup.mpr ⟨early.mono (fun _ e _ hy => e hy.1), ?_⟩⟩
  filter_upwards [tendsto_intCast_atTop_atTop.eventually
    (eventually_gt_atTop ((B + z.1 0 + 1) / P))] with j hj
  intro y hy
  refine (hB _ (hs j) _ y ?_ hy.2 hy.1.1).self_of_nhds
  unfold delay
  linarith [(div_lt_iff₀ hP).mp hj, (abs_le.mp hy.1.2).2]

end
lemma smooth (hθ : θ.Valid) (hP : 0 < P) (hp : Fed θ P p) (hw : z.2.Well cut) (hz : Central z)
    (h: (∀ᶠ j in atTop, p j = 0) ∨ ShortTape p ∧ sp z.1 ≠ z.2.frame.X 0) :
    ContDiffAt ℝ ∞ (emit θ cut P p) z := by
  obtain ⟨U, hU, hf⟩ := finiteness hθ hP hp hw h
  have hs := eventually_cofinite.mp hf
  have hc : ContDiffAt ℝ ∞ (fun y => ∑ j ∈ hs.toFinset, series θ cut P p j y) z :=
    ContDiffAt.sum fun j _ => cd_flash hθ _ _ _ hw.toFine
  apply hc.congr_of_eventuallyEq
  filter_upwards [hU, continuousAt_snd.eventually hw.eventually, hz.eventually] with y hy hw hz
  rw [← (emit_tracks hθ hP hw hz hp (plays_three hθ _ _)).value.tsum_eq]
  apply tsum_eq_sum
  intro j hj
  simp only [Finite.mem_toFinset, mem_ofPred_eq, not_not] at hj
  exact hj hy

theorem make_last : LastAPI where
  smooth hθ _ _ hP _ hp hs w hw z := cd_of_foldPos
    (smooth hθ hP hp (z := foldPos (z, w)) hw (foldPos_central _) (.inl hs))

end Build

/-! Read on actual inputs. -/

variable {θ : Turf} {i v : Input θ} {k : ℕ} {cut P t : ℝ} {p dp : ℤ → Page}

namespace Input
open SmoothBranching.Extensions
open SmoothBranching.Cusp.Input

def sampleZ (i : Input θ) (z : V 4) : Sample θ := (z, i.view (z 0))

lemma cd_tip_sample (hq : ContDiffAt ℝ k i.q t) : ContDiffAt ℝ k i.tip t :=
  contDiffAt_id.tx (Slot.cd_X hq.fst contDiffAt_const)

lemma cd_view_sample (hu : ContDiffAt ℝ k i.u.uncurry (i.tip t))
    (hq : ContDiffAt ℝ k i.q t) :
    ContDiffAt ℝ k i.view t :=
  contDiffAt_const.prodMk (hq.prodMk (hu.comp _ (cd_tip_sample hq)))

lemma cd_dview_sample (hu : ContDiffAt ℝ (k + 1 : ℕ) i.u.uncurry (i.tip t))
    (hq : ContDiffAt ℝ k i.q t)
    (hv : ContDiffAt ℝ k v.u.uncurry (i.tip t)) (hd : ContDiffAt ℝ k v.q t) :
    ContDiffAt ℝ k (i.dview v) t :=
  contDiffAt_const.prodMk (hd.prodMk ((hv.comp _ (cd_tip_sample hq)).add
    (((hu.fderiv_right (by simp)).comp _ (cd_tip_sample hq)).clm_apply
      (contDiffAt_const.tx (Slot.cd_X hd.fst contDiffAt_const)))))

end Input

namespace Build

variable [Engine] [Mixing] [TransportAPI] {z : V 4}

lemma play_at (hθ : θ.Valid) (hP : 0 < P)
    (hw : (i.view (z 0)).Well cut) (hu : ContDiffAt ℝ k i.view (z 0))
    (hk : Plays θ P k p) :
    ContDiffAt ℝ k (i.play cut P p).uncurry z ∧
      (sp z = (i.frame (z 0)).X 0 → EqJet k (i.play cut P p).uncurry 0 z) := by
  have hz : ContDiffAt ℝ k i.sampleZ z :=
    contDiffAt_id.prodMk (hu.comp (f := fun y => y 0) z (contDiff_apply ℝ ℝ 0).contDiffAt)
  have he : (i.play cut P p).uncurry = emit θ cut P p ∘ i.sampleZ := by
    funext x
    rw [Ground.uncurry_apply, play, tx_sp]
    rfl
  rw [he]
  have hp : (i.sampleZ z).2.Well cut := hw
  exact ⟨(emit_cd hθ hP hk hp).comp z hz, fun h => (emit_eqJet hθ hP hk hp h).comp (.refl hz)⟩

lemma dplay_at (hθ : θ.Valid) (hP : 0 < P)
    (hw : (i.view (z 0)).Well cut) (hu : ContDiffAt ℝ k i.view (z 0))
    (hv : ContDiffAt ℝ k (i.dview v) (z 0))
    (hk : Plays θ P (k + 1) p) (hd : Plays θ P k dp) :
    ContDiffAt ℝ k (i.dplay v cut P p dp).uncurry z ∧
      (sp z = (i.frame (z 0)).X 0 → EqJet k (i.dplay v cut P p dp).uncurry 0 z) := by
  let g := fun x : V 4 => i.delta v (x 0)
  have ht := (contDiff_apply ℝ ℝ 0).contDiffAt (x := z) (n := (k : ℕ∞ω))
  have hz : ContDiffAt ℝ k i.sampleZ z := contDiffAt_id.prodMk (hu.comp (f := fun y => y 0) z ht)
  have hg : ContDiffAt ℝ k g z := contDiffAt_const.prodMk (hv.comp (f := fun y => y 0) z ht)
  have he : (i.dplay v cut P p dp).uncurry =ᶠ[𝓝 z] fun x =>
      fderiv ℝ (emit θ cut P p) (i.sampleZ x) (g x) + emit θ cut P dp (i.sampleZ x) := by
    filter_upwards [(hu.comp (f := fun y => y 0) z ht).continuousAt.eventually hw.eventually] with x hx
    rw [Ground.uncurry_apply, (sounds hθ).dplay hP _ _ hx, tx_sp]
    rfl
  have hp : (i.sampleZ z).2.Well cut := hw
  constructor
  · have fd := (emit_cd hθ hP hk hp).fderiv_right (m := k) (by simp)
    exact (((fd.comp _ hz).clm_apply hg).add
      ((emit_cd hθ hP hd hp).comp _ hz)).congr_of_eventuallyEq he
  · intro h
    have a := (emit_eqJet hθ hP hk hp h).fderiv
    rw [fderiv_zero] at a
    have b := (emit_eqJet hθ hP hd hp h)
    apply (((a.comp (.refl hz)).clm_apply (.refl hg)).add (b.comp (.refl hz))).congr he
    exact .of_forall fun _ => (add_zero 0).symm

theorem make_emitter : EmitAPI where
  play := play
  dplay hθ _ _ hP p dp := (sounds hθ).dplay hP p dp
  shift hθ _ _ hP _ hp j := (sounds hθ).shift hP hp j
  dshift hθ _ _ hP _ _ hp hd j := (sounds hθ).dshift hP hp hd j
  play_fold hθ _ _ hP _ hn _ hp := (sounds hθ).play_fold hθ hP hn hp
  dplay_fold hθ _ _ hP _ hn _ _ hp hd := (sounds hθ).dplay_fold hθ hP hn hp hd
  sum hθ _ _ hP _ hp z hz w hw :=
    let a := emit_tracks hθ hP (z := (z, w)) hw (central hz) hp (plays_three hθ _ _)
    ⟨a.value, a.fd (by decide)⟩
  cd hθ _ _ hP _ _ hp w hw z := emit_cd hθ hP hp (z := (z, w)) hw
  flat hθ _ _ hP k _ hp w hw t := by
    simpa using (emit_eqJet hθ hP hp (z := (w.frame.pt t, w)) hw (sp_tx ..)).eq k le_rfl
  bound hθ _ _ hP _ hR _ hK hw _ _ hk := by
    obtain ⟨C, h⟩ := emit_bound hθ hP hR hK hw (reserve hk) zero_lt_one
    refine ⟨C, fun w ha z p c hp j hj => ?_⟩
    have a := h (foldPos (z, w)) ha (foldPos_central _) (by simp) _ _ hp
    rw [← jet_foldPos]
    exact jnorm_le_iff.mp a.2 j hj
  off {θ} hθ _ _ hP _ hR _ hK hw _ hd _ hn he := by
    obtain ⟨b, hb, hx⟩ := off_axis hK hd
    obtain ⟨C, h⟩ := emit_bound hθ hP hR hK hw (off_reserve hθ hn he) (pow_pos hb (θ.S ^ 3))
    refine ⟨C, fun w ha z hz hdz p c hp j hj => ?_⟩
    have a := h (z, w) ha (central hz)
      (pow_le_pow_left₀ hb.le (hx _ ha (hw _ ha).ok _ hdz) _) _ _ hp
    exact ⟨a.1.of_le (by exact_mod_cast hj), jnorm_le_iff.mp a.2 j hj⟩
  off_short hθ _ _ hP _ hp hs w hw z hz hd :=
    ⟨smooth hθ hP hp (z := (z, w)) hw (central hz) (.inr ⟨hs, hd⟩),
      finiteness hθ hP hp (z := (z, w)) hw (.inr ⟨hs, hd⟩)⟩
  class_play hθ _ _ hP T _ _ hp i hw hc hq := by
    have h (t) (ht : t ∈ T) (x) := play_at hθ hP (z := tx t x) (hw.view ht)
      (Input.cd_view_sample (hc _ ht _) (hq _ ht)) hp
    exact ⟨fun t ht x => (h t ht x).1, fun t ht => (h t ht _).2 (sp_tx ..)⟩
  class_dplay hθ _ _ hP T k _ _ hp hd i v hw hc hq hvc hvq := by
    have hu := hc.of_le (Nat.le_succ k)
    have h (t) (ht : t ∈ T) (x) := dplay_at hθ hP (z := tx t x) (hw.view ht)
      (Input.cd_view_sample (hu _ ht _) (hq _ ht))
      (Input.cd_dview_sample (hc _ ht _) (hq _ ht) (hvc _ ht _) (hvq _ ht)) hp hd
    exact ⟨fun t ht x => (h t ht x).1, fun t ht => (h t ht _).2 (sp_tx ..)⟩
  foot {θ} hθ cut P hP T i hw v p dp := by
    have add t x n : (tx t (x + Micro.grid n), i.view t) =
        (tx t x, i.view t) + (PDE.latt4 n, 0) :=
      Prod.ext (PDE.tx_add_latt t x n) (add_zero _).symm
    have wall t (ht : t ∈ T) x (hx : ‖x‖ ≤ 0.6) (hn : x ∉ i.footprint cut t) :=
      emit_wall (z := (tx t x, i.view t)) (hw.view ht) (central (by simpa))
        (by simpa [Sample.xpos] using out (hw.view ht) hn) P
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro t ht x n
      rw [play, play, add, emit_periodic]
    · intro t ht x hx hn
      rw [play]
      exact (wall t ht x hx hn p).self_of_nhds
    · intro t ht x n
      simp only [(sounds hθ).dplay hP _ _ (hw.view ht)]
      rw [add, emit_periodic, fd_periodic]
    · intro t ht x hx hn
      rw [(sounds hθ).dplay hP _ _ (hw.view ht), (wall t ht x hx hn p).fderiv_eq,
        (wall t ht x hx hn dp).self_of_nhds]
      simp

end Build

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.make_emitter Stabilization.Branching.Cusp.Build.make_last

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
