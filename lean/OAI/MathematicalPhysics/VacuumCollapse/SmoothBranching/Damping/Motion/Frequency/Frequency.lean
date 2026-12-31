module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Smooth frequency on the cone

Paced analogue of averaging to produce an escape function, including
prescription on a cavity (SB Me5, Mq2.1). Works in the regularity of
the flow; no mollification needed.

* `initial`: average the log frequency over a fixed window, controlling
  the derivative by long flow bounds.
* `customize`: prescribe an exact frequency on a cavity. Near a visit to
  the center use the prescription, which agrees with the required derivative
  bound. Cut off by (saturating a multiple of) the integral of a cavity
  cutoff over a short window. Derivative-of-cutoff errors are two terms
  supported at visits by the two ends of the window.
* `Brief.tail`: deal with each error propagating away from the visit.
  This does not affect values on the cavity, thanks to short return.
  A mean over propagation lengths gives arbitrarily small final error
  by disjointness of supports.

All constructions on log-scalars with the correct homogeneity
(`Reg`). This file leads up to `EscapeAPI`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Frequency

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Driver Cyl Real _root_.Set Function _root_.Filter
open Bichar hiding shift domain
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff _root_.Matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

@[expose] public section

/-! ## Uniformity modulo two scales -/

variable {p n : ℕ} {r s : ℝ}

def dilate (r s : ℝ) (y : V 4 × V n) := (r • y.1, s • y.2)

structure Pair (p : ℕ) (r s : ℝ) : Prop where
  first : r = 1 ∨ r = dya p
  second : 0 < s

theorem Pair.pos (h : Pair p r s) : 0 < r := by
  rcases h.first with e | e
  · rw [e]; norm_num
  · rw [e]; exact dpos _

def whole (n : ℕ) := X ×ˢ ({0}ᶜ : Set (V n))

theorem Pair.whole {y} (h : Pair p r s) (hy : y ∈ whole n) : dilate r s y ∈ whole n :=
  ⟨smul_ne_zero h.pos.ne' hy.1, smul_ne_zero h.second.ne' hy.2⟩

def Invariant (p : ℕ) (P : V 4 × V n → Prop) :=
  ∀ y ∈ whole n, ∀ r s, Pair p r s → (P (dilate r s y) ↔ P y)

theorem tile (n : ℕ) (hp : 0 < p) :
    ∃ K, K ⊆ whole n ∧ IsCompact K ∧ ∀ P, Invariant p P →
      (∀ y ∈ K, P y) → ∀ y ∈ whole n, P y := by
  refine ⟨_, fun _ hy => ⟨hy.1.1, hy.2.1⟩,
    (isCompact_band 0 (0 + shift p)).prod (isCompact_band 0 (0 + shift p)), ?_⟩
  rintro P he h ⟨x, k⟩ ⟨hx, hk⟩
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  obtain ⟨i, hi⟩ := exists_dy_mem_band hx 0 hp'
  obtain ⟨j, hj⟩ := exists_dy_mem_band hk 0 hp'
  have e : Echo p (fun x => P (x, k)) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, dy]
    have eq := he (u, k) ⟨hu, hk⟩ _ _ ⟨.inr rfl, zero_lt_one⟩
    rw [dilate, one_smul] at eq
    exact propext eq
  rw [← e.int_mul i x]
  apply (he (dy _ x, k) ⟨hi.1, hk⟩ _ _ ⟨.inl rfl, dpos (j * p)⟩).mp
  rw [dilate, one_smul]
  exact h _ ⟨hi, hj⟩

theorem uniform {A : Type*} [TopologicalSpace A] {a : A} {P : A → V 4 × V n → Prop}
    (hp : 0 < p) (inv : ∀ u, Invariant p (P u))
    (h : ∀ y ∈ whole n, ∀ᶠ w in 𝓝 (a, y), P w.1 w.2) :
    ∀ᶠ u in 𝓝 a, ∀ y ∈ whole n, P u y := by
  obtain ⟨K, sub, c, tile⟩ := tile n hp
  exact (c.eventually_forall_of_forall_eventually (fun y hy => h y (sub hy))).mono
    fun u => tile _ (inv u)

/-! ## Scalar functions on the cone -/

structure Model where
  g : Fabric
  p : ℕ
  ok : Strong g
  pos : 0 < p
  echo : Echo p g
  orders : Set ℕ
  one : 1 ∈ orders
  cd : ∀ n ∈ orders, ∀ x ∈ X, ContDiffAt ℝ (n + 1) g x

abbrev Scalar := Pt → ℝ

structure Reg (M : Model) (d : ℝ) (f : Scalar) : Prop where
  cd : ∀ n ∈ M.orders, ∀ z, Dom z → ContDiffAt ℝ n f z
  law : ∀ z, Dom z → ∀ r s, Pair M.p r s →
    f (dilate r s z) = f z + d * (log r + log s)

def gen (M : Model) (f : Scalar) (z : Pt) := fderiv ℝ f z (vf M.g z)

def Tuned (M : Model) (ν : ℝ) (f : Scalar) :=
  Reg M 1 f ∧ ∀ z, Dom z → |gen M f z| < ν

variable {M : Model} {d : ℝ} {f : Scalar} {z : Pt}

theorem Reg.cd1 (h : Reg M d f) (hz : Dom z) : ContDiffAt ℝ 1 f z :=
  h.cd 1 M.one _ hz

theorem Pair.dom (h : Pair p r s) (hz : Dom z) : Dom (dilate r s z) :=
  Motion.dom (h.whole hz.mem)

theorem cavity_ne {x : V 4} {a} (hx : x ∈ Rig.cavity a) : x ≠ 0 :=
  fun e => lt_irrefl _ (by simpa [e] using hx.1 : (0 : ℝ) < 0)

theorem cavity_mono {a b} (ab : a ≤ b) : Rig.cavity a ⊆ Rig.cavity b :=
  fun _ h => ⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_right ab (abs_nonneg _))⟩

end

variable {M : Model} {z : Pt} {r s d d' : ℝ} {f g : Scalar}

public theorem motion_scale (hz : Dom z) (h : Pair M.p r s) (t) :
    ψ M.g t (dilate r s z) = dilate r s (ψ M.g t z) := by
  change ψ M.g t (scaleP s (scale r z)) = _
  rw [M.ok.ψ_scaleP (hz.scale h.pos) h.second]
  have e : ψ M.g t (scale r z) = scale r (ψ M.g t z) := by
    rcases h.first with e|e
    · simp [e, scale_apply]
    · rw [e, M.ok.ψ_scale hz, show recenter _ M.g = M.g by exact funext M.echo]
  rw [e]; rfl

namespace Reg
variable (h : Reg M d f)
include h

theorem diff (hz : Dom z) : DifferentiableAt ℝ f z :=
  (h.cd1 hz).differentiableAt one_ne_zero

theorem cont_gen (hz : Dom z) : ContinuousAt (gen M f) z :=
  ((h.cd1 hz).continuousAt_fderiv (by simp)).clm_apply (M.ok.cd1_vf hz).continuousAt

theorem deriv (hz : Dom z) :
    HasDerivAt (fun t => f (ψ M.g t z)) (gen M f z) 0 := by
  have a := (h.diff (M.ok.ψ_dom hz 0)).hasFDerivAt.comp_hasDerivAt 0 (M.ok.ψ_deriv hz 0)
  rw [ψ_zero] at a; exact a

theorem law_gen (hz : Dom z) (hp : Pair M.p r s) :
    gen M f (dilate r s z) = gen M f z := by
  have e := h.deriv (hp.dom hz)
  simp_rw [motion_scale hz hp, fun t => h.law _ (M.ok.ψ_dom hz t) _ _ hp] at e
  exact e.unique ((h.deriv hz).add_const _)

theorem move (t : ℝ) : Reg M d (f ∘ ψ M.g t) :=
  ⟨fun n hn z hz => (h.cd n hn _ (M.ok.ψ_dom hz t)).comp z
    ((M.ok.cd_ψ (n := n) (WithTop.coe_le_coe.mpr le_top) (M.cd n hn) hz t).comp z
      (f := fun z => (t, z))
      (contDiffAt_const.prodMk contDiffAt_id)),
   fun z hz _ _ hp => by
    rw [comp_apply, motion_scale hz hp]; exact h.law _ (M.ok.ψ_dom hz t) _ _ hp⟩

theorem sub (k : Reg M d g) : Reg M 0 (f - g) :=
  ⟨fun n hn z hz => (h.cd n hn z hz).sub (k.cd n hn z hz),
   fun z hz _ _ hp => by
    rw [Pi.sub_apply, Pi.sub_apply, h.law z hz _ _ hp, k.law z hz _ _ hp]; ring⟩

theorem smul (a : ℝ) : Reg M (a * d) (a • f) :=
  ⟨fun n hn z hz => (h.cd n hn z hz).const_smul a,
   fun z hz _ _ hp => by
    simp only [Pi.smul_apply, smul_eq_mul, h.law z hz _ _ hp]
    ring⟩

theorem path (hz : Dom z) : Continuous (fun t => f (ψ M.g t z)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.diff (M.ok.ψ_dom hz t)).continuousAt.comp (f := fun u => ψ M.g u z)
      (M.ok.ψ_deriv hz t).continuousAt

end Reg

namespace Reg
variable (h : Reg M 0 f)
include h

theorem inv (hz : Dom z) (hp : Pair M.p r s) :
    f (dilate r s z) = f z := by simp [h.law z hz _ _ hp]

theorem bounded : ∃ C, ∀ z, Dom z → |f z| ≤ C := by
  obtain ⟨K, sub, c, test⟩ := tile 3 M.pos
  obtain ⟨C, hC⟩ := (c.image_of_continuousOn (fun z hz =>
    (h.diff (Motion.dom (sub hz))).continuousAt.abs.continuousWithinAt)).bddAbove
  refine ⟨C, fun z hz => test (fun z => |f z| ≤ C)
    (fun y hy _ _ hp => by dsimp; rw [h.inv (Motion.dom hy) hp])
    (fun y hy => hC ⟨y, hy, rfl⟩) _ hz.mem⟩

theorem mul (k : Reg M 0 g) : Reg M 0 (f * g) :=
  ⟨fun n hn z hz => (h.cd n hn z hz).mul (k.cd n hn z hz),
    fun z hz _ _ hp => by simp [h.inv hz hp, k.inv hz hp]⟩

theorem post {F : ℝ → ℝ} (c : ContDiff ℝ ∞ F) : Reg M 0 (F ∘ f) :=
  ⟨fun n hn z hz => ((c.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).comp z (h.cd n hn z hz),
    fun z hz _ _ hp => by simp [h.inv hz hp]⟩

end Reg

theorem Reg.plus (h : Reg M d f) (k : Reg M 0 g) : Reg M d (f + g) :=
  ⟨fun n hn z hz => (h.cd n hn z hz).add (k.cd n hn z hz),
    fun z hz _ _ hp => by
    rw [Pi.add_apply, Pi.add_apply, h.law z hz _ _ hp, k.inv hz hp]; ring⟩

/-! ## Integration along the flow -/

def window (M : Model) (a b : ℝ) (f : Scalar) (z : Pt) := ∫ t in a..b, f (ψ M.g t z)

namespace Reg
variable (h : Reg M d f)
include h

theorem win (a b : ℝ) : Reg M ((b - a) * d) (window M a b f) := by
  constructor
  · intro n hn z hz
    refine contDiffAt_const.integral (r₀ := fun y => f (ψ M.g y.2 y.1))
      contDiffAt_const (fun t _ => ?_) (by simp)
    exact (h.cd n hn _ (M.ok.ψ_dom hz t)).comp (z, t) (f := fun y => ψ M.g y.2 y.1)
      ((M.ok.cd_ψ (WithTop.coe_le_coe.mpr le_top) (M.cd n hn) hz t).comp (z, t)
        (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))
  · intro z hz r s hp
    unfold window
    simp_rw [motion_scale hz hp, fun t => h.law _ (M.ok.ψ_dom hz t) _ _ hp]
    rw [intervalIntegral.integral_add ((h.path hz).intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_assoc]

theorem dwin (a b : ℝ) (hz : Dom z) :
    HasDerivAt (fun t => window M a b f (ψ M.g t z))
      (f (ψ M.g b z) - f (ψ M.g a z)) 0 := by
  have c := h.path hz
  have m := c.stronglyMeasurable
  have d := (intervalIntegral.integral_hasFDerivAt (c.intervalIntegrable (a + 0) (b + 0))
    m.stronglyMeasurableAtFilter m.stronglyMeasurableAtFilter
    c.continuousAt c.continuousAt).comp_hasDerivAt 0 (f := fun t => (a + t, b + t))
      (((hasDerivAt_id' _).const_add a).prodMk ((hasDerivAt_id' _).const_add b))
  unfold window
  simp_rw [← M.ok.ψ_add hz, intervalIntegral.integral_comp_add_right (fun t => f (ψ M.g t z))]
  simpa [Function.comp_def] using d

end Reg

theorem Reg.win0 (h : Reg M 0 f) (a b : ℝ) : Reg M 0 (window M a b f) := by
  simpa using h.win a b

theorem reg_sum (k : ℕ) (F : ℕ → Scalar) (h : ∀ i, Reg M 0 (F i)) :
    Reg M 0 (∑ i ∈ Finset.range k, F i) := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ _ _ => by simp⟩
  | succ k ih => rw [Finset.sum_range_succ]; exact ih.plus (h k)

/-! ## Initial solution -/

variable {ν : ℝ}

public theorem ma_pos (ma : Ma ν M.g) : 0 < ν := by
  obtain ⟨_, ⟨h, h'⟩, _⟩ := ma.i; exact h.trans h'

variable [ChangeAPI] [TransferAPI] in
theorem initial (ma : Ma ν M.g) : ∃ f b, Tuned M b f ∧ b ∈ Ioo 0 ν := by
  obtain ⟨a, ha, C, hC, ev⟩ := long_of_ma (ma_pos ma)
    (M.ok.modeled M.pos M.echo stableMa ma)
  obtain ⟨b, ab, hb⟩ := exists_between ha.2
  obtain ⟨T, hT⟩ := exists_gt (C / (b - a))
  have ht := (div_pos hC (sub_pos.mpr ab)).trans hT
  have rq : Reg M 1 q :=
    ⟨fun _ _ _ hz => cd_q hz, fun z hz _ _ hp => by
      rw [q, q, dilate, Timer.ell_scale hz.x hp.pos, Timer.ell_scale hz.p hp.second]
      ring⟩
  have k := (rq.win 0 T).smul T⁻¹
  rw [sub_zero, mul_one, inv_mul_cancel₀ ht.ne'] at k
  refine ⟨_, b, ⟨k, fun z hz => ?_⟩, ha.1.trans ab, hb⟩
  rw [(k.deriv hz).unique ((rq.dwin 0 T hz).const_smul T⁻¹), ψ_zero, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]
  have l := (Ultra.ev_const.mp ev).freq M.ok hz T
  rw [abs_of_pos ht, Δ] at l
  rw [div_lt_iff₀ (sub_pos.mpr ab)] at hT
  linarith only [l, hT]

variable [ChangeAPI] [TransferAPI] in
public theorem tuned (ma : Ma ν M.g) : ∃ f, Tuned M ν f := by
  obtain ⟨f, b, h, hb⟩ := initial ma
  exact ⟨f, h.1, fun z hz => (h.2 z hz).trans hb.2⟩

/-! ## Cavity visits -/

theorem cavity_scale {a : ℝ} {x : V 4} (hr : 0 < r) :
    r • x ∈ Rig.cavity a ↔ x ∈ Rig.cavity a := by
  simp only [Rig.cavity, mem_ofPred, Pi.smul_apply, smul_eq_mul,
    sp_smul, rad_scale hr, abs_mul, abs_of_pos hr]
  rw [mul_left_comm a r, mul_lt_mul_iff_right₀ hr,
      show r * x 0 < 0 ↔ x 0 < 0 by simpa using mul_lt_mul_iff_right₀ (b := x 0) (c := 0) hr]

def Axis (x : V 4) := x 0 < 0 ∧ sp x = 0

theorem Axis.mem {x : V 4} (h : Axis x) (hr : 0 < r) : x ∈ Rig.cavity r :=
  ⟨h.1, by rw [h.2, rad_zero]; exact mul_pos hr (abs_pos.mpr h.1.ne)⟩

theorem off_axis {x : V 4} (hx : x ≠ 0) (h : ¬ Axis x) :
    ∀ᶠ y in 𝓝 ((0 : ℝ), x), y.2 ∉ Rig.cavity y.1 := by
  let y := ((0 : ℝ), x)
  have c : ContinuousAt (fun y => y.2 0) y :=
    (continuous_apply 0).continuousAt.comp continuousAt_snd
  by_cases he : 0 < x 0
  · exact (c.eventually (lt_mem_nhds he)).mono fun _ hy hm => hm.1.not_gt hy
  have hn : sp x ≠ 0 := by
    intro e
    rcases (not_lt.mp he).eq_or_lt with he|he
    · exact hx (by rw [← tx_sp x, e, he]; simp)
    · exact h ⟨he, e⟩
  have d : ContinuousAt (fun y => rad (sp y.2)) y :=
    (continuous_rad.comp continuous_sp).continuousAt.comp continuousAt_snd
  exact ((continuousAt_fst.mul c.abs).eventually_lt d
    (by simp [y]; exact hn)).mono fun _ hy hm => hm.2.not_gt hy

theorem cavity_width {P : ℝ → Pt → Prop} (hp : 0 < M.p)
    (inv : ∀ t, Invariant M.p (P t))
    (h : ∀ z, Dom z → Axis z.1 → ∀ᶠ w in 𝓝 ((0 : ℝ), z), P w.1 w.2) :
    ∃ δ ∈ Ioo 0 1, ∀ z, Dom z → z.1 ∈ Rig.cavity δ → ∀ t, |t| ≤ δ → P t z := by
  have e : ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0), ∀ z ∈ whole 3,
      z.1 ∈ Rig.cavity u.1 → P u.2 z := by
    apply uniform hp
    · intro u z hz r s hp
      exact imp_congr (cavity_scale hp.pos) (inv _ z hz _ _ hp)
    · intro z hz
      by_cases ha : Axis z.1
      · exact ((continuousAt_fst.snd.prodMk continuousAt_snd).eventually
          (h z (Motion.dom hz) ha)).mono fun _ hy _ => hy
      exact ((continuousAt_fst.fst.prodMk continuousAt_snd.fst).eventually
        (off_axis hz.1 ha)).mono fun _ hy hc => (hy hc).elim
  obtain ⟨ε, he, b⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min he zero_lt_one)
  obtain ⟨de, d1⟩ := lt_min_iff.mp hd'
  refine ⟨δ, ⟨hd, d1⟩, fun z hz hc t ht => b (y := (δ, t)) ?_ z hz.mem hc⟩
  simpa [Prod.dist_eq, abs_of_pos hd, de] using ht.trans_lt de

theorem tiny_visit (h : Reg M 1 f) (hb : 0 < ν)
    (ha : ∀ z, Dom z → Axis z.1 → gen M f z = 0) :
    ∃ δ ∈ Ioo 0 1, ∀ z, Dom z → z.1 ∈ Rig.cavity δ → ∀ t, |t| ≤ δ →
      |gen M f (ψ M.g t z)| < ν := by
  apply cavity_width M.pos
  · intro t z hz r s hp
    have m := Motion.dom hz
    dsimp
    rw [motion_scale m hp, h.law_gen (M.ok.ψ_dom m t) hp]
  · intro z hz az
    exact ((h.cont_gen (M.ok.ψ_dom hz 0)).comp (f := uncurry (ψ M.g))
      (M.ok.cd1_ψ hz 0).continuousAt).abs.eventually (gt_mem_nhds (by
        simpa [ψ_zero, ha z hz az] using hb))

def Brief (M : Model) (r δ : ℝ) :=
  ∀ z, Dom z → z.1 ∈ Rig.cavity r → ∀ t, (ψ M.g t z).1 ∈ Rig.cavity r → |t| < δ

variable {δ : ℝ}

theorem brief (hs : ∀ ε > 0, ∃ r > 0, Rig.Short ε r (met M.g)) (hd : 0 < δ) :
    ∃ r ∈ Ioc 0 δ, Brief M r δ := by
  have mono {z} (hz : Dom z) : StrictMono (fun t => (ψ M.g t z).1 0) :=
    strictMono_of_deriv_pos fun t => by
      rw [(M.ok.deriv_time hz t).deriv]; exact M.ok.jump_pos (M.ok.ψ_dom hz t)
  have sep : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ whole 3,
      ε * rad z.1 < (ψ M.g δ z).1 0 - z.1 0 := by
    apply uniform M.pos
    · intro ε z hz r s hp
      dsimp
      rw [motion_scale (Motion.dom hz) hp]
      simp only [dilate, rad_scale hp.pos, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, mul_left_comm ε, mul_lt_mul_iff_right₀ hp.pos]
    · intro z hz
      have m := Motion.dom hz
      have c : ContinuousAt (fun u : ℝ × Pt => ψ M.g δ u.2) (0, z) :=
        (M.ok.cd1_ψ m δ).continuousAt.comp
          (f := fun u : ℝ × Pt => (δ, u.2)) (x := (0, z))
          (continuousAt_const.prodMk continuousAt_snd)
      exact (continuousAt_fst.mul
         (continuous_rad.continuousAt.comp continuousAt_snd.fst)).eventually_lt
        (((continuous_apply _).continuousAt.comp c.fst).sub
          ((continuous_apply _).continuousAt.comp continuousAt_snd.fst))
        (by simpa [ψ_zero] using mono m hd)
  obtain ⟨ε, hε, gap⟩ := (frequently_gt_nhds (0 : ℝ) |>.and_eventually sep).exists
  obtain ⟨r, hr, sh⟩ := hs ε hε
  have one {z} (hz : Dom z) (hc : z.1 ∈ Rig.cavity r) {t}
      (ht : (ψ M.g t z).1 ∈ Rig.cavity r) : t < δ := by
    obtain ⟨ray, eq⟩ := M.ok.through hz (U := X) (t := t) (fun s _ => (M.ok.ψ_dom hz s).x)
    have a := sh z.1 hc z.2 _ ray (by
      unfold phase at eq
      rw [Rig.Flight.pos, eq, tx_sp]; exact ht)
    exact (mono hz).lt_iff_lt.mp
      (sub_lt_sub_iff_right _ |>.mp ((abs_le.mp a).2.trans_lt (gap z hz.mem)))
  refine ⟨min r δ, ⟨lt_min hr hd, min_le_right ..⟩, fun z hz hc t ht => ?_⟩
  have sub := cavity_mono (min_le_left r δ)
  exact abs_lt.mpr ⟨neg_lt.mp (one (M.ok.ψ_dom hz t) (sub ht)
    (by rw [← M.ok.ψ_add hz, neg_add_cancel, ψ_zero]; exact sub hc)), one hz (sub hc) (sub ht)⟩

def χ (r : ℝ) (z : Pt) :=
  let x := dir z.1
  smoothTransition (-x 0) * smoothTransition ((r * x 0) ^ 2 - rad (sp x) ^ 2)

theorem χ_nonneg (r) (z) : 0 ≤ χ r z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem χ_ne (hz : Dom z) (hr : 0 < r) : χ r z ≠ 0 ↔ z.1 ∈ Rig.cavity r := by
  rw [← cavity_scale (inv_pos.mpr hz.rx)]
  change _ ↔ dir z.1 0 < 0 ∧ rad (sp (dir z.1)) < r * |dir z.1 0|
  simp only [χ, ne_eq, mul_eq_zero, smoothTransition.zero_iff_nonpos, not_or,
    not_le, neg_pos, sub_pos]
  rw [sq_lt_sq, abs_mul, abs_of_nonneg (rad_nonneg _), abs_of_pos hr]

theorem reg_χ (M : Model) (r) : Reg M 0 (χ r) := by
  constructor
  · intro n _ z hz
    have d := (contDiffAt_dir (k := n) hz.x).comp z contDiffAt_fst
    have a := (contDiff_apply ℝ ℝ 0).contDiffAt.comp z d
    have b := contDiff_sp.contDiffAt.comp z d
    unfold χ
    simp only [rad_sq]
    exact ((smoothTransition.contDiffAt (n := n)).comp z a.neg).mul
      ((smoothTransition.contDiffAt (n := n)).comp z
        (((contDiffAt_const.mul a).pow _).sub (b.dotProduct b)))
  · intro z _ _ _ hp
    simp [χ, dilate, dir_smul hp.pos]

def mass (M : Model) (r δ : ℝ) := window M (-δ) δ (χ r)

theorem reg_mass (M : Model) (r δ) : Reg M 0 (mass M r δ) :=
  (reg_χ M r).win0 _ _

theorem mass_high (M : Model) (hr : 0 < r) (hd : 0 < δ) :
    ∃ a ∈ Ioc 0 r, ∀ z, Dom z → z.1 ∈ Rig.cavity a → a < mass M r δ z := by
  have reg := reg_mass M r δ
  obtain ⟨a, ha, e⟩ := cavity_width (P := fun t z => t < mass M r δ z) M.pos
    (fun t z hz _ _ hp => by dsimp; rw [reg.inv (Motion.dom hz) hp])
    (fun z hz ax => continuousAt_fst.eventually_lt
      ((reg.diff hz).continuousAt.comp continuousAt_snd)
      (intervalIntegral.integral_pos (by linarith)
        ((reg_χ M r).path hz).continuousOn (fun _ _ => χ_nonneg ..)
        ⟨0, ⟨(neg_neg_of_pos hd).le, hd.le⟩, by
          rw [ψ_zero]; exact (χ_nonneg ..).lt_of_ne ((χ_ne hz hr).mpr (ax.mem hr)).symm⟩))
  exact ⟨min a r, ⟨lt_min ha.1 hr, min_le_right ..⟩, fun z hz hc =>
    (min_le_left ..).trans_lt (e _ hz (cavity_mono (min_le_left ..) hc) a
      (abs_of_pos ha.1).le)⟩

theorem touched (hz : Dom z) (hr : 0 < r) (hd : 0 < δ) (hm : mass M r δ z ≠ 0) :
    ∃ t, |t| ≤ δ ∧ (ψ M.g t z).1 ∈ Rig.cavity r := by
  by_contra! h
  exact hm (by
    rw [mass, window, intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · rw [uIcc_of_le (by linarith)]
      exact fun t ht => not_ne_iff.mp (mt (χ_ne (M.ok.ψ_dom hz t) hr).mp
        (h t (abs_le.mpr ht))))

/-! ## Extending the correction slowly outside a cavity visit

For a source supported at the lead-up to a visit we propagate a
correction towards the past. Specifically, we take a mean of window
integrals with different right endpoints. At most one endpoint term
survives in the derivative, so the error is arbitrarily small. For a
source supported after a visit, reverse directions.
-/

theorem Brief.tail (br : Brief M r δ) (hd : δ ∈ Ioo 0 1)
    {σ : ℝ} (sg : |σ| = 1) (hf : Reg M 0 f)
    (support : ∀ z, Dom z → f z ≠ 0 → (ψ M.g (σ * δ) z).1 ∈ Rig.cavity r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ u, Reg M 0 u ∧
      (∀ z, Dom z → z.1 ∈ Rig.cavity r → u z = 0) ∧
      (∀ z, Dom z → |gen M u z + f z| < ε) := by
  obtain ⟨C, hC⟩ := hf.bounded
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / ε)
  rw [div_lt_iff₀ he, max_lt_iff] at hN
  have n : 0 < (N : ℝ) := pos_of_mul_pos_left hN.2 he.le
  have hit {z t} (hz : Dom z) (ht : f (ψ M.g t z) ≠ 0) :
      (ψ M.g (σ * δ + t) z).1 ∈ Rig.cavity r := by
    rw [M.ok.ψ_add hz]
    exact support _ (M.ok.ψ_dom hz t) ht
  let w (j : ℕ) := window M 0 (σ * j) f
  have k := (reg_sum N w (fun j => hf.win0 ..)).smul (N : ℝ)⁻¹
  rw [mul_zero] at k
  refine ⟨_, k, fun z hz hc => ?_, fun z hz => ?_⟩
  · have hw (j : ℕ) : w j z = 0 := by
      unfold w
      rw [window, intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · intro t ht
        by_contra hn
        have b := abs_lt.mp (br z hz hc _ (hit hz hn))
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp sg with e|e
        · rw [e, one_mul, uIcc_of_le (by positivity)] at ht
          rw [e] at b
          linarith only [ht.1, b.2]
        · rw [e, neg_one_mul, uIcc_of_ge (neg_nonpos.mpr (by positivity))] at ht
          rw [e] at b
          linarith only [ht.2, b.1]
    simp [Finset.sum_apply, hw]
  · let a (j : ℕ) := f (ψ M.g (σ * j) z)
    have d := k.deriv hz
    simp only [Pi.smul_apply, Finset.sum_apply] at d
    rw [d.unique ((HasDerivAt.fun_sum (u := Finset.range N)
      (fun j _ => hf.dwin 0 (σ * j) hz)).const_smul (N : ℝ)⁻¹),
      Finset.sum_sub_distrib, Finset.sum_const, ψ_zero, Finset.card_range,
      nsmul_eq_mul, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ n.ne', sub_add_cancel]
    rw [abs_mul, abs_of_pos (inv_pos.mpr n), inv_mul_lt_iff₀ n]
    change |∑ j ∈ Finset.range N, a j| < _
    by_cases all : ∀ j ∈ Finset.range N, a j = 0
    · rw [Finset.sum_eq_zero all, abs_zero]; exact hN.2
    push Not at all
    obtain ⟨i, hi, hi'⟩ := all
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact (hC _ (M.ok.ψ_dom hz _)).trans_lt hN.1
    intro j _ ne
    by_contra hj
    have b := br _ (M.ok.ψ_dom hz _) (hit hz hi') (σ * (j - i)) (by
      rw [← M.ok.ψ_add hz, show σ * (j - i) + (σ * δ + σ * i) = σ * δ + σ * j by ring]
      exact hit hz hj)
    rw [abs_mul, sg, one_mul] at b
    have bij : |(j : ℤ) - i| < 1 := by exact_mod_cast (b.trans hd.2)
    rw [abs_lt] at bij
    omega

theorem sat_exists (a : ℝ) (ha : 0 < a) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ x, S x ∈ Icc (0 : ℝ) 1) ∧ S 0 = 0 ∧ ∀ x, a < x → S x = 1 :=
  ⟨_, smoothTransition.contDiff.comp (contDiff_id.div_const a),
    fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, by simp,
    fun _ h => smoothTransition.one_of_one_le (by simpa [one_le_div ha] using h.le)⟩

variable [ChangeAPI] [TransferAPI] in
public theorem customize (ma : Ma ν M.g)
    (hs : ∀ ε > 0, ∃ r > 0, Rig.Short ε r (met M.g))
    (hf : Reg M 1 f) (ax : ∀ z, Dom z → z.1 0 < 0 → sp z.1 = 0 → gen M f z = 0) :
    ∃ v, Tuned M ν v ∧ ∃ a > 0, ∀ z, Dom z → z.1 ∈ Rig.cavity a → v z = f z := by
  obtain ⟨g, b, ⟨hg, bg⟩, hb⟩ := initial ma
  let ε := (ν - b) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hb.2)
  obtain ⟨δ, hd, small⟩ := tiny_visit hf hb.1 (fun z hz h => ax z hz h.1 h.2)
  obtain ⟨r, hr, br⟩ := brief hs hd.1
  obtain ⟨a, ha, high⟩ := mass_high M hr.1 hd.1
  obtain ⟨S, cs, range, s0, s1⟩ := sat_exists a ha.1
  let m := mass M r δ
  let source (t : ℝ) := (f - g) * (deriv S ∘ m) * (χ r ∘ ψ M.g t)
  have rm := reg_mass M r δ
  have reg t : Reg M 0 (source t) :=
    ((hf.sub hg).mul (rm.post (ContDiff.deriv' (by simpa using cs)))).mul
      ((reg_χ M r).move t)
  have support t z (hz : Dom z) (ne : source t z ≠ 0) :
      (ψ M.g t z).1 ∈ Rig.cavity r :=
    (χ_ne (M.ok.ψ_dom hz t) hr.1).mp (right_ne_zero_of_mul ne)
  obtain ⟨u, hu, u0, bu⟩ := br.tail hd (σ := 1) (by norm_num) (reg δ)
    (by rw [one_mul]; exact support δ) he
  obtain ⟨v, hv, v0, bv⟩ := br.tail hd (σ := -1) (by norm_num) (reg (-δ))
    (by rw [neg_one_mul]; exact support (-δ)) he
  let w := (g + (f - g) * (S ∘ m)) + (u - v)
  have k : Reg M 1 w := (hg.plus ((hf.sub hg).mul (rm.post cs))).plus (hu.sub hv)
  refine ⟨w, ⟨k, ?_⟩, a, ha.1, fun z hz hc => ?_⟩
  swap
  · have h := cavity_mono ha.2 hc
    simp [w, m, s1 _ (high z hz hc), u0 z hz h, v0 z hz h]
  intro z hz
  let P := S (m z)
  let L := (1 - P) * gen M g z + P * gen M f z
  have bl : |L| ≤ b := by
    by_cases hm : m z = 0
    · simpa [L, P, hm, s0] using (bg z hz).le
    obtain ⟨t, ht, hc⟩ := touched hz hr.1 hd.1 hm
    have bf := small _ (M.ok.ψ_dom hz t) (cavity_mono hr.2 hc) (-t) (by rwa [abs_neg])
    rw [← M.ok.ψ_add hz, neg_add_cancel, ψ_zero] at bf
    have p : 0 ≤ P := (range _).1
    have q : 0 ≤ 1 - P := sub_nonneg.mpr (range _).2
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p, abs_of_nonneg q]
    exact (add_le_add (mul_le_mul_of_nonneg_left (bg z hz).le q)
      (mul_le_mul_of_nonneg_left bf.le p)).trans (by linarith only)
  have eq : gen M w z = L + (gen M u z + source δ z) -
      (gen M v z + source (-δ) z) := by
    have ds := ((cs.differentiable (by simp) _).hasDerivAt).comp 0
      (h := fun t => m (ψ M.g t z)) ((reg_χ M r).dwin (-δ) δ hz)
    rw [(k.deriv hz).unique (((hg.deriv hz).add
      (((hf.deriv hz).sub (hg.deriv hz)).mul ds)).add
        ((hu.deriv hz).sub (hv.deriv hz)))]
    simp only [comp_apply, Pi.sub_apply, ψ_zero, L, P, source, Pi.mul_apply]
    ring
  rw [eq, abs_lt]
  unfold ε at bu bv
  constructor <;> linarith only [abs_le.mp bl, abs_lt.mp (bu z hz), abs_lt.mp (bv z hz)]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion.Frequency
