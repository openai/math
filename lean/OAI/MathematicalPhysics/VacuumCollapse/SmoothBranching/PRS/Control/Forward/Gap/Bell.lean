module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Listening
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.Cross

/-!
# Listening for a chamber gap

The gap estimate near a focus box, by reduction to the frequency filter and
weighted energy argument in `Stab.Laser.Focus.Listening`. We want the full
pairing conclusion with slowly modulated tests (not just a single
primitive). So we use that the filtered output is negligible. In testing,
removing one filter stage costs an extra test derivative and the inverse
filter width. The resulting gain bootstraps, all stages at once, to negligible
pairing for the unfiltered field.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

section
open SmoothBranching.Extensions
open scoped Ultra.JGrow

open Ultra WJ Stab.Laser Stab.Laser.Focus
open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Bell

open Stab.Laser.Focus.Yard

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def ring (c : X → ℝ) (v : X → E) : E := ∫ x, c x • v x

lemma ibp {a D : ℝ} (hd : 0 < D) {v : X → E} (hv : Sound a v) {c : X → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ∀ x ∈ tsupport c, x 0 < a+1)
    (n : ℕ) [CompleteSpace E] :
    ring c (low D n v) =
      ring c (low D (n+1) v) - D⁻¹ • ring (pd 0 c) (low D (n+1) v) := by
  let u := low D (n+1) v
  have hu : Sound a u := hv.low hd _
  have p : Past (a+1) (boost D u) (low D n v) := by
    rw [show u = _ from low_succ D n v]
    exact boost_relax hd (hv.low hd _)
  have int {w : X → E} (h : Sound a w) {b : X → ℝ} (hb : Continuous b) :
      Integrable (fun x => b x • w x) volume :=
    (hb.smul h.cd.continuous).integrable_of_hasCompactSupport h.cp.smul_left
  have e : (∫ x, c x • pd 0 u x) = -(∫ x, pd 0 c x • u x) := by
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (int hu (hc.pd _ (show (∞:ℕ∞ω)+1 ≤ ∞ by decide)).continuous)
      (int (hu.pd _) hc.continuous) (int hu hc.continuous)
      (fun x _ => hc.differentiable (by decide) x) (fun _ _ => hu.diff)
  have ff : ∀ x, c x • low D n v x = c x • u x + D⁻¹ • (c x • pd 0 u x) := by
    intro x
    by_cases hx : c x = 0
    · simp [hx]
    rw [← p x (hs x (subset_tsupport _ hx)), boost, Pi.add_apply, Pi.smul_apply, smul_add,
      smul_comm (c x)]
  unfold ring
  simp only [ff]
  rw [integral_add (int hu hc.continuous), integral_smul, e, smul_neg, ← sub_eq_add_neg]
  · exact (int (hu.pd 0) hc.continuous).smul D⁻¹

variable {W : Scale} {Y : Yard W} {A h : Hy ℝ}

structure Test (Y : Yard W) (h A : Hy ℝ) (c : Hy (X → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ c)
  early : Ev (∀ x ∈ tsupport c, x 0 ≤ Y.δ)
  here {x : Hy X} : Ev (x ∈ tsupport c) → Y.Here x
  slow (x : Hy X) : Magnify W.sub h 0 x A c

variable {c : Hy (X → ℝ)}

lemma Test.dt (hc : Test Y h A c) (hh : Ev (0 < h)) : Test Y h (A/h) (pd 0 c) := by
  have sub : Ev (tsupport (pd 0 c) ⊆ tsupport c) := .of_forall fun [_] => by
    intro x hx
    contrapose! hx
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (((notMem_tsupport_iff_eventuallyEq.mp hx).pd _).trans (.of_forall fun _ => pd_zero))
  refine ⟨hc.smooth.mono fun s => s.pd _ (by decide), ?_, ?_, fun x => ?_⟩
  · filter_upwards [hc.early, sub] with i a s using fun x hx => a x (s hx)
  · intro x hx
    apply hc.here
    filter_upwards [sub, hx] with i s hx using s hx
  let p : Hy (X → ℝ) := c ∘ zoom h 0 x
  have dp : SmoothJetAt W.sub A (pd 0 p) 0 := JAt.pd 0 (hc.slow x)
  have j : SmoothJetAt W.sub (A/h) (fun v => h⁻¹ * pd 0 p v) 0 := by jgrow [dp]
  apply j.congr
  filter_upwards [hh, hc.smooth] with i t s
  apply Eventually.of_forall
  intro v
  dsimp only [p]
  rw [pd_comp (s.differentiable (by decide) _) ((cd_zoom (n := ∞) ..).differentiable (by decide) _),
    pd_zoom, map_smul, factor, tx_zero, smul_eq_mul, inv_mul_cancel_left₀ t.ne']
  rfl

def price (Y : Yard W) : Hy ℝ := (Y.weight (tx Y.δ 0))⁻¹

lemma price_covers {x : Hy X} (hx : Ev (x 0 ≤ Y.δ)) : 1 ≲ price Y * Y.weight x := by
  have n := Y.weight_lower (x := tx Y.δ 0) (.of_forall le_rfl)
  have sq : Ev (Y.weight (tx Y.δ 0)^2 ≤ Y.weight x ^ 2) := by
    filter_upwards [Y.weight_sq x, Y.weight_sq (tx Y.δ 0), hx, Y.rate_pos] with i e f h p
    rw [e, f]
    exact TestWeight.mono _ p h
  unfold price
  ugrow [n, sq]

variable {v : Hy (X → E)}

lemma Test.cost (hc : Test Y h A c) (hv : Y.Live v) :
    ‖ring c v‖ ≲[W.sub] price Y * A * Y.yn v := by
  apply GBound.lintegral
  apply gbound_major_one.mpr
  majorize [hv.major, Y.unit] with x M m u
  by_cases z : Ev (c x = 0)
  · vgrow [z]
  have hx : Ev (x ∈ tsupport c) :=
    (ev_not.mpr z).mono fun e => subset_tsupport _ e
  have t : Ev (x 0 ≤ Y.δ) := by
    filter_upwards [hc.early, hx] with i g e using g x e
  vgrow [price_covers t, u (hc.here hx), m, (hc.slow x).value]

variable [CompleteSpace E]

lemma telescope {a D : ℝ} (hd : 0 < D) {v : X → E} (hv : Sound a v) {c : X → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ∀ x ∈ tsupport c, x 0 < a+1)
    {m n : ℕ} (hm : m ≤ n) :
    ∃ j ≤ n, ‖ring c (low D m v)‖ ≤ ‖ring c (low D n v)‖ +
      n * (D⁻¹ * ‖ring (pd 0 c) (low D j v)‖) := by
  obtain ⟨j, hj, h⟩ := (Finset.Iic n).exists_max_image
    (fun j => ‖ring (pd 0 c) (low D j v)‖) ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let F (k : ℕ) := ring c (low D k v)
  have t := dist_triangle (F m) (F n) 0
  rw [dist_zero_right, dist_zero_right, add_comm] at t
  refine ⟨j, Finset.mem_Iic.mp hj, t.trans (add_le_add le_rfl ?_)⟩
  apply le_trans (dist_le_Ico_sum_of_dist_le hm (d := fun _ =>
    D⁻¹ * ‖ring (pd 0 c) (low D j v)‖) ?_)
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    gcongr
    exact Nat.sub_le ..
  · intro k _ lt
    unfold F
    rw [ibp hd hv hc hs k, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    gcongr
    exact h _ (Finset.mem_Iic.mpr lt)

theorem recover (hv : Y.Live v) (pv : Y.yn v ≲[W.poly] 1)
    (dip : Y.yn (low Y.width (depth W) v) ≺[W.poly] 1)
    (hc : Test Y h A c) (hp : Ev (0 < h)) (hl : W.K⁻¹ ≺[W.sub] h) (hu : h ≲[W.sub] 1)
    (poly : A ≲[W.poly] 1) :
    ‖ring c v‖ ≺[W.poly] 1 := by
  let e : Hy ℝ := W.K⁻¹ / h
  have eh : e ≺[W.sub] 1 ∧ 1 ≲[W.poly] e := by unfold e; constructor <;> ugrow [hl, hu, W.props, W.sub_le]
  let f : Hy (ℕ → X → E) := fun n => low Y.width n v
  let B : Hy ℝ := |Y.yn v| + 1
  have boot (i : ℕ) {m : Hy ℕ} (hm : Ev (m ≤ depth W)) {c : Hy (X → ℝ)} {A : Hy ℝ}
      (hc : Test Y h A c) :
      ‖ring c (f m)‖ ≲[W.sub] price Y * A * B * e^i := by
    induction i generalizing m c A with
    | zero =>
      simp only [pow_zero, mul_one]
      have le : Ev (Y.yn (f m) ≤ Y.yn v) := by
        filter_upwards [Y.width_pos, hv, Y.fades] with i h s w using w.low_le h s _
      unfold B
      ugrow [le, hc.cost (hv.low_live m), Y.yn_nn (f m)]
    | succ i ih =>
      have sum : Ev (∃ j ≤ depth W, ‖ring c (f m)‖ ≤ ‖ring c (f (depth W))‖ +
          depth W * (Y.width⁻¹ * ‖ring (pd 0 c) (f j)‖)) := by
        filter_upwards [Y.width_pos, hv, hc.smooth, hc.early, Y.pos, Y.short_span, hm]
          with _ d s g t p l m
        exact telescope d s g (fun x h => lt_of_le_of_lt (t x h)
          (lt_trans (by unfold stop; linarith) l)) m
      obtain ⟨j, hj, b⟩ : ∃ j, _ := (ev_exists.mp sum).imp fun _ => ev_and.mp
      have u : 1 ≲[W.poly] e ^ (i+1) := by simpa using eh.2.pow (i+1)
      simp only [pow_succ] at u ⊢
      ugrow [b, hc.cost (hv.low_live (depth W)), dip, u, ih hj (hc.dt hp),
        depth_size W, W.props, Y.width_big, W.log_slim, W.slim_le, W.sub_le,
        show 1 ≲ B from by unfold B; ugrow [], show Ev (e = W.K⁻¹ / h) from .of_forall rfl]
  have p : price Y ≲[W.poly] 1 := by
    unfold price; ugrow [Y.weight_lower (x := tx Y.δ 0) (.of_forall le_rfl)]
  apply all_power eh.1 (y := price Y * A * B)
  · unfold B; ugrow [poly, pv, p]
  · intro i
    simpa only [f, low_zero, mul_comm] using boot i (m := 0) (.of_forall (Nat.zero_le _)) hc

theorem echo (hv : Y.Live v) (pv : Y.yn v ≲[W.poly] 1)
    (tiny : ∀ r : ℝ, Phase r → Y.yn (Y.hear r v) ≺[W.poly] 1)
    (hc : Test Y h A c) (hp : Ev (0 < h)) (hl : W.K⁻¹ ≺[W.sub] h) (hu : h ≲[W.sub] 1)
    (poly : A ≲[W.poly] 1) (θ : Hy ℝ) :
    ‖∫ x, (c x * Real.cos (W.K * x 0 + θ)) • v x‖ ≺[W.poly] 1 := by
  have phase (r : ℝ) (hr : Phase r) : ‖ring c (chime W.K r v)‖ ≺[W.poly] 1 := by
    apply recover (hv.chime r) (by ugrow [hv.chime_le r, pv]) _ hc hp hl hu poly
    change Y.yn (Y.pass r v) ≺[W.poly] 1
    ugrow [hv.both hr, tiny 0 (.inl rfl), tiny (π/2) (.inr rfl)]
  have e : Ev ((∫ x, (c x * Real.cos (W.K * x 0 + θ)) • v x) =
      Real.cos θ • ring c (chime W.K 0 v) - Real.sin θ • ring c (chime W.K (π/2) v)) := by
    filter_upwards [hv, hc.smooth] with _ hv hes
    have iv (r : ℝ) : Integrable (fun x => c x • chime W.K r v x) volume :=
      (hes.continuous.smul (hv.chime ..).cd.continuous).integrable_of_hasCompactSupport
        (hv.chime ..).cp.smul_left
    rw [ring, ring, ← integral_smul, ← integral_smul, ← integral_sub]
    · congr 1
      funext x
      rw [chime_eq, chime_eq, Real.cos_add, Real.cos_pi_div_two_sub,
        zero_sub, Real.cos_neg]
      simp only [smul_smul, ← sub_smul]
      congr 1
      ring
    · exact (iv _).smul _
    · exact (iv _).smul _
  have s : Ev (|Real.sin θ| ≤ 1 ∧ |Real.cos θ| ≤ 1) :=
    .of_forall ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  vgrow [s, e, phase 0 (.inl rfl), phase (π/2) (.inr rfl)]

/-! ## Putting a fixed box into the listening window

We wish to use a fixed-size box in radar coordinates. At this scale the
principal matrix is not exactly constant; it is close to flat with
infinitesimal conormal symbol error. The listening theorem works on
shrinking slabs. We thus fit the entire fixed box into such a slab by
magnifying the unit of length. It matters to do this sufficiently slowly:
all the conormal coefficient errors will still be infinitesimal, including
the lower order ones.
-/

end Bell
namespace Bell

open Stab.Laser.Focus.Yard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flatness of a coefficient in the fixed box. -/
def flat (W : Scale) (f : Hy (X → E)) : Prop :=
  ∀ x : Hy X, ∃ e : Hy ℝ, e ≺ 1 ∧ Magnify Budget.base 1 (rr W.K x) x e f

/-- Dilation for changing the unit of length. -/
def dil (r : ℝ) (f : X → E) (x : X) := f (r • x)

lemma grad_dil {f : X → E} (hf : Differentiable ℝ f) (r : ℝ) :
    grad (dil r f) = r • dil r (grad f) := by
  funext x i
  change pd _ (f ∘ (r • id)) x = r • pd _ f (r • x)
  have dr := differentiableAt_id (𝕜 := ℝ) (x := x)
  rw [pd_comp (hf _) (dr.const_smul _), pd_const_smul, pd_id, map_smul]
  rfl

lemma cd_dil {f : X → E} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (dil r f) :=
  hf.comp (by fun_prop)

lemma mag_dil {b : Budget} {s d A r : Hy ℝ} {x : Hy X} {f : Hy (X → E)}
    (hf : Magnify b (r*s) (r*d) (r • x) A f) :
    Magnify b s d x A (dil r f) := by
  apply hf.congr
  exact .of_forall (.of_forall fun v => by
    exact congrArg f (by ext i; cases i using Fin.cases <;>
      simp [zoom_apply, factor] <;> ring))

lemma rr_dil (K : ℝ) {r : ℝ} (hr : 0 < r) (x : X) :
    r * rr (K*r) x = rr K (r • x) := by
  have e : radius (r • x) = r * radius x := by
    change rad (r • sp x) = _
    rw [rad_smul, abs_of_pos hr]; rfl
  rw [rr, rr, e, mul_assoc, mul_inv_rev]
  field_simp

variable {W : Scale}

def slow (K r : ℝ) (n : ℕ) (f : X → E) : Prop := ∀ x : X,
  |jnorm n (f ∘ zoom r (rr K x) x) 0| ≤ r⁻¹

lemma flat.slow {f : Hy (X → E)} (hf : flat W f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Ev (slow W.K r n f) := by
  refine ev_forall.mpr fun x => ?_
  obtain ⟨e, q, k⟩ := hf x
  have km : Magnify Budget.base r (rr W.K x) x e f :=
    k.shrink (.of_forall one_ne_zero) (rr_ne W x) (by ugrow []) (by ugrow [])
  have z : jnorm n (f ∘ zoom r (rr W.K x) x) 0 ≺ 1 := by
    ugrow [show jnorm n (f ∘ zoom r (rr W.K x) x) 0 ≲[Budget.base] e from (km.jet n).bound, q]
  ugrow [z, hr]

lemma slow_dil {f : Hy (X → E)} (hf : Ev (ContDiff ℝ ∞ f)) {r : Hy ℝ} {n : Hy ℕ}
    (hn : Near atTop n) (hr : Ev (0 < r)) (s : Ev (slow W.K r n f)) (x : Hy X) :
    Magnify Budget.base 1 (rr (W.K*r) x) x r⁻¹ (dil r f) := by
  apply mag_dil
  let g : Hy (X → E) := f ∘ zoom (r*1) (r * rr (W.K*r) x) (r • x)
  have cg : Ev (ContDiffAt ℝ ∞ g 0) :=
    hf.mono fun h => (h.comp (cd_zoom ..)).contDiffAt
  refine ⟨fun j => ⟨cg.mono (fun h => h.of_le (by exact_mod_cast le_top (α := ℕ∞))), ?_⟩, fun _ => cg⟩
  have b : Ev (0 ≤ jnorm j g 0 ∧ jnorm j g 0 ≤ r⁻¹) := by
    filter_upwards [hn.tendsto.eventually (eventually_ge_atTop j), s, hr] with i l h p
    refine ⟨jnorm_nonneg .., (jnorm_mono l).trans ?_⟩
    unfold g
    rw [rr_dil W.K p, mul_one]
    exact (le_abs_self _).trans (h _)
  change jnorm j g 0 ≲[Budget.base] r⁻¹
  ugrow [b]

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "U" => I → ℝ

lemma flux_dil {p : X → Current E} (hp : Differentiable ℝ p) (r : ℝ) (x : X) :
    flux (dil r p) x = r • flux p (r • x) := by
  rw [flux_eq, flux_eq]
  change (∑ i, grad (dil r p) x i i) = _
  rw [grad_dil hp, Finset.smul_sum]
  rfl

lemma scale_wave {a : X → Mat 4 4} {b : X → Drift I} {v : X → U}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (r : ℝ) (x : X) :
    wc (divergenceForm (dil r a) (r • dil r b) 0) (dil r v) x =
      r^2 • wc (divergenceForm a b 0) v (r • x) := by
  have da := ha.differentiable (by decide)
  have dv := hv.differentiable (by decide)
  have cv := hv.of_le (show (2:ℕ∞ω) ≤ ∞ by decide)
  have gp : Differentiable ℝ (momentum a v) := fun _ => diff_momentum (da _) cv.contDiffAt
  have e : momentum (dil r a) (dil r v) = r • dil r (momentum a v) := by
    funext y
    rw [momentum, grad_dil dv, Pi.smul_apply, map_smul]
    rfl
  rw [divergence_eq ((cd_dil ha r).differentiable (by decide) _)
    (((cd_dil hv r).of_le (by decide)).contDiffAt), divergence_eq (da _) cv.contDiffAt,
    e, flux_scale, flux_dil gp, grad_dil dv]
  simp only [Pi.zero_apply, Matrix.zero_mulVec, add_zero, Pi.smul_apply, map_smul]
  rw [smul_apply, smul_smul, smul_smul, ← smul_add, smul_neg, pow_two]
  rfl

/-- A fixed box posed to the listening test.

Everything is in the fixed-box coordinates. The box fits in finite dimensions of
space-time, and `L` is fixed. Both solution and source are cut off; we listen only
up to `2L`. The source has an even lift in time.
-/
structure Resonator (W : Scale) (L : ℝ) (v : Hy (X → U)) where
  pos : 0 < L
  a : Hy (X → Mat 4 4)
  b : Hy (X → Drift I)
  f : Hy (X → U)
  F : Hy (ℝ → X → U)
  M : Hy ℝ
  asym : Ev (∀ x, (a x).IsSymm)
  smooth : Ev (ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b)
  principal : flat W (fun x => a x - eta 4)
  drift : flat W b
  wave : Ev (Past (2*L) (wc (divergenceForm a b 0) v) f)
  sound : Ev (Sound (-L) v ∧ Sound (-L) f)
  box {x : Hy X} : Ev (x ∈ tsupport v ∪ tsupport f) → ‖x‖ ≲ 1
  energy (x : Hy X) : ‖v x‖ ≲[W.poly] 1 ∧ ‖grad v x‖ ≲[W.poly] 1
  trace : Ev (∀ x : X, f x = F (W.K*x 0) x)
  parity : Ev (∀ θ : ℝ, F (θ+π) = F θ)
  poly : M ≲[W.poly] 1
  film (x : Hy X) : Film W x F M

variable {L : ℝ} {v : Hy (X → I → ℝ)}

structure Expansion (R : Resonator W L v) where
  n : Hy ℕ
  hn : Near atTop n
  r : Hy ℝ
  huge : Huge 0 r
  cheap : r ≐[W.sub] 1
  a : Ev (slow W.K r n (fun x => R.a x - eta 4))
  b : Ev (slow W.K r n R.b)

lemma Resonator.expand (R : Resonator W L v) : Nonempty (Expansion R) := by
  let ran (n : ℕ) : ℝ := n+1
  let p : Hy (ℕ → Prop) := fun n =>
    ran n ≤ Real.log W.K ∧
      slow W.K (ran n) n (fun x => R.a x - eta 4) ∧ slow W.K (ran n) n R.b
  have pn (n : ℕ) : Ev (p n) := by
    have pos : 0 < ran n := by unfold ran; positivity
    refine ev_and.mpr ⟨?_, ev_and.mpr ⟨R.principal.slow pos n, R.drift.slow pos n⟩⟩
    ugrow [log_big W, W.log_pos]
  obtain ⟨n, k, t⟩ := overspill p pn
  obtain ⟨le, e⟩ := ev_and.mp t
  have huge : Huge 0 (ran n) := by
    intro x h
    obtain ⟨y, h⟩ := std_zero_iff.mp h
    have z : Near (atTop : Filter ℝ) (Nat.cast n) := k.map tendsto_natCast_atTop_atTop
    filter_upwards [z.tendsto.eventually (eventually_gt_atTop y), h] with i l e
    rw [e]
    exact lt_trans l (lt_add_of_pos_right _ one_pos)
  rcases ev_and.mp e with ⟨a, b⟩
  exact ⟨⟨n, k, ran n, huge, by ugrow [le, huge.one_lt, W.log_slim, W.slim_le], a, b⟩⟩

namespace Expansion
variable {R : Resonator W L v} (z : Expansion R)

lemma shift :
    Huge 0 (W.K*z.r) ∧ Budget.poly 0 (W.K*z.r) = W.poly ∧ Budget.subpow 0 (W.K*z.r) = W.sub :=
  W.huge.scale_eq_of_same (by ugrow [W.K_pos, z.huge.pos])
    (show W.K*z.r ≐[W.sub] W.K from by ugrow [z.cheap])

def scale : Scale := ⟨W.K*z.r, z.shift.1⟩

lemma poly : z.scale.poly = W.poly := z.shift.2.1

lemma sub : z.scale.sub = W.sub := z.shift.2.2

def yard : Yard z.scale where
  δ := L / z.r
  time := fun x => x 0
  pos := by ugrow [R.pos, z.huge.pos]
  small := by ugrow [R.pos, z.huge.one_strict]
  large := by rw [z.sub]; ugrow [z.cheap, R.pos]
  clock x _ := by
    refine ⟨.of_forall (contDiff_apply ..).contDiffAt, ?_⟩
    have e (x : X) : grad (fun x : X => x 0) x = tx 1 0 := by
      ext i
      cases i using Fin.cases <;> simp [grad, pd, fderiv_apply]
    simp only [e]; exact Near.const _

lemma pos : Ev (0 < z.r) := z.huge.pos

lemma here {x : Hy X} (h : ‖z.r • x‖ ≲ 1) : z.yard.Here x := by
  change ‖x‖ ≲ L / z.r
  simp only [norm_smul, Real.norm_eq_abs] at h
  ugrow [h, R.pos, z.pos]

lemma live {f : Hy (X → E)} (hf : Ev (Sound (-L) f)) : z.yard.Live (dil z.r f) := by
  filter_upwards [hf, z.pos] with i s p
  refine ⟨cd_dil s.cd _, ?_, fun x h => ?_⟩
  · let H : X ≃ₜ X := Homeomorph.smulOfNeZero z.r p.ne'
    exact s.cp.comp_homeomorph H
  · apply s.start
    change _ < -(L / z.r) at h
    rw [← neg_div, lt_div_iff₀' p] at h
    exact h

lemma cost {f : Hy (X → E)} (hf : z.yard.Live f) (box : z.yard.Inside f)
    (bound : ∀ x : Hy X, ‖f x‖ ≲[W.poly] 1) :
    z.yard.yn f ≲[z.scale.poly] 1 := by
  rw [z.poly]
  apply hf.bound
  majorize [z.yard.unit] with x M m hx
  by_cases k : z.yard.Here x
  · ugrow [m k, z.yard.weight_le (ev_and.mp hx).1, bound x]
  · vgrow [box x k]

lemma principal : z.yard.Patient (dil z.r R.a) where
  cd := R.smooth.mono fun s => cd_dil s.1 _
  mag {x} _ := by
    have d : Magnify Budget.base 1 (rr z.scale.K x) x z.r⁻¹
        (fun y => dil z.r R.a y - eta 4) :=
      slow_dil (R.smooth.mono fun s => s.1.sub contDiff_const) z.hn z.pos z.a x
    have e : Magnify Budget.base 1 (rr z.scale.K x) x 1
        (fun y => dil z.r R.a y - eta 4 + eta 4) := by jgrow [d, z.huge.one_strict]
    simpa using e

lemma near (x : Hy X) : Ev ((dil z.r R.a x).IsSymm) ∧ ‖dil z.r R.a x - eta 4‖ ≺ 1 := by
  obtain ⟨e, p, q⟩ := R.principal (z.r • x)
  exact ⟨R.asym.mono fun h => h _, by unfold dil; ugrow [p, q.value]⟩

lemma drift : z.yard.Patient (z.r • dil z.r R.b) where
  cd := R.smooth.mono fun s => contDiff_const.smul (cd_dil s.2 _)
  mag {x} _ := by
    have d : Magnify Budget.base 1 (rr z.scale.K x) x z.r⁻¹ (dil z.r R.b) :=
      slow_dil (R.smooth.mono And.right) z.hn z.pos z.b x
    change Magnify _ _ _ _ _ (fun y => z.r • dil z.r R.b y)
    jgrow [d]

lemma wave : Ev (Past z.yard.stop
    (wc (divergenceForm (dil z.r R.a) (z.r • dil z.r R.b) 0) (dil z.r v))
    ((z.r^2) • dil z.r R.f)) := by
  filter_upwards [R.smooth, R.sound, R.wave, z.pos] with i sa sv q p
  intro x hx
  change _ < 2*(L / z.r) at hx
  rw [← mul_div_assoc, lt_div_iff₀' p] at hx
  rw [scale_wave sa.1 sv.1.cd, q _ hx]
  rfl

lemma h_cost : z.r * h z.scale ≲[W.sub] h W := by
  have g : Ev (z.scale.a^4 = (W.K*z.r)⁻¹) := z.scale.a_pow
  ugrow [h_size z.scale, h_size W, g, z.cheap, W.a_pow]

lemma mag_time {s t M : Hy ℝ} (hs : Ev (0 < s)) (ht : z.r*t ≲[W.sub] s)
    {x : Hy X} {f : Hy (X → E)} (hf : Magnify W.sub s 0 (z.r • x) M f) :
    Magnify z.scale.sub t 0 x M (dil z.r f) := by
  rw [z.sub]
  apply mag_dil
  simp only [mul_zero]
  let g : Hy (X → X) := fun y => ((z.r*t)/s) • y
  have j : SmoothJetAt W.sub 1 g 0 := by unfold g; jgrow [ht, sj_id_zero X]
  apply (j.comp_left (hf.congr_point (.of_forall (smul_zero _).symm))).congr
  filter_upwards [hs] with i p
  apply Eventually.of_forall
  intro y
  apply congrArg f
  ext k
  cases k using Fin.cases <;> simp [zoom_apply, factor, g, ← mul_assoc, mul_div_cancel₀ _ p.ne']

lemma repeats : z.yard.Repeats ((z.r^2) • dil z.r R.f) := by
  have pm : R.M ≲[z.scale.poly] 1 := by rw [z.poly]; exact R.poly
  apply Yard.repeats (g := fun θ y => (z.r^2) • dil z.r (R.F θ) y) pm
  · intro x _ θ
    have d := z.mag_time (h_size W).1 z.h_cost (R.film (z.r • x) θ)
    have c : z.r ≲[z.scale.sub] 1 := by rw [z.sub]; exact z.cheap.1
    jgrow [c, d]
  · intro x _ θ
    filter_upwards [R.parity] with i p
    rw [p]
  · intro x _
    filter_upwards [R.trace] with i h
    rw [Pi.smul_apply, dil, h, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    rfl

lemma solution : z.yard.Live (dil z.r v) := z.live (R.sound.mono And.left)

lemma off (x : Hy X) (hx : ¬z.yard.Here x) :
    Ev (z.r • x ∉ tsupport v ∧ z.r • x ∉ tsupport R.f) :=
  (ev_not.mpr (mt (fun q => z.here (R.box q)) hx)).mono fun h => not_or.mp h

lemma energy : z.yard.yn (dil z.r v) ≲[z.scale.poly] 1 :=
  z.cost z.solution
    (fun x hx => (z.off x hx).mono fun h => show v _ = _ from image_eq_zero_of_notMem_tsupport h.1)
    (fun _ => (R.energy _).1)

lemma energy_grad : z.yard.yn (grad (dil z.r v)) ≲[z.scale.poly] 1 := by
  have e (x : Hy X) : Ev (grad (dil z.r v) x = z.r • grad v (z.r • x)) := by
    filter_upwards [R.sound] with i s
    rw [grad_dil (s.1.cd.differentiable (by decide))]
    rfl
  apply z.cost z.solution.grad
  · intro x hx
    filter_upwards [z.off x hx, e x] with i h eq
    rw [eq]
    have q := notMem_tsupport_iff_eventuallyEq.mp h.1
    rw [show grad v (z.r • x) = 0 from funext fun i => q.pd_eq.trans pd_zero, smul_zero]
  · intro x
    vgrow [e x, (R.energy (z.r • x)).2, z.cheap, W.sub_le]

lemma source : z.yard.Live ((z.r^2) • dil z.r R.f) :=
  (z.live (R.sound.mono And.right)).mono fun s => s.smul _

lemma suppression (t : Hy ℝ) :
    z.yard.yn (z.yard.hear t ((z.r^2) • dil z.r R.f)) ≺[z.scale.poly] 1 := by
  have loc : z.yard.Inside ((z.r^2) • dil z.r R.f) := by
    intro x hx
    filter_upwards [z.off x hx] with i h
    rw [Pi.smul_apply, dil, image_eq_zero_of_notMem_tsupport h.2, smul_zero]
  refine z.repeats.suppressed z.source loc (z.cost z.source loc ?_) t
  intro x
  let y : Hy X := z.r • x
  have e : Ev (R.f y = R.F (W.K*y 0) y) := R.trace.mono fun h => h y
  change ‖(z.r^2) • R.f y‖ ≲[W.poly] 1
  vgrow [e, (R.film y (W.K*y 0)).value, R.poly, z.cheap, W.sub_le]

lemma unheard : ∀ r : ℝ, Phase r → z.yard.yn (z.yard.hear r (dil z.r v)) ≺[z.scale.poly] 1 := by
  have cp : z.yard.Patient (fun _ => (0 : Square I)) :=
    ⟨.of_forall contDiff_const, fun _ => JAt.const (by vgrow [])⟩
  exact Yard.unheard z.principal (fun x _ => z.near x) (z.drift.map advect)
    (cp.map FCalc.mulVec) (equation z.principal z.solution z.wave)
    z.solution z.energy z.energy_grad z.source (fun r => z.suppression r)

end Expansion

/-- Fixed-box listening theorem. -/
theorem Resonator.quiet (R : Resonator W L v) {c : Hy (X → ℝ)} {s M : Hy ℝ}
    (hp : Ev (0 < s)) (hl : W.K⁻¹ ≺[W.sub] s) (hu : s ≲[W.sub] 1) (poly : M ≲[W.poly] 1)
    (smooth : Ev (ContDiff ℝ ∞ c))
    (early : Ev (∀ x ∈ tsupport c, x 0 ≤ L))
    (here : ∀ x : Hy X, Ev (x ∈ tsupport c) → ‖x‖ ≲ 1)
    (slow : ∀ x : Hy X, Magnify W.sub s 0 x M c) (θ : Hy ℝ) :
    ‖∫ x, (c x * Real.cos (W.K * x 0 + θ)) • v x‖ ≺[W.poly] 1 := by
  obtain ⟨z⟩ := R.expand
  have loc : Ev (∀ x ∈ tsupport (dil z.r c), z.r • x ∈ tsupport c) := by
    refine .of_forall fun [_] x hx => ?_
    contrapose! hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have t : ContinuousAt (fun y => z.r • y) x := by fun_prop
    exact (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto t
  have tc : Test z.yard s M (dil z.r c) := by
    refine ⟨smooth.mono (fun h => cd_dil h _), ?_, ?_, fun _ =>
      z.mag_time hp (by ugrow [z.cheap]) (slow _)⟩
    · filter_upwards [z.pos, early, loc] with i p e l
      exact fun x hx => (le_div_iff₀' p).mpr (e _ (l _ hx))
    · intro x hx
      apply z.here
      apply here
      filter_upwards [loc, hx] with i l hx using l x hx
  have h : z.scale.K⁻¹ ≺[z.scale.sub] s := by
    rw [z.sub]
    change (W.K*z.r)⁻¹ ≺[W.sub] s
    ugrow [hl, z.cheap]
  have q := echo z.solution z.energy z.unheard tc hp h (by rwa [z.sub]) (by rwa [z.poly]) θ
  rw [z.poly] at q
  let g : Hy (X → U) := fun x => (c x * Real.cos (W.K * x 0 + θ)) • v x
  change ‖∫ x, g x‖ ≺[W.poly] 1
  have d : ‖∫ x, g (z.r • x)‖ ≺[W.poly] 1 := by
    simp only [g, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact q
  simp only [Measure.integral_comp_smul, norm_smul, Real.norm_eq_abs, abs_abs] at d
  have a := z.cheap.2.pow (Module.finrank ℝ X)
  have b := z.cheap.1.pow (Module.finrank ℝ X)
  simp only [one_pow] at a b
  ugrow [d, a, b, W.sub_le]

end Bell

end

/-! # Preparing a fixed box

We use `Bell` on a field cut off in a small patch. This section works with
data in physical coordinates, with a coordinate change to listening (radar)
coordinates. These coordinates have bounded Jacobians but can have high
derivatives near the axis. We need them sharp only to read off the carrier
and to see flatness in the precise conormal sense used by `Yard`.

The spatial and early cutoffs must rise in a zone where the field is
controlled to high orders; we ask for that control in physical coordinates.
It's important we do *not* have to chase high spatial derivatives of the
coordinate change there. We can cut first, preserving time parity up to
slow noise; the operator in divergence form pulls to the radar patch and
is very nearly flat.
-/

open Ultra WJ Stab.Laser Stab.Laser.Focus Turn
open Set Filter MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I] {W : Scale} {L : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinitesimal in conormal scales. -/
def Softly (W : Scale) (y : Hy X) (f : Hy (X → E)) : Prop :=
  ∃ e : Hy ℝ, e ≺ 1 ∧ Magnify Budget.base 1 (rr W.K y) y e f

structure Alcove (I : Type) where
  χ : Hy (X → X)
  κ : Hy (X → X)
  s : Hy ℝ
  a : Hy (X → Mat 4 4)
  b : Hy (X → Drift I)
  u : Hy (X → U I)
  m : Hy (X → ℝ)
  B : Hy (X × ℝ → U I)

namespace Alcove

def porch : Set X := {y | ‖y‖ < 0.05}

variable [DecidableEq I]
variable (Z : Alcove I)

def wall : Hy (Set X) := Z.χ '' porch

def floor : Hy (Set X) := porch ∩ Z.χ ⁻¹' tsupport Z.m

def chop : Hy (X → U I) := Z.m • Z.u

/-- The non-lifted part of the source, after chopping. -/
def noise : Hy (X → U I) := fun x =>
  wc (divergenceForm Z.a Z.b 0) Z.chop x - Z.m x • Z.B (x, 0)

/-- Coefficient and chart hypotheses, through the patch. -/
structure Walls (W : Scale) (y : Hy X) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ Z.a (Z.χ y) ∧ ContDiffAt ℝ ∞ Z.b (Z.χ y))
  sym : Ev (Z.a (Z.χ y)).IsSymm
  flat : Softly W y (fun z => pullA Z.s Z.χ Z.a z - eta 4)
  drift : Softly W y (pullB Z.s Z.χ Z.b)
  map : Magnify W.sub 1 (rr W.K y) y 1 (fun z => Z.χ z - Z.χ y)
  grad : Magnify W.sub 1 (rr W.K y) y 1 (grad Z.χ)

/-- Source hypotheses, through the listening window. -/
structure Hits (W : Scale) (A : Hy ℝ) (y : Hy X) : Prop where
  noise : SJ W.sub A Z.noise (Z.χ y)
  even : Ev (∀ θ : ℝ, Z.B (Z.χ y, θ+π) = Z.B (Z.χ y, θ))
  demod (θ : Hy ℝ) : Magnify W.sub (h W) 0 y A (fun z => Z.B (Z.χ z, θ - W.K*z 0))

structure Holds (W : Scale) (L : ℝ) (A : Hy ℝ) : Prop where
  pos : 0 < L
  patch : Ev (Patch porch Z.wall Z.χ Z.κ)
  s : Z.s ≲[W.sub] 1
  sm : Sm Z.u
  sm_m : Sm Z.m
  compact : Ev (HasCompactSupport Z.m)
  supp : Ev (tsupport Z.m ⊆ Z.wall)
  floor : Ev (∀ y ∈ Z.floor, ‖y‖ ≤ 0.035 ∧ -L < y 0)
  jet (y : Hy X) : Ev (y ∈ Z.floor) → SJ W.sub 1 Z.m (Z.χ y)
  cost (y : Hy X) : Ev (y ∈ Z.floor) → ‖Z.u (Z.χ y)‖ ≲[W.poly] 1 ∧ ‖grad Z.u (Z.χ y)‖ ≲[W.poly] 1
  walls (y : Hy X) : Ev (y ∈ porch) → Z.Walls W y
  poly : A ≲[W.poly] 1
  hits (y : Hy X) : Ev (y ∈ Z.floor ∧ y 0 ≤ 2.5 * L) → Z.Hits W A y

/-! ## The listening field -/

def pad : ContDiffBump (0 : X) := ⟨0.04, 0.045, by norm_num, by norm_num⟩

def late (L : ℝ) (y : X) := Real.smoothTransition ((2.5 * L - y 0) / (0.5 * L))

def ceiling : Hy (X → Mat 4 4) := fun y => eta 4 + pad y • (pullA Z.s Z.χ Z.a y - eta 4)

def side : Hy (X → Drift I) := fun y => pad y • pullB Z.s Z.χ Z.b y

def tone : Hy (X → U I) := fun y => pad y • Z.chop (Z.χ y)

def pulse : Hy (X → U I) := wc (divergenceForm Z.ceiling Z.side 0) Z.tone

def source (L : ℝ) : Hy (X → U I) := fun y => late L y • Z.pulse y

def lift (W : Scale) (L : ℝ) : Hy (ℝ → X → U I) :=
  fun θ y => late L y • (Z.pulse y + pad y • vol Z.s Z.χ y • Z.m (Z.χ y) •
    (Z.B (Z.χ y, θ-W.K*y 0) - Z.B (Z.χ y, 0)))

lemma late_cd : ContDiff ℝ ∞ (late L) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_apply ..)).div_const _)

lemma late_on (p : 0 < L) {y : X} (h : y 0 ≤ 2*L) : late L y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))

lemma late_off (p : 0 < L) {y : X} (h : 2.5*L < y 0) : late L =ᶠ[𝓝 y] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds h)] with z g
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g.le) (by positivity))

lemma pad_on {y : X} (h : ‖y‖ ≤ 0.035) : (pad : X → ℝ) =ᶠ[𝓝 y] 1 := by
  have k : ‖y‖ < pad.rIn := h.trans_lt (by norm_num [pad])
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds k)] with z g
  exact pad.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact g.le)

lemma pad_off {y : X} (h : y ∉ porch) : (pad : X → ℝ) =ᶠ[𝓝 y] 0 := by
  rw [← notMem_tsupport_iff_eventuallyEq, pad.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
  exact fun k => h (k.trans_lt (by norm_num [pad]))

lemma pad_sm {f : X → E} (d : ∀ y ∈ porch, ContDiffAt ℝ ∞ f y) :
    ContDiff ℝ ∞ (fun y => pad y • f y) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases h : y ∈ porch
  · exact pad.contDiff.contDiffAt.smul (d y h)
  refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
  filter_upwards [pad_off h] with z e
  rw [e, Pi.zero_apply, zero_smul]

variable {y : Hy X}

lemma price (hy : Ev (y ∈ porch)) : ‖y‖ ≲ 1 := by
  change Ev (‖y‖ < 0.05) at hy
  ugrow [hy]

lemma porch_jet (hy : Ev (y ∈ porch)) {f : X → E} (d : ContDiff ℝ ∞ f) (b : Budget) :
    SJ b 1 f y :=
  .of_compact (isCompact_closedBall 0 0.05) (fun _ _ => d.contDiffAt) (hy.mono fun h =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (show ‖y‖ < _ from h).le))

lemma porch_rr (hy : Ev (y ∈ porch)) (W : Scale) : rr W.K y ≲ 1 := by
  have g : ‖sp y‖ ≲ 1 := by
    have e : Ev (‖sp y‖ ≤ ‖y‖) := .of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => norm_le_pi_norm y i.succ)
    ugrow [price hy, e]
  ugrow [g, size_radius y, rr_size W y, W.K_sub]

lemma pad_flat {f : Hy (X → E)} (h : ∀ y : Hy X, Ev (y ∈ porch) → Softly W y f) :
    Bell.flat W (fun y => pad y • f y) := by
  intro y
  by_cases p : Ev (y ∈ porch)
  · obtain ⟨e, k, d⟩ := h y p
    refine ⟨e, k, ?_⟩
    have m := Magnify.of_sj (porch_jet p pad.contDiff Budget.base) (.refl 1)
      (show rr W.K y ≲[Budget.base] 1 from by ugrow [porch_rr p W])
    simpa only [one_mul] using m.smul d
  · refine ⟨0, by ugrow [], Magnify.local_eq (u := fun _ => 0) JAt.zero ?_⟩
    filter_upwards [ev_not.mpr p] with i p
    filter_upwards [pad_off p] with z k
    simp [k]

namespace Holds
open scoped FilterAll
variable {Z} {A : Hy ℝ} (ok : Z.Holds W L A)
include ok

lemma flat : Bell.flat W (fun y => Z.ceiling y - eta 4) := by
  simp only [ceiling, add_sub_cancel_left]
  exact pad_flat fun y hy => (ok.walls y hy).flat

lemma drift : Bell.flat W Z.side :=
  pad_flat fun y hy => (ok.walls y hy).drift

lemma asym : Ev (∀ y, (Z.ceiling y).IsSymm) := by
  have m : (eta 4).IsSymm := by simp [eta, Matrix.IsSymm]
  refine ev_forall.mpr fun y => ?_
  by_cases p : Ev (y ∈ porch)
  · filter_upwards [(ok.walls y p).sym] with i s
    exact m.add (((pull_symm s).sub m).smul _)
  · filter_upwards [ev_not.mpr p] with i p
    rw [ceiling, (pad_off p).eq_of_nhds, Pi.zero_apply, zero_smul, add_zero]
    exact m

lemma smooth : Ev (ContDiff ℝ ∞ Z.ceiling ∧ ContDiff ℝ ∞ Z.side) := by
  have d : Ev (∀ y ∈ porch, ContDiffAt ℝ ∞ Z.a (Z.χ y) ∧ ContDiffAt ℝ ∞ Z.b (Z.χ y)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (ok.walls y h).smooth
  filter_upwards [ok.patch, d] with i p d
  exact ⟨contDiff_const.add (pad_sm fun y h => (p.A_cd h (d y h).1).sub contDiffAt_const),
    pad_sm fun y h => p.B_cd h (d y h).2⟩

lemma chop_sm : Sm Z.chop := filter_all _ => (¡ok.sm_m).smul ¡ok.sm

lemma tone_sm : Sm Z.tone :=
  filter_all _ => pad_sm fun _ h => (¡ok.chop_sm).contDiffAt.comp _ ((¡ok.patch).cd _ h)

lemma source_sm : Sm (Z.source L) :=
  filter_all _ => late_cd.smul (smooth_wave (¡ok.smooth).1 (¡ok.smooth).2 ¡ok.tone_sm)

lemma wave : Ev (Past (2*L) Z.pulse (Z.source L)) :=
  .of_forall fun y h => by rw [source, late_on ok.pos h.le, one_smul]

lemma floor_cp : Ev (IsCompact Z.floor) := by
  filter_upwards [ok.patch, ok.supp, ok.compact] with i p h k
  rw [Alcove.floor, ← p.kernel h]
  exact k.image_of_continuousOn fun _ a =>
    (p.cd' _ (h a)).continuousAt.continuousWithinAt

omit ok [Fintype I] [DecidableEq I] in
lemma edge [UIdx] {y : X} (h : y ∉ Z.floor) : pad y = 0 ∨ Z.m (Z.χ y) = 0 := by
  by_cases p : y ∈ porch
  · exact Or.inr (image_eq_zero_of_notMem_tsupport fun z => h ⟨p, z⟩)
  · exact Or.inl (pad_off p).eq_of_nhds

lemma tone_supp : Ev (tsupport Z.tone ⊆ Z.floor) := by
  filter_upwards [ok.floor_cp] with i k
  refine closure_minimal (fun y n => by_contra fun h => n ?_) k.isClosed
  rcases edge h with h|h <;> simp [tone, chop, h]

lemma pulse_supp : Ev (tsupport Z.pulse ⊆ Z.floor) :=
  ok.tone_supp.mono fun k => tsupp fun _ h => wc_silent (cast_off k h) _

lemma source_supp : Ev (tsupport (Z.source L) ⊆ Z.floor) :=
  ok.pulse_supp.mono fun k => tsupp fun _ h =>
    (cast_off k h).mono fun y e => by rw [source, e, Pi.zero_apply, smul_zero]

lemma lift_supp : Ev (∀ θ, tsupport (Z.lift W L θ) ⊆ Z.floor) := by
  filter_upwards [ok.pulse_supp, ok.floor_cp] with i p k θ
  refine closure_minimal (fun y n => by_contra fun h => n ?_) k.isClosed
  rw [lift, (cast_off p h).eq_of_nhds]
  rcases edge h with h|h <;> simp [h]

lemma sound_of {f : Hy (X → E)} (d : Sm f) (k : Ev (tsupport f ⊆ Z.floor)) :
    Ev (Sound (-L) f) := by
  filter_upwards [ok.floor_cp, ok.floor, d, k] with i p h d k
  exact ⟨d, p.of_isClosed_subset (isClosed_tsupport _) k, fun y hy =>
    image_eq_zero_of_notMem_tsupport fun n => hy.not_ge (h y (k n)).2.le⟩

omit ok in
lemma trace : Ev (∀ y : X, Z.source L y = Z.lift W L (W.K * y 0) y) :=
  .of_forall fun y => by simp [source, lift]

lemma parity : Ev (∀ θ : ℝ, Z.lift W L (θ+π) = Z.lift W L θ) := by
  have e : Ev (∀ y : X, y ∈ Z.floor ∧ y 0 ≤ 2.5 * L → ∀ θ : ℝ,
      Z.B (Z.χ y, θ+π) = Z.B (Z.χ y, θ)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (ok.hits y h).even
  filter_upwards [e, ok.lift_supp] with i e k θ
  funext y
  by_cases s : y ∈ Z.floor
  · by_cases g : y 0 ≤ 2.5 * L
    · rw [lift, lift, add_sub_right_comm, e y ⟨s, g⟩]
    · simp [lift, (late_off ok.pos (lt_of_not_ge g)).eq_of_nhds]
  · rw [(cast_off (k _) s).eq_of_nhds, (cast_off (k _) s).eq_of_nhds]

lemma on (hy : Ev (y ∈ Z.floor)) : Ev ((pad : X → ℝ) =ᶠ[𝓝 y] 1) :=
  filter_all _ => pad_on ((¡ok.floor) _ ¡hy).1

lemma tone_germ (hy : Ev (y ∈ Z.floor)) : Ev (Z.tone =ᶠ[𝓝 y] Z.chop ∘ Z.χ) := by
  filter_upwards [ok.on hy] with i h
  filter_upwards [h] with z hz
  rw [tone, hz, Pi.one_apply, one_smul]; rfl

lemma pulse_germ (hy : Ev (y ∈ Z.floor)) :
    Ev (Z.pulse =ᶠ[𝓝 y] fun z =>
      vol Z.s Z.χ z • wc (divergenceForm Z.a Z.b 0) Z.chop (Z.χ z)) := by
  filter_upwards [ok.on hy, ok.patch, (ok.walls y (hy.mono fun h => h.1)).smooth, ok.tone_germ hy,
    ok.chop_sm, hy] with i h p d g c m
  filter_upwards [h.eventuallyEq_nhds, g.eventuallyEq_nhds, p.open_src.mem_nhds m.1,
    (p.cd y m.1).continuousAt.eventually (diff_near d.1)] with z q e k a
  rw [pulse, ← (p.prop k).1.wave a (c.contDiffAt.of_le (by decide))]
  refine wave_eq ?_ ?_ e
  · filter_upwards [q] with w l; rw [ceiling, l, Pi.one_apply, one_smul, add_sub_cancel]
  · rw [side, q.eq_of_nhds, Pi.one_apply, one_smul]

lemma lift_germ (hy : Ev (y ∈ Z.floor)) (θ : Hy ℝ) :
    Ev (Z.lift W L θ =ᶠ[𝓝 y] fun z => late L z • vol Z.s Z.χ z •
      (Z.noise (Z.χ z) + Z.m (Z.χ z) • Z.B (Z.χ z, θ-W.K*z 0))) := by
  filter_upwards [ok.pulse_germ hy, ok.on hy] with i e h
  filter_upwards [e, h] with z j k
  rw [lift, j, k, Pi.one_apply, one_smul, ← smul_add, smul_sub, ← add_sub_assoc,
    add_sub_right_comm, noise]

omit ok in
lemma time {f : Hy (X → E)} {B r : Hy ℝ}
    (m : Magnify W.sub 1 (rr W.K y) y B f) (k : r ≲[W.sub] 1) :
    Magnify W.sub r 0 y B f :=
  m.shrink (.of_forall one_ne_zero) (rr_ne W y) k (by ugrow [])

lemma density (hy : Ev (y ∈ porch)) :
    Magnify W.sub 1 (rr W.K y) y 1 (Turn.jac Z.χ) := by
  apply Turn.jac_bound (f := zoom 1 (rr W.K y) y)
  · simp only [zoom_zero]
    exact filter_all _ => ((¡ok.patch).prop ¡hy).1
  · have j := (ok.walls y hy).grad
    exact .pi fun i => .pi fun k => by
      simp only [Function.comp_apply, jacmat_apply]
      exact (j.apply k).apply i

lemma play (hy : Ev (y ∈ porch)) {f : Hy (X → E)} {B r : Hy ℝ}
    (j : SJ W.sub B f (Z.χ y)) (k : r ≲[W.sub] 1) :
    Magnify W.sub r 0 y B (fun z => f (Z.χ z)) := by
  apply JAt.comp_centered (f := Z.χ ∘ zoom r 0 y)
  · simpa only [Function.comp_apply, zoom_zero]
  · simp only [Function.comp_apply, zoom_zero]
    exact time (ok.walls y hy).map k

lemma film (y : Hy X) : Film W y (Z.lift W L) A := by
  intro θ
  by_cases m : Ev (y ∈ Z.floor)
  · by_cases g : Ev (y 0 ≤ 2.5*L)
    · have t := ok.hits y (m.and g)
      have p := m.mono fun y => y.1
      have k : h W ≲[W.sub] 1 := by ugrow [h_size W]
      have l := Magnify.of_sj (porch_jet p (late_cd (L := L)) W.sub) k
        (show (0 : Hy ℝ) ≲[W.sub] 1 from by ugrow [])
      apply Magnify.local_eq (h := ok.lift_germ m θ)
      unfold vol
      fjgrow [l, time (ok.density p) k, ok.s, t.demod θ, ok.play p t.noise k, ok.play p (ok.jet y m) k]
    · apply Magnify.local_eq (u := fun _ => 0) JAt.zero
      filter_upwards [ev_not.mpr g] with i n
      filter_upwards [late_off ok.pos (lt_of_not_ge n)] with z e
      rw [lift, e, Pi.zero_apply, zero_smul]
  · exact Magnify.local_eq (u := 0) JAt.zero (filter_all _ => cast_off ((¡ok.lift_supp) θ) ¡(ev_not.mpr m))

omit ok [DecidableEq I] in
lemma chain {χ : X → X} {f : X → U I} {y : X}
    (hf : DifferentiableAt ℝ f (χ y)) (h : DifferentiableAt ℝ χ y) :
    grad (f ∘ χ) y = raise (FCalc.ofMat (grad χ y)) (grad f (χ y)) := by
  funext i
  rw [raise_apply]
  change pd i (f ∘ χ) y = ∑ j, pd i χ y j • (fderiv ℝ f (χ y)) (Pi.single j 1)
  simp only [pd_comp hf h, ← map_smul, ← map_sum]
  apply congrArg (fderiv ℝ f _)
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma energy (y : Hy X) : ‖Z.tone y‖ ≲[W.poly] 1 ∧ ‖grad Z.tone y‖ ≲[W.poly] 1 := by
  by_cases m : Ev (y ∈ Z.floor)
  · have p := m.mono fun h => h.1
    have e₀ : Ev (Z.tone y = Z.m (Z.χ y) • Z.u (Z.χ y)) :=
      (ok.tone_germ m).mono fun e => e.eq_of_nhds
    have e₁ : Ev (grad Z.tone y = raise (FCalc.ofMat (grad Z.χ y))
        (Z.m (Z.χ y) • grad Z.u (Z.χ y) + FCalc.outer (grad Z.m (Z.χ y)) (Z.u (Z.χ y)))) := by
      filter_upwards [ok.tone_germ m, p, ok.chop_sm, ok.sm_m, ok.sm, ok.patch] with i e h c g d k
      rw [grad_congr e, chain (c.differentiable (by decide) _) (k.prop h).1.df]
      exact congrArg _ (grad_smul (g.differentiable (by decide) _) (d.differentiable (by decide) _))
    have j := ok.jet y m
    have b := (ok.walls y p).grad.value
    have ⟨u, v⟩ := ok.cost y m
    exact ⟨by vgrow [e₀, u, j.val, W.sub_le], by vgrow [e₁, u, v, b, j.val, j.grad.val, W.sub_le]⟩
  · have e : Ev (Z.tone y = 0 ∧ grad Z.tone y = 0) := by
      filter_upwards [ev_not.mpr m, ok.tone_supp] with i n k
      have g := cast_off k n
      exact ⟨g.eq_of_nhds, (grad_silent g).eq_of_nhds⟩
    exact ⟨by vgrow [e.mono fun h => h.1], by vgrow [e.mono fun h => h.2]⟩

def bell (ok : Z.Holds W L A) : Bell.Resonator W L Z.tone where
  pos := ok.pos
  a := Z.ceiling
  b := Z.side
  f := Z.source L
  F := Z.lift W L
  M := A
  asym := ok.asym
  smooth := ok.smooth
  principal := ok.flat
  drift := ok.drift
  wave := ok.wave
  sound := (ok.sound_of ok.tone_sm ok.tone_supp).and (ok.sound_of ok.source_sm ok.source_supp)
  box h := price (by
    filter_upwards [h, ok.tone_supp, ok.source_supp] with i h s t
    exact (union_subset s t h).1)
  energy := ok.energy
  trace := trace
  parity := ok.parity
  poly := ok.poly
  film := ok.film

/-- Pairing in physical coordinates. Tests may have arbitrary spatial
dependence; only time modulations must be slow in listening coordinates. -/
theorem quiet {r M : Hy ℝ} {c : Hy (X → ℝ)}
    (hp : Ev (0 < r)) (p : Pitch W r) (poly : M ≲[W.poly] 1)
    (sc : Sm c) (cp : Ev (HasCompactSupport c))
    (seat : Ev (∀ x ∈ tsupport c, Z.m x = 1 ∧ Z.κ x 0 ≤ L))
    (slow : ∀ y : Hy X, Ev (y ∈ porch ∧ Z.χ y ∈ tsupport c) →
      Magnify W.sub r 0 y M (c ∘ Z.χ)) (θ : Hy ℝ) :
    ‖sound Z.u (fun x => W.K * Z.κ x 0) c θ‖ ≺[W.poly] 1 := by
  let φ : Hy (X → ℝ) := fun y => W.K * y 0
  let ψ : Hy (X → ℝ) := φ ∘ Z.κ
  have i : Ev (tsupport c ⊆ tsupport Z.m) :=
    seat.mono fun g x h => subset_tsupport _ (ne_zero_of_eq_one (g x h).1)
  have h : Ev (Receiver porch Z.wall Z.χ Z.κ φ ψ c) := by
    filter_upwards [ok.patch, i, ok.supp, sc, cp] with j k i t s b
    have d : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_apply ..)
    exact ⟨k, s, b, i.trans t, fun x m => d.contDiffAt.comp _ (k.cd' _ (t (i m))),
      fun _ _ _ => d.contDiffAt⟩
  refine tune h (ok.tone_sm.mono fun d => d.continuous) ?_ ?_ θ
  · filter_upwards [ok.floor, seat, i] with j f s i y m g
    rw [tone, chop, (pad_on (f y ⟨m, i g⟩).1).eq_of_nhds]
    simp [(s _ g).1]
  · intro z t
    refine ok.bell.quiet hp p.large p.small poly (h.mono fun h => h.mix_cd z) ?_ ?_ ?_ t
    · filter_upwards [h, seat] with j h s y m
      have ⟨k, n⟩ := h.mix_supp _ m
      simpa only [h.left k] using (s _ n).2
    · exact fun y hy => price (filter_all _ => ((¡h).mix_supp _ ¡hy).1)
    · intro y
      by_cases m : Ev (y ∈ tsupport (mix porch Z.χ φ ψ c z))
      · have g : Ev (y ∈ porch ∧ Z.χ y ∈ tsupport c) := filter_all _ => (¡h).mix_supp _ ¡m
        have d := time (ok.density (g.mono fun h => h.1)) p.small
        have l : Ev (|Real.cos z| ≤ 1) := .of_forall (Real.abs_cos_le_one _)
        apply Magnify.local_eq (u := fun w => Turn.jac Z.χ w * c (Z.χ w) * Real.cos z)
        · have b : Magnify W.sub r 0 y M (fun w => c (Z.χ w)) := slow _ g
          fjgrow [b, d, l]
        · filter_upwards [g, h] with j m h
          filter_upwards [h.mix_germ z m.1, h.open_src.mem_nhds m.1] with w e k
          rw [e]
          simp [ψ, h.left k]
      · exact Magnify.local_eq (u := 0) JAt.zero
          ((ev_not.mpr m).mono fun g => notMem_tsupport_iff_eventuallyEq.mp g)

end Holds

lemma smooth_noise {A : Hy ℝ} {f : Hy (X → U I)} {x : Hy X}
    (eq : Ev (wc (divergenceForm Z.a Z.b 0) Z.u =ᶠ[𝓝 x] fun z => f z + Z.B (z, 0)))
    (slow : SJ W.sub A f x) (mark : SJ W.sub 1 Z.m x)
    (alt : Ev (Z.m =ᶠ[𝓝 x] 1) ∨
      (SJ W.sub 1 Z.a x ∧ SJ W.sub 1 Z.b x ∧ SJ W.sub A Z.u x)) :
    SJ W.sub A Z.noise x := by
  rcases alt with h | ⟨a, b, u⟩
  · refine slow.congr ?_
    filter_upwards [eq, h] with i e h
    filter_upwards [e, h.eventuallyEq_nhds] with z k g
    have q : Z.chop =ᶠ[𝓝 z] Z.u := by
      filter_upwards [g] with y p
      simp [chop, p]
    rw [noise, wc_congr rfl q, k, g.eq_of_nhds, Pi.one_apply, one_smul, add_sub_cancel_right]
  · let Q : Hy (X → LC I ℝ) := divergenceForm Z.a Z.b 0
    have l : SJ W.sub 1 Q x := by
      unfold Q divergenceForm
      simp only [Pi.zero_apply]
      fjgrow [a, a.grad, b]
    have r : SJ W.sub A Z.chop x := by simpa only [one_mul] using! mark.smul u
    have j : SJ W.sub A (fun z => wc Q Z.chop z - Z.m z • (wc Q Z.u z - f z)) x := by
      unfold wc
      fjgrow [r.j2, u.j2, mark, l, slow]
    apply j.congr
    filter_upwards [eq] with i k
    filter_upwards [k] with z e
    unfold Q
    rw [noise, e, add_sub_cancel_left]

end Alcove

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
