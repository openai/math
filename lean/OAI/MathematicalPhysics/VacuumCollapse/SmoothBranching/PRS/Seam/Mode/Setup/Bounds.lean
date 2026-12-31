module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup.Chart
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Estimates for gas moments and transport (mode test)

PRS I.D.5. Even before proving uniqueness, we need to control traces
of fluxes through the horizon y = c. All gas perturbations here are
bounded on the relevant arcs by a simple backwards damping estimate.
The worst moment (j = -2) may then be estimated with loss a power of
the potential less than one, thanks to a corresponding gain for the
background gas. This also suffices to handle a Volterra problem,
even one with two opposite integration directions.

* `envelope`: background gas bounded by z^b, b>1; source coefficients bounded.
* `Solution.backward`: trace bounded by M if source and endpoint bounded by M.
  Indeed the integrating factor has size derivative negative enough to
  dominate the weighted source term. `Solution.propagate` also allows
  forward moves (then need an arc length bound in Vlasov time).
* `Solution.bounded`: rough L∞ bound, transporting backwards from a bridge level.
* `majorant`, `Solution.weighted_cont`: trading powers of q for powers of z,
  get continuity of the weighted worst moment q δD.
* `radial`: pointwise, |q|^(loss) |state'| bounded by state + gas L∞.
  The loss exponent is less than one.
* `Solution.{bridge_unique,flank_unique}`: given zero state at a level and
  zero gas trace at a section (at that level in the bridge case, or at turns
  in the flank case), bound gas by state sup on prefixes. Gronwall on the
  respective open regions gives zero.
* `boundary`: given zero perturbation at the horizon and zero negative-packet
  trace at a cut just beyond, bound gas by state sup between horizon and cut.
  Thus integrating the radial bound, that sup must vanish for sufficiently
  short such intervals. Then ordinary bridge uniqueness applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Interval FastInstances

open Sphere

variable (s : Setup) {y z e : ℝ}

def exponent : ℝ := s.p.b s.i

lemma exponent_gt : 1 < s.exponent :=
  (one_lt_inv₀ (s.valid.κ_pos _)).mpr ((s.valid.live _).mp s.live)

/-- Bounds up to the horizon, on the positive z side. -/
structure Envelope (B y z : ℝ) : Prop where
  gas : |s.r.f y z| ≤ B * z ^ s.exponent
  fy : |Pair.fy s.r y z| ≤ B
  fz : |z * Pair.fz s.r y z| ≤ B

lemma Envelope.mono {s : Setup} {B B'} (h : s.Envelope B y z) (hz : 0 < z) (b : B ≤ B') :
    s.Envelope B' y z :=
  ⟨h.gas.trans (mul_le_mul_of_nonneg_right b (by positivity)), h.fy.trans b, h.fz.trans b⟩

lemma tail_id (hz : z ∈ Ioc 0 1) (he : |e| ∈ packet) (h : s.E y z = e) :
    s.r.q y ≠ 0 ∧ Pair.zTail (s.r.q y) |e| = z := by
  rw [(s.E_iff hz.1).mp h, Pair.zTail, sq_abs,
    show e^2 + 2 * (z^2/2 - e*z) = (e-z)^2 by ring, Real.sqrt_sq_eq_abs]
  rcases abs_cases e with ⟨p, _⟩|⟨p, _⟩
  · rw [p] at he ⊢
    rw [abs_of_pos (by linarith only [he.1, hz.2] : 0 < e-z), sub_sub_cancel, abs_of_pos hz.1]
    exact ⟨ne_of_lt (by nlinarith only [hz.1, hz.2, he.1]), rfl⟩
  · rw [p] at he ⊢
    rw [abs_of_neg (by linarith only [he.1, hz.1] : e-z < 0),
      show -e - -(e-z) = -z by ring, abs_neg, abs_of_pos hz.1]
    exact ⟨ne_of_gt (by nlinarith only [hz.1, he.1]), rfl⟩

lemma envelope_near : ∃ B, ∀ᶠ y in 𝓝 s.c, ∀ z ∈ Ioc 0 1, s.r.f y z ≠ 0 →
    s.Envelope B y z := by
  obtain ⟨A, h⟩ := (s.valid.tail s.i).bound
  refine ⟨max (|A| * 6000 ^ s.exponent) |A|, ?_⟩
  have small : ∀ᶠ y in 𝓝 s.c, |s.r.q y| ≤ 1 :=
    (s.q_smooth s.c_mem).continuousAt.abs (ge_mem_nhds (by simp [s.q_zero]))
  filter_upwards [small, s.near s.c_mem, h] with y q hy tail
  intro z hz g
  have band := wider (s.abs_active ((s.gas hy hz.1).mp g))
  obtain ⟨m, eq⟩ := s.tail_id hz band rfl
  specialize tail m _ (Ioo_subset_Icc_self band)
  dsimp only at tail
  unfold r at eq
  rw [eq] at tail
  have bp : 0 ≤ s.exponent := zero_le_one.trans s.exponent_gt.le
  have cut {b : ℝ} (p : 0 ≤ b) : A * |s.r.q y| ^ b ≤ |A| :=
    (mul_le_mul (le_abs_self A) (Real.rpow_le_one (abs_nonneg _) q p)
      (by positivity) (abs_nonneg _)).trans (mul_one _).le
  refine ⟨tail.1.trans ?_, tail.2.1.trans
    ((cut (sub_nonneg.mpr s.exponent_gt.le)).trans (le_max_right _ _)),
    tail.2.2.trans ((cut bp).trans (le_max_right _ _))⟩
  apply (mul_le_mul (le_abs_self A)
    (Real.rpow_le_rpow (abs_nonneg _) (s.momentum hy g) bp) (by positivity) (abs_nonneg _)).trans
  have zp := hz.1
  rw [Real.mul_rpow (by norm_num) zp.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

variable {J : Set ℝ}

lemma envelope_tiny (k : IsCompact J) (sub : J ⊆ s.I) :
    ∃ B δ, 0 < δ ∧ ∀ z ∈ Ioo 0 δ, ∀ y ∈ J, s.r.f y z ≠ 0 → s.Envelope B y z := by
  obtain ⟨B, b⟩ := s.envelope_near
  have ev : ∀ᶠ z in 𝓝 (0:ℝ), ∀ y ∈ J, s.r.f y z ≠ 0 → s.Envelope B y z := by
    apply k.eventually_forall_of_forall_eventually
    intro y hy
    have m := sub hy
    have n : ∀ᶠ p in 𝓝 ((0:ℝ), y), p.2 ∈ s.I :=
      continuousAt_snd.eventually (s.near m)
    by_cases h : y = s.c
    · subst y
      filter_upwards [n, continuousAt_snd.eventually b,
        continuousAt_fst.eventually (eventually_lt_nhds zero_lt_one)] with p i e t g
      exact e _ ⟨((s.frozen i).support _ g).1, t.le⟩ g
    · have w : ∀ᶠ p in 𝓝 ((0:ℝ), y), 6000*p.1 < |s.r.q p.2| :=
        (continuousAt_const.mul continuousAt_fst).eventually_lt
          (((s.q_smooth m).continuousAt.comp continuousAt_snd).abs)
          (by simpa using abs_pos.mpr (s.q_ne m h))
      filter_upwards [n, w] with p i t g
      exact (t.not_ge (s.momentum i g)).elim
  obtain ⟨δ, d, o⟩ := exists_Ico_subset_of_mem_nhds ev (exists_gt _)
  exact ⟨B, δ, d, fun _ hz => o ⟨hz.1.le, hz.2⟩⟩

lemma envelope (k : IsCompact J) (sub : J ⊆ s.I) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ J, ∀ z, 0 < z → s.Envelope B y z := by
  obtain ⟨A, δ, d, o⟩ := s.envelope_tiny k sub
  let price (p : ℝ × ℝ) :=
    max (|s.r.f p.1 p.2| / p.2 ^ s.exponent)
      (max |Pair.fy s.r p.1 p.2| |p.2 * Pair.fz s.r p.1 p.2|)
  have c : ContinuousOn price (J ×ˢ Icc δ 10000) := by
    rintro ⟨y, z⟩ ⟨ym, zm⟩
    have m := sub ym
    have p : 0 < z := d.trans_le zm.1
    apply ContinuousAt.continuousWithinAt
    refine (((s.f_smooth m p).continuousAt.abs.div
      (continuousAt_snd.rpow_const (.inl p.ne')) ?_).max
      ((s.fy_smooth m p).continuousAt.abs.max
        (continuousAt_snd.mul (s.fz_smooth m p).continuousAt).abs))
    exact (Real.rpow_pos_of_pos p _).ne'
  obtain ⟨B, b⟩ := (k.prod isCompact_Icc).exists_bound_of_continuousOn c
  refine ⟨max (max A B) 0, le_max_right _ _, ?_⟩
  intro y ym z zp
  by_cases g : s.r.f y z = 0
  · obtain ⟨fy, fz⟩ := s.grad_zero (sub ym) g
    exact Envelope.mono (B := 0) (by constructor <;> simp [g, fy, fz]) zp (le_max_right _ _)
  rcases lt_or_ge z δ with l|l
  · exact (o z ⟨zp, l⟩ y ym g).mono zp ((le_max_left _ _).trans (le_max_left _ _))
  have cst : price (y, z) ≤ B := (le_abs_self _).trans
    (b _ ⟨ym, l, ((s.frozen (sub ym)).support z g).2.le⟩)
  dsimp [price] at cst
  rw [max_le_iff, max_le_iff, div_le_iff₀ (Real.rpow_pos_of_pos zp _)] at cst
  exact Envelope.mono ⟨cst.1, cst.2.1, cst.2.2⟩ zp
    ((le_max_right _ _).trans (le_max_left _ _))

/-! ## Transport estimates -/

variable {s} {h : Column} {C : Chart} {a b M : ℝ}

/-- Elementary comparison estimate. No differentiability needed at endpoints. -/
lemma cost_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {g : ℝ → ℝ}
    (cf : ContinuousOn f [[a, b]]) (cg : ContinuousOn g [[a, b]])
    (d : ∀ t ∈ interior [[a, b]], ∃ v c, HasDerivAt f v t ∧ HasDerivAt g c t ∧ ‖v‖ ≤ c) :
    ‖f b - f a‖ ≤ g (max a b) - g (min a b) := by
  have swap : ‖f b - f a‖ = ‖f (max a b) - f (min a b)‖ := by
    rcases le_total a b with p|p
    · rw [max_eq_right p, min_eq_left p]
    · rw [max_eq_left p, min_eq_right p, norm_sub_rev]
  rw [swap]
  obtain ⟨L, m, r⟩ := exists_dual_vector'' ℝ (f (max a b) - f (min a b))
  let G := g - L ∘ f
  have din t (ht : t ∈ interior [[a, b]]) : DifferentiableAt ℝ G t ∧ 0 ≤ deriv G t := by
    obtain ⟨v, c, v', c', h⟩ := d t ht
    have u : HasDerivAt G (c - L v) t := c'.sub (L.hasFDerivAt.comp_hasDerivAt t v')
    rw [u.deriv]
    exact ⟨u.differentiableAt, sub_nonneg.mpr ((le_abs_self _).trans
      ((L.le_of_opNorm_le m _).trans (by simpa using h)))⟩
  have up : MonotoneOn G [[a, b]] :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (cg.sub (L.continuous.comp_continuousOn cf))
      (fun t ht => (din t ht).1.differentiableWithinAt)
      (fun t ht => (din t ht).2)
  have mm := min_le_max (a := a) (b := b)
  have z := up ⟨le_rfl, mm⟩ ⟨mm, le_rfl⟩ mm
  dsimp [G] at z
  rw [map_sub] at r
  rw [RCLike.ofReal_real_eq_id, id_eq] at r
  linarith only [z, r]

lemma Path.d_norm (P : s.Path C e a b) {t} (ht : t ∈ [[a, b]]) :
    HasDerivAt (fun t => ‖s.factor C e a t‖)
      (‖s.factor C e a t‖ * (-(1+s.lam.re)*C.b e t)) t := by
  simp only [Setup.factor, Complex.norm_exp]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (P.d_weight ht)).exp.congr_deriv (by simp)

namespace Solution

variable (H : s.Solution h)
include H

lemma cost (P : s.Path C e a b) (mp : 0 ≤ M)
    (src : ∀ t ∈ [[a, b]], ‖s.source (drive h) (C.y e t) (C.z e t)‖ ≤ M) :
    ‖s.factor C e a b‖ * ‖traceGas h C e b‖ ≤ ‖traceGas h C e a‖ +
      (-M * ‖s.factor C e a (max a b)‖ + M * ‖s.factor C e a (min a b)‖) := by
  let F := s.factor C e a
  let f := F * traceGas h C e
  have d t (ht : t ∈ [[a, b]]) : HasDerivAt f (s.feed (drive h) C e a t) t :=
    ((P.d_factor ht).mul (H.trace_deriv (P t ht))).congr_deriv (by unfold feed; ring)
  have cf : ContinuousOn f [[a, b]] := fun t ht => (d t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn (fun t => -M * ‖F t‖) [[a, b]] := continuousOn_const.mul
    (fun _ ht => (P.d_norm ht).continuousAt.continuousWithinAt)
  have bound : ‖f b - f a‖ ≤ -M * ‖F (max a b)‖ - -M * ‖F (min a b)‖ := by
    apply cost_bound cf cg
    intro t ti
    have ht := interior_subset ti
    refine ⟨_, _, d t ht, (P.d_norm ht).const_mul _, ?_⟩
    have p := (P t ht).speed
    rw [feed, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p]
    have hi : M ≤ (1+s.lam.re)*M := by nlinarith only [mp, s.right]
    exact (mul_le_mul_of_nonneg_left ((src t ht).trans hi) (by positivity)).trans
      (le_of_eq (by ring))
  have tri := norm_le_norm_sub_add (f b) (f a)
  have fa : F a = 1 := by simp [F, factor]
  have est := tri.trans (add_le_add_left bound _)
  rw [show f a = traceGas h C e a by simp [f, fa], show f b = F b * traceGas h C e b from rfl,
    norm_mul] at est
  exact est.trans (le_of_eq (by dsimp [F]; ring))

lemma backward (P : s.Path C e a b) (le : b ≤ a)
    (src : ∀ t ∈ [[a, b]], ‖s.source (drive h) (C.y e t) (C.z e t)‖ ≤ M)
    (start : ‖traceGas h C e a‖ ≤ M) : ‖traceGas h C e b‖ ≤ M := by
  have est := H.cost P ((norm_nonneg _).trans start) src
  have fa : s.factor C e a a = 1 := by simp [factor]
  rw [max_eq_left le, min_eq_right le, fa, norm_one] at est
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr
    (show s.factor C e a b ≠ 0 from Complex.exp_ne_zero _))
  linarith only [est, start]

end Solution

def toll (s : Setup) (B L : ℝ) : ℝ := Real.exp ((1+s.lam.re)*(B*L))

lemma Solution.propagate (H : s.Solution h) (P : s.Path C e a b)
    {B L : ℝ} (bp : 0 ≤ B) (len : |b-a| ≤ L)
    (src : ∀ t ∈ [[a, b]], ‖s.source (drive h) (C.y e t) (C.z e t)‖ ≤ M)
    (speed : a ≤ b → ∀ t ∈ [[a, b]], C.b e t ≤ B)
    (start : traceGas h C e a = 0) : ‖traceGas h C e b‖ ≤ s.toll B L * M := by
  have mp := (norm_nonneg _).trans (src _ left_mem_uIcc)
  have lp := (abs_nonneg _).trans len
  have p : 0 ≤ 1+s.lam.re := by linarith only [s.right]
  rcases le_total b a with l|l
  · exact (H.backward P l src (by rwa [start, norm_zero])).trans
      (le_mul_of_one_le_left mp (Real.one_le_exp (by positivity)))
  have est := H.cost P mp src
  have fa : s.factor C e a a = 1 := by simp [factor]
  rw [max_eq_right l, min_eq_left l, fa, norm_one, start, norm_zero] at est
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr
    (show s.factor C e a b ≠ 0 from Complex.exp_ne_zero _))
  apply est.trans
  rw [zero_add, mul_one, ← mul_assoc]
  apply (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr mp) (norm_nonneg _))).trans
  apply le_mul_of_one_le_left mp
  rw [factor, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    Complex.norm_exp, toll, ← Real.exp_add]
  apply Real.one_le_exp
  have sb : ∀ t ∈ Ι a b, ‖C.b e t‖ ≤ B := by
    intro t ht
    have m := uIoc_subset_uIcc ht
    rw [Real.norm_eq_abs, abs_of_pos (P t m).speed]
    exact speed l t m
  have i : (∫ t in a..b, C.b e t) ≤ B*L :=
    (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const sb).trans
      (mul_le_mul_of_nonneg_left len bp))
  simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith only [p, i]

def state (h : Column) (y : ℝ) := (h.u y, h.v y, h.w y, h.d y, h.p y)

lemma state_zero : state h y = 0 ↔ h.Vanish y := by
  simp [state, Column.Vanish, Prod.ext_iff]

lemma state_le : ‖state h y‖ ≤ M ↔
    ‖h.u y‖ ≤ M ∧ ‖h.v y‖ ≤ M ∧ ‖h.w y‖ ≤ M ∧ ‖h.d y‖ ≤ M ∧ ‖h.p y‖ ≤ M := by
  simp [state, Prod.norm_def]

lemma Solution.cont (H : s.Solution h) (hy : y ∈ s.I) : ContinuousAt (state h) y :=
  let l := H.low _ hy
  l.u.prodMk (l.v.continuousAt.prodMk (l.w.continuousAt.prodMk (l.d.prodMk l.p)))

lemma src_bound (s : Setup) (k : IsCompact J) (sub : J ⊆ s.I) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ J, ∀ z, 0 < z → ∀ h M, ‖state h y‖ ≤ M →
      ‖s.source (drive h) y z‖ ≤ C*M := by
  obtain ⟨B, p, b⟩ := s.envelope k sub
  refine ⟨B+B, by positivity, ?_⟩
  intro y m z zp h M l
  obtain ⟨_, v, w, _⟩ := state_le.mp l
  have mp := (norm_nonneg _).trans v
  unfold source drive
  dsimp
  rw [mul_assoc, ← Complex.ofReal_mul, mul_comm (B+B), mul_add]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [← abs_mul]
  exact add_le_add (mul_le_mul v (b y m z zp).fy (abs_nonneg _) mp)
    (mul_le_mul w (b y m z zp).fz (abs_nonneg _) mp)

namespace Solution

variable (H : s.Solution h)
include H

lemma active (hy : y ∈ s.I) (hz : 0 < z) (g : h.g y z ≠ 0) :
    s.Active (s.E y z) :=
  (s.gas hy hz).mp (H.band y hy _ hz g)

lemma left_packet (hy : y ∈ s.I) (l : y < s.c) (hz : 0 < z) (g : h.g y z ≠ 0) :
    s.E y z ∈ packet := by
  rcases s.collar (H.active hy hz g) with p|n
  · exact p
  · exact ((neg_pos.mp (pos n)).not_ge
      ((half_pos hz).trans (s.E_left l hz)).le).elim

lemma bounded (mb : b ∈ s.I) (beyond : s.c < b) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ s.I, y ≤ b → ∀ z, 0 < z → ‖h.g y z‖ ≤ B := by
  have base : Icc (-4) b ⊆ s.I := Icc_subset_Ioo s.lo_lt mb.2
  obtain ⟨C, _, src⟩ := s.src_bound isCompact_Icc base
  obtain ⟨M, m⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun y hy => (H.cont (base hy)).continuousWithinAt)
  obtain ⟨A, n⟩ := (H.low b mb).bound
  let B := max (max 0 (C*M)) (6000*A/s.r.q b)
  have bp : 0 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have terminal z (p : 0 < z) : ‖h.g b z‖ ≤ B := by
    by_cases g : h.g b z = 0
    · rwa [g, norm_zero]
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ (s.q_pos mb beyond)]
    have q := (le_abs_self _).trans (s.momentum mb (H.band _ mb _ p g))
    nlinarith only [n.self_of_nhds z p, q, norm_nonneg (h.g b z)]
  have feed {y z} (hy : y ∈ Icc (-4) b) (hz : 0 < z) :
      ‖s.source (drive h) y z‖ ≤ B :=
    (src y hy z hz h M (m y hy)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have bridge y (r : y ∈ Icc s.c b) z (hz : 0 < z) : ‖h.g y z‖ ≤ B := by
    have hy := base ⟨s.core_lt.le.trans r.1, r.2⟩
    have q t (i : t ∈ s.I) (l : s.c ≤ t) : 0 ≤ s.r.q t :=
      l.lt_or_eq.elim (fun h => (s.q_pos i h).le) (fun h => h ▸ s.q_zero.ge)
    let e := s.E y z
    have seg t (ht : t ∈ [[b, y]]) : t ∈ Icc y b := by rwa [uIcc_of_ge r.2] at ht
    have j t ht : t ∈ Icc (-4) b :=
      ⟨s.core_lt.le.trans (r.1.trans (seg t ht).1), (seg t ht).2⟩
    have path : s.Path s.bridge e b y := by
      intro t ht
      have i := base (j t ht)
      have l := r.1.trans (seg t ht).1
      apply s.bridge_ray' i (q t i l)
      rcases l.lt_or_eq with l|l
      · exact .inl (s.q_pos i l)
      right
      have yc := le_antisymm ((seg t ht).1.trans l.ge) r.1
      unfold e E Radial.energy
      rw [yc, s.q_zero, sub_zero]
      positivity
    have zc : s.bridge.z e y = z := s.bridge_cover (q y hy r.1) hz rfl
    rw [← zc]
    exact H.backward path r.2 (fun t ht => feed (j t ht) (path t ht).pos)
      (terminal _ (path _ left_mem_uIcc).pos)
  refine ⟨B, bp, ?_⟩
  intro y hy l z hz
  rcases le_or_gt s.c y with yc|yc
  · exact bridge y ⟨yc, l⟩ z hz
  by_cases g : h.g y z = 0
  · rwa [g, norm_zero]
  let e := s.E y z
  have he : e ∈ packet := H.left_packet hy yc hz g
  obtain ⟨w, wy⟩ := s.flank_cover (e := e) hy yc hz rfl
  rw [← wy]
  apply H.backward (s.flank_path he (tip he) w) w.2
  · intro t ht
    obtain ⟨ray, k⟩ := s.flank_packet he (ordConnected_Ioc.uIcc_subset (tip he) w ht)
    exact feed ⟨k.1, k.2.trans beyond.le⟩ ray.pos
  · rw [traceGas, s.flank_c]
    exact bridge s.c ⟨le_rfl, beyond.le⟩ _ (tip he).1

end Solution

/-! ## Weighted moment estimates through c -/

variable (s)

def kernel (w : ℝ → ℝ) (j : ℤ) (h : Column) (y z : ℝ) : ℂ :=
  w y * (2 * (s.r.f y z : ℂ) * h.g y z * (z : ℂ)^j / z)

lemma kernel_integral (w : ℝ → ℝ) (j : ℤ) (hy : y ∈ s.I) :
    (w y : ℂ) * h.moment s.r j y =
      (s.r.R y : ℂ)^2 * ∫ z in Ioc (0:ℝ) 10000, s.kernel w j h y z := by
  rw [Column.moment, mul_left_comm, ← integral_const_mul]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi Ioc_subset_Ioi_self
  intro z hz
  have f : s.r.f y z = 0 := of_not_not
    (fun g => hz.2 ⟨hz.1, ((s.frozen hy).support z g).2.le⟩)
  simp [f]

lemma majorant (j : ℤ) (k : IsCompact J) (sub : J ⊆ s.I)
    {α : ℝ} (p : 0 ≤ α) (w : ℝ → ℝ) (hw : ∀ y, |w y| ≤ |s.r.q y|^α)
    (i : 0 < α + s.exponent + j) :
    ∃ F : ℝ → ℝ, IntegrableOn F (Ioc 0 10000) ∧
      ∀ y ∈ J, ∀ z, 0 < z → ∀ h M, ‖h.g y z‖ ≤ M →
        ‖s.kernel w j h y z‖ ≤ F z * M := by
  obtain ⟨B, b, env⟩ := s.envelope k sub
  refine ⟨fun z => (6000^α * 2 * B) * z^(α + s.exponent + j - 1), ?_, ?_⟩
  · exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith only [i])).const_mul _).1
  intro y hy z zp h M mg
  have mp := (norm_nonneg _).trans mg
  by_cases g : s.r.f y z = 0
  · rw [show s.kernel w j h y z = 0 by simp [kernel, g], norm_zero]
    positivity
  have wz := (hw y).trans
    (Real.rpow_le_rpow (abs_nonneg _) (s.momentum (sub hy) g) p)
  have fz := (env y hy z zp).gas
  simp only [kernel, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_zpow,
    abs_of_pos zp, show ‖(2:ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (6000*z)^α * (2*(B*z^s.exponent)*M*z^j/z) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) zp.le, Real.rpow_sub zp, Real.rpow_one,
        Real.rpow_add zp, Real.rpow_intCast, Real.rpow_add zp]
      ring

lemma weighted_bound (j : ℤ) (k : IsCompact J) (sub : J ⊆ s.I)
    {α : ℝ} (p : 0 ≤ α) (i : 0 < α + s.exponent + j) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ J, ∀ (h : Column) M, (∀ z, 0 < z → ‖h.g y z‖ ≤ M) →
      |s.r.q y|^α * ‖h.moment s.r j y‖ ≤ C*M := by
  let w := fun y => |s.r.q y|^α
  have wp y : 0 ≤ w y := Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨F, fi, f⟩ := s.majorant j k sub p w (fun y => (abs_of_nonneg (wp y)).le) i
  obtain ⟨B, b⟩ := k.exists_bound_of_continuousOn (f := fun y => s.r.R y)
    (fun _ hy => (s.frozen (sub hy)).dR.continuousAt.continuousWithinAt)
  let T := ∫ z in Ioc 0 10000, F z
  refine ⟨B^2 * |T|, by positivity, ?_⟩
  intro y hy h M mg
  have mp := (norm_nonneg _).trans (mg 1 zero_lt_one)
  rw [mul_assoc, show |s.r.q y|^α = ‖(w y : ℂ)‖ by simpa using (abs_of_nonneg (wp y)).symm,
    ← norm_mul, s.kernel_integral w j (sub hy), norm_mul, norm_pow, Complex.norm_real]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (b y hy) _) ?_
    (norm_nonneg _) (sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self T) mp)
  rw [show T*M = ∫ z in Ioc 0 10000, F z * M by rw [integral_mul_const] ]
  exact norm_integral_le_of_norm_le (fi.mul_const M) <|
    (ae_restrict_mem measurableSet_Ioc).mono fun z hz => f y hy z hz.1 _ _ (mg _ hz.1)

lemma Solution.weighted_cont {s : Setup} (H : s.Solution h) (j : ℤ) (hy : y ∈ s.I)
    {α : ℝ} (p : 0 ≤ α) (w : ℝ → ℝ) (cw : ContinuousAt w y)
    (hw : ∀ y, |w y| ≤ |s.r.q y|^α)
    (i : 0 < α + s.exponent + j) :
    ContinuousAt (fun t => (w t : ℂ)*h.moment s.r j t) y := by
  obtain ⟨b, bl, bh⟩ := exists_between (max_lt hy.2 s.c_mem.2)
  obtain ⟨yb, cb⟩ := max_lt_iff.mp bl
  obtain ⟨a, al, ay⟩ := exists_between hy.1
  have sub : Icc a b ⊆ s.I := Icc_subset_Ioo al bh
  obtain ⟨B, _, g⟩ := H.bounded ⟨hy.1.trans yb, bh⟩ cb
  obtain ⟨F, fi, f⟩ := s.majorant j isCompact_Icc sub p w hw i
  let G := fun x : ℝ × ℝ => 2 * (s.r.f x.1 x.2 : ℂ) * h.g x.1 x.2 *
    (x.2 : ℂ)^j / x.2
  have cg t (ht : t ∈ s.I) z (p : 0 < z) : ContinuousAt G (t, z) := by
    have cz : ContinuousAt (fun x : ℝ × ℝ => (x.2 : ℂ)) (t, z) :=
      Complex.continuous_ofReal.continuousAt.comp continuousAt_snd
    have n := Complex.ofReal_ne_zero.mpr p.ne'
    exact (((continuousAt_const.mul (liftC (s.f_smooth ht p)).continuousAt).mul
      ((H.low t ht).g z p)).mul (cz.zpow₀ j (.inl n))).div cz n
  have c : ContinuousAt (fun t => ∫ z in Ioc (0:ℝ) 10000, s.kernel w j h t z) y := by
    refine continuousAt_of_dominated ?_ ?_ (fi.mul_const B)
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz =>
        (Complex.continuous_ofReal.continuousAt.comp cw).mul
          ((cg y hy z hz.1).comp (f := fun y => (y, z)) (continuousAt_id.prodMk continuousAt_const)))
    · filter_upwards [s.near hy] with t ht
      exact ContinuousOn.aestronglyMeasurable (fun z hz =>
        (continuousAt_const.mul ((cg t ht z hz.1).comp
          (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt) measurableSet_Ioc
    · filter_upwards [Icc_mem_nhds ay yb] with t ht
      exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz =>
        f t ht z hz.1 _ _ (g t (sub ht) ht.2 z hz.1)
  exact ((((Complex.continuous_ofReal.continuousAt.comp
    (s.frozen hy).dR.continuousAt).pow 2).mul c)).congr
    ((s.near hy).mono fun _ ht => (s.kernel_integral w j ht).symm)

lemma D_cont (hy : y ∈ s.I) : ContinuousAt s.r.D y :=
  (s.valid.smooth.D _ _ (s.edge hy)).comp (continuousAt_const.prodMk continuousAt_id)

lemma C_cont (hy : y ∈ s.I) : ContinuousAt s.r.C y :=
  (s.valid.smooth.low 0 _ _ (s.edge hy)).C.comp (continuousAt_const.prodMk continuousAt_id)

lemma U_cont (hy : y ∈ s.I) : ContinuousAt s.r.U y :=
  (s.valid.smooth.low 0 _ _ (s.edge hy)).U.comp (continuousAt_const.prodMk continuousAt_id)

lemma dl (hy : y ∈ s.I) : HasDerivAt s.r.l ((s.r.l y)^2 - s.r.D y) y :=
  s.valid.dl _ _ (s.edge hy)

namespace Solution
variable {s} (H : s.Solution h)
include H

lemma moment_cont (j : ℤ) (p : 0 ≤ j) (hy : y ∈ s.I) : ContinuousAt (h.moment s.r j) y := by
  have j' : 0 ≤ (j : ℝ) := by exact_mod_cast p
  simpa using H.weighted_cont j hy (α := 0) le_rfl (fun _ => 1)
    continuousAt_const (by simp) (by linarith only [s.exponent_gt, j'])

lemma deltaC (hy : y ∈ s.I) : ContinuousAt (h.C s.r) y :=
  (H.moment_cont 0 le_rfl hy).sub
    ((continuousAt_const.mul (H.low _ hy).u).mul
      (Complex.continuous_ofReal.continuousAt.comp (s.C_cont hy)))

lemma deltaU (hy : y ∈ s.I) : ContinuousAt (h.U s.r) y :=
  (H.moment_cont 2 (by decide) hy).sub
    ((continuousAt_const.mul (H.low _ hy).u).mul
      (Complex.continuous_ofReal.continuousAt.comp (s.U_cont hy)))

lemma qD (hy : y ∈ s.I) : ContinuousAt (fun t => (s.r.q t : ℂ) * h.D s.r t) y := by
  have g := (s.q_smooth hy).continuousAt
  have w := H.weighted_cont (-2) hy (α := 1) zero_le_one _ g (by simp)
    (by norm_num; linarith only [s.exponent_gt])
  simp only [Column.D, mul_sub]
  exact w.sub ((Complex.continuous_ofReal.continuousAt.comp g).mul
    ((continuousAt_const.mul (H.low _ hy).u).mul
      (Complex.continuous_ofReal.continuousAt.comp (s.D_cont hy))))

lemma deltaD (hy : y ∈ s.I) (hn : y ≠ s.c) : ContinuousAt (h.D s.r) y := by
  have cq := Complex.continuous_ofReal.continuousAt.comp (s.q_smooth hy).continuousAt
  have q := Complex.ofReal_ne_zero.mpr (s.q_ne hy hn)
  refine ((H.qD hy).div cq q).congr ?_
  filter_upwards [cq.eventually_ne q] with t nt using mul_div_cancel_left₀ _ nt

end Solution

/-! ## Radial ODE estimates -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma homogeneous [ProperSpace X] (k : IsCompact J) (F : ℝ → X → Y)
    (c : ∀ y ∈ J, ∀ x, ContinuousAt (Function.uncurry F) (y, x))
    (hom : ∀ y x (r : ℝ), F y (r • x) = r • F y x) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ J, ∀ x, ‖F y x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, b⟩ := (k.prod (isCompact_closedBall (0:X) 1)).exists_bound_of_continuousOn
    (f := Function.uncurry F) (fun p m => (c _ m.1 _).continuousWithinAt)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y m x
  by_cases z : x = 0
  · subst x
    have f : F y 0 = 0 := by simpa using hom y 0 0
    simp [f]
  have n := norm_pos_iff.mpr z
  have ball : ‖x‖⁻¹ • x ∈ Metric.closedBall (0:X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr n), inv_mul_cancel₀ n.ne']
  have v : ‖F y (‖x‖⁻¹ • x)‖ ≤ max C 0 :=
    (b (y, ‖x‖⁻¹ • x) ⟨m, ball⟩).trans (le_max_left _ _)
  rwa [hom, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n),
    ← div_eq_inv_mul, div_le_iff₀ n] at v

/-- Gronwall with running sup — in either direction, on an ordinary interval. -/
lemma volterra {f : ℝ → X} (c : ContinuousOn f [[a, b]]) (z : f a = 0)
    {L : ℝ} (p : 0 ≤ L)
    (d : ∀ t ∈ interior [[a, b]], ∀ M, (∀ y ∈ [[a, t]], ‖f y‖ ≤ M) →
      ∃ v, HasDerivAt f v t ∧ ‖v‖ ≤ L*M) :
    f b = 0 := by
  by_contra g
  obtain ⟨r, H⟩ : ∃ r : ℝ, (r = 1 ∧ a ≤ b) ∨ (r = -1 ∧ b ≤ a) :=
    (le_total a b).elim (fun h => ⟨_, .inl ⟨rfl, h⟩⟩) (fun h => ⟨_, .inr ⟨rfl, h⟩⟩)
  let w t := Real.exp (L*(r*t))
  have wp t : 0 < w t := Real.exp_pos _
  have dw t : HasDerivAt w (w t * (L*(r*1))) t :=
    (((hasDerivAt_id' t).const_mul r).const_mul L).exp
  have cw := continuous_iff_continuousAt.mpr (fun t => (dw t).continuousAt)
  obtain ⟨x, m, h⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc)
    (c.norm.div cw.continuousOn (fun t _ => (wp t).ne'))
  let M := ‖f x‖ / w x
  have mp : 0 < M :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr g) (wp b)) (h right_mem_uIcc)
  have sub := uIcc_subset_uIcc (left_mem_uIcc (a := a)) m
  have bd : ‖f x - f a‖ ≤ (r*M)*w (max a x) - (r*M)*w (min a x) := by
    apply cost_bound (g := fun t => r*M*w t) (c.mono sub) (continuousOn_const.mul cw.continuousOn)
    intro t ti
    have i := interior_mono sub ti
    have l y (hy : y ∈ [[a, t]]) : ‖f y‖ ≤ M*w t := by
      have m := interior_subset i
      apply ((div_le_iff₀ (wp y)).mp (show ‖f y‖/w y ≤ M from h
        (uIcc_subset_uIcc left_mem_uIcc m hy))).trans
      apply mul_le_mul_of_nonneg_left _ mp.le
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ p)
      rcases H with ⟨e, o⟩|⟨e, o⟩
      · rw [uIcc_of_le o] at m
        rw [uIcc_of_le m.1] at hy
        simpa [e] using hy.2
      · rw [uIcc_of_ge o] at m
        rw [uIcc_of_ge m.2] at hy
        simpa [e] using hy.1
    obtain ⟨v, v', cost⟩ := d t i _ l
    refine ⟨_, _, v', (dw t).const_mul _, cost.trans (le_of_eq ?_)⟩
    rcases H with ⟨e, _⟩|⟨e, _⟩ <;> rw [e] <;> ring
  rw [z, sub_zero, show ‖f x‖ = M*w x from (div_mul_cancel₀ _ (wp x).ne').symm] at bd
  rcases H with ⟨e, o⟩|⟨e, o⟩
  · rw [uIcc_of_le o] at m
    rw [max_eq_right m.1, min_eq_left m.1, e] at bd
    linarith only [bd, mul_pos mp (wp a)]
  · rw [uIcc_of_ge o] at m
    rw [max_eq_left m.2, min_eq_right m.2, e] at bd
    linarith only [bd, mul_pos mp (wp a)]

end

abbrev State := ℂ × ℂ × ℂ × ℂ × ℂ

def velocity (y : ℝ) (x : State × ℂ × ℂ) : State :=
  let u := x.1.1
  let w := x.1.2.2.1
  let d := x.1.2.2.2.1
  let p := x.1.2.2.2.2
  let A := 2*d*s.r.P y + 2*(s.r.l y : ℂ)*p
  let D := x.2.1 - 2*u*s.r.D y
  let C := x.2.2 - 2*u*s.r.C y
  (d, -w, 3*A+3*C, 2*(s.r.l y : ℂ)*d - D, -A-C/2)

lemma vel_bound (k : IsCompact J) (sub : J ⊆ s.I) :
    ∃ L, 0 ≤ L ∧ ∀ y ∈ J, ∀ x, ‖s.velocity y x‖ ≤ L * ‖x‖ := by
  apply homogeneous k
  · intro y m x
    have i := sub m
    have l := (s.dl i).continuousAt
    have p := (s.frozen i).dP.continuousAt
    have d := s.D_cont i
    have q := s.C_cont i
    unfold Function.uncurry velocity
    dsimp
    fun_prop
  · rintro y ⟨⟨u, v, w, d, p⟩, D, C⟩ r
    simp [velocity, Complex.real_smul]
    exact ⟨by ring, by ring, by ring⟩

/-- Fixed exponent of the allowable derivative loss, strictly below one. -/
def loss := (1 + max 0 (2 - s.exponent))/2

lemma gap : 0 < s.loss ∧ s.loss < 1 ∧ 2 < s.loss + s.exponent := by
  have l : max 0 (2-s.exponent) < 1 := max_lt zero_lt_one (by linarith only [s.exponent_gt])
  unfold loss
  constructor
  · linarith only [le_max_left 0 (2-s.exponent)]
  constructor
  · linarith only [l]
  · linarith only [s.exponent_gt, le_max_right 0 (2-s.exponent)]

def weight (y : ℝ) := |s.r.q y|^s.loss

lemma weight_cont (hy : y ∈ s.I) : ContinuousAt s.weight y :=
  (s.q_smooth hy).continuousAt.abs.rpow_const (.inr s.gap.1.le)

lemma weight_pos (hy : y ∈ s.I) (hn : y ≠ s.c) : 0 < s.weight y :=
  Real.rpow_pos_of_pos (abs_pos.mpr (s.q_ne hy hn)) _

lemma radial (k : IsCompact J) (sub : J ⊆ s.I) {G : ℝ} (gp : 0 ≤ G) :
    ∃ L, 0 ≤ L ∧ ∀ y ∈ J, ∀ h, s.Solution h → y ≠ s.c →
      ∀ M, ‖state h y‖ ≤ M → (∀ z, 0 < z → ‖h.g y z‖ ≤ G*M) →
        ∃ v, HasDerivAt (state h) v y ∧ s.weight y * ‖v‖ ≤ L*M := by
  obtain ⟨B, b⟩ := k.exists_bound_of_continuousOn
    (fun _ m => (s.weight_cont (sub m)).continuousWithinAt)
  obtain ⟨K, kp, vel⟩ := s.vel_bound k sub
  obtain ⟨A, ap, a⟩ := s.weighted_bound (-2) k sub s.gap.1.le
    (by push_cast; linarith only [s.gap.2.2])
  obtain ⟨E, ep, e⟩ := s.weighted_bound 0 k sub s.gap.1.le
    (by push_cast; linarith only [s.gap.2.2])
  refine ⟨K * max B (max (A*G) (E*G)), by positivity, ?_⟩
  intro y m h H n M st g
  have r := H.rows _ (sub m) n
  have p := (s.weight_pos (sub m) n).le
  have mp := (norm_nonneg _).trans st
  refine ⟨s.velocity y (state h y, h.moment s.r (-2) y, h.moment s.r 0 y),
    r.du.prodMk (r.dv.prodMk (r.dw.prodMk (r.dd.prodMk r.dp))), ?_⟩
  apply (mul_le_mul_of_nonneg_left (vel y m _) p).trans
  rw [mul_assoc K, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ kp
  rw [Prod.norm_def, Prod.norm_def (h.moment s.r (-2) y, h.moment s.r 0 y),
    mul_max_of_nonneg _ _ p, mul_max_of_nonneg _ _ p,
    max_mul_of_nonneg _ _ mp, max_mul_of_nonneg _ _ mp, mul_assoc A, mul_assoc E]
  exact max_le_max (mul_le_mul_of_nonneg_left st p |>.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b y m)) mp))
    (max_le_max (a y m _ _ g) (e y m _ _ g))

def Empty (h : Column) (y : ℝ) : Prop := h.Vanish y ∧ ∀ z, 0 < z → h.g y z = 0

namespace Solution
variable {s} (H : s.Solution h)
include H

lemma sweep (sub : [[a, b]] ⊆ s.I) (away : ∀ y ∈ [[a, b]], y ≠ s.c) (start : h.Vanish a)
    {G : ℝ} (gp : 0 ≤ G)
    (gas : ∀ y ∈ [[a, b]], ∀ M, (∀ t ∈ [[a, y]], ‖state h t‖ ≤ M) →
      ∀ z, 0 < z → ‖h.g y z‖ ≤ G*M) :
    Empty h b := by
  obtain ⟨x, m, w⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (fun _ i => (s.weight_cont (sub i)).continuousWithinAt)
  have p := s.weight_pos (sub m) (away _ m)
  obtain ⟨L, lp, r⟩ := s.radial isCompact_uIcc sub gp
  have zero y (i : y ∈ [[a, b]]) : state h y = 0 := by
    have j := uIcc_subset_uIcc (left_mem_uIcc (a := a)) i
    refine volterra (fun t ht => (H.cont (sub (j ht))).continuousWithinAt)
      (state_zero.mpr start) (div_nonneg lp p.le) ?_
    intro t ht M m
    have v := j (interior_subset ht)
    obtain ⟨V, d, b⟩ := r t v h H (away _ v) M (m t right_mem_uIcc) (gas t v M m)
    refine ⟨_, d, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ p, mul_comm]
    exact (mul_le_mul_of_nonneg_right (w v) (norm_nonneg _)).trans b
  refine ⟨state_zero.mp (zero _ right_mem_uIcc), fun z hz => ?_⟩
  simpa using gas b right_mem_uIcc 0 (by simpa using zero) z hz

lemma bridge_unique (ma : a ∈ s.I) (mb : b ∈ s.I) (ha : s.c < a) (hb : s.c < b)
    (start : Empty h a) : Empty h b := by
  have sub := s.uIcc ma mb
  have l t (m : t ∈ [[a, b]]) : s.c < t := ordConnected_Ioi.uIcc_subset ha hb m
  obtain ⟨C, p, src⟩ := s.src_bound isCompact_uIcc sub
  obtain ⟨x, mx, q⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
    (fun _ i => (s.q_smooth (sub i)).continuousAt.continuousWithinAt)
  have qp := s.q_pos (sub mx) (l _ mx)
  refine H.sweep sub (fun t m => (l _ m).ne') start.1
    (G := s.toll (s.r.q x)⁻¹ |b-a| * C) (by unfold toll; positivity) ?_
  intro y ym M st z zp
  let e := s.E y z
  have P := s.bridge_path e ma (sub ym) ha (l _ ym)
  have eq : s.bridge.z e y = z :=
    s.bridge_cover (s.q_pos (sub ym) (l _ ym)).le zp rfl
  have j := uIcc_subset_uIcc (left_mem_uIcc (a := a)) ym
  rw [mul_assoc, ← eq]
  refine H.propagate P (by positivity) ?_
    (fun t m => src t (j m) _ (P t m).pos _ _ (st t m)) ?_
    (start.2 _ (P _ left_mem_uIcc).pos)
  · rcases mem_uIcc.mp ym with m|m <;> exact abs_le.mpr
      ⟨by linarith only [m.1, m.2, neg_le_abs (b-a), abs_nonneg (b-a)],
        by linarith only [m.1, m.2, le_abs_self (b-a), abs_nonneg (b-a)]⟩
  · intro _ t m
    exact inv_anti₀ qp ((q (j m)).trans (le_add_of_nonneg_left (by positivity)))

lemma flank_unique (mb : b ∈ s.I) (hb : b < s.c) (start : h.Vanish (-4))
    (turns : s.Turn h) : Empty h b := by
  have sub := s.uIcc s.core_mem mb
  have l y (m : y ∈ [[-4, b]]) : y < s.c :=
    ordConnected_Iio.uIcc_subset s.core_lt hb m
  obtain ⟨C, p, src⟩ := s.src_bound isCompact_uIcc sub
  obtain ⟨x, mx, k⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc
    (fun _ i => (s.k_smooth (sub i)).continuousAt.continuousWithinAt)
  have kp := neg_pos.mpr (s.k_neg (l _ mx).le)
  have tp : 0 ≤ s.toll (-s.r.k x)⁻¹ 2 := (Real.exp_pos _).le
  refine H.sweep sub (fun t m => (l _ m).ne) start (mul_nonneg tp p) ?_
  intro y ym M st z zp
  by_cases g : h.g y z = 0
  · rw [g, norm_zero]
    have mp := (norm_nonneg _).trans (st _ right_mem_uIcc)
    positivity
  let e := s.E y z
  have he : e ∈ packet := H.left_packet (sub ym) (l _ ym) zp g
  obtain ⟨m, eq⟩ := s.flank_cover (e := e) (sub ym) (l _ ym) zp rfl
  have P := s.flank_path he (turn he) m
  have j t (ht : t ∈ [[e, z]]) : s.flank.y e t ∈ [[-4, y]] :=
    Icc_subset_uIcc ⟨(s.flank_packet he (ordConnected_Ioc.uIcc_subset (turn he) m ht)).2.1,
      (s.flank_below he m ht).trans eq.le⟩
  have jb := uIcc_subset_uIcc (left_mem_uIcc (a := -4)) ym
  rw [mul_assoc, ← eq]
  refine H.propagate P (by positivity) ?_
    (fun t ht => src _ (jb (j t ht)) _ (P t ht).pos _ _ (st _ (j t ht))) ?_ (turns e he)
  · exact abs_le.mpr ⟨by linarith only [zp, he.2], by linarith only [m.2, he.2]⟩
  · intro before t ht
    have ti : t ∈ Icc e z := by rwa [uIcc_of_le before] at ht
    have neg : -s.r.k x ≤ -s.r.k (s.flank.y e t) := neg_le_neg (k (jb (j t ht)))
    exact inv_anti₀ kp (neg.trans (le_mul_of_one_le_right (kp.le.trans neg)
      (by linarith only [ti.1, he.1])))

lemma vacuum (mb : b ∈ s.I) (hb : b ≤ -4) (start : h.Vanish (-4)) :
    Empty h b := by
  have u y (m : y ∈ [[-4, b]]) : y ≤ -4 := by
    rw [uIcc_of_ge hb] at m
    exact m.2
  have sub := s.uIcc s.core_mem mb
  refine H.sweep sub (fun _ m => ((u _ m).trans_lt s.core_lt).ne) start (G := 0) le_rfl ?_
  intro y m M _ z hz
  have g : h.g y z = 0 := of_not_not fun g =>
    H.band y (sub m) z hz g ((s.valid.core _ y ((u _ m).trans (by norm_num))).f z)
  simp [g]

end Solution

/-! ## Volterra across a short horizon interval -/

lemma bridge_gas :
    ∃ G, 0 ≤ G ∧ ∀ a ∈ Ioc s.c s.m, ∀ h, s.Solution h → Empty h s.c → s.Cut h a →
      ∀ M, (∀ t ∈ Icc s.c a, ‖state h t‖ ≤ M) →
        ∀ y ∈ Ioc s.c a, ∀ z, 0 < z → ‖h.g y z‖ ≤ G*M := by
  obtain ⟨C, p, src⟩ := s.src_bound isCompact_Icc s.base
  let T := s.toll 2 (s.m-s.c)
  refine ⟨max (T*C) C, p.trans (le_max_right _ _), ?_⟩
  intro a ha h H start cut M st y m z zp
  have base : Icc s.c a ⊆ Icc (-4) s.m := Icc_subset_Icc s.core_lt.le ha.2
  have ym : y ∈ Icc s.c a := Ioc_subset_Icc_self m
  have mp := (norm_nonneg _).trans (st y ym)
  have i := s.base (base ym)
  rw [max_mul_of_nonneg _ _ mp]
  by_cases g : h.g y z = 0
  · rw [g, norm_zero]
    exact (mul_nonneg p mp).trans (le_max_right _ _)
  let e := s.E y z
  have ae : s.Active e := H.active i zp g
  rw [← s.bridge_cover (e := e) (s.q_pos i m.1).le zp rfl]
  rcases s.collar ae with pos|neg
  · apply le_max_of_le_left
    have P := s.bridge_pos_path pos s.c_mem i le_rfl ym.1
    have w := ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr ha.1.le) ym
    rw [mul_assoc]
    refine H.propagate P (by norm_num) ?_
      (fun t ht => src t (base (w ht)) _ (P t ht).pos _ _ (st t (w ht))) ?_
      (start.2 _ (P _ left_mem_uIcc).pos)
    · rw [abs_of_nonneg (sub_nonneg.mpr ym.1)]
      exact sub_le_sub (m.2.trans ha.2) le_rfl
    · intro _ t ht
      have q : 0 ≤ s.r.q t := (w ht).1.lt_or_eq.elim
        (fun l => (s.q_pos (s.base (base (w ht))) l).le) (fun l => l ▸ s.q_zero.ge)
      have zt : e ≤ s.bridge.z e t := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      have l : (2:ℝ)⁻¹ ≤ (s.bridge.z e t)^2/2 + s.r.q t := by
        nlinarith only [q, zt, pos.1]
      exact (inv_anti₀ (by norm_num) l).trans (inv_inv _).le
  · apply le_max_of_le_right
    have am := right_mem_Icc.mpr ha.1.le
    have P := s.bridge_path e (s.base (base am)) i ha.1 m.1
    have w := ordConnected_Icc.uIcc_subset am ym
    exact H.backward P m.2 (fun t ht => src t (base (w ht)) _ (P t ht).pos _ _ (st t (w ht)))
      (by rw [cut e neg, norm_zero]; exact mul_nonneg p mp)

/-- A primitive large enough to pay for y derivative losses on a short interval. -/
lemma allowance (L : ℝ) : ∃ a ∈ Ioc s.c s.m, ∃ w : ℝ → ℝ,
    ContinuousOn w (Icc s.c a) ∧ (∀ y ∈ Icc s.c a, w y - w s.c < 1) ∧
    ∀ y ∈ Ioc s.c a, ∃ v, HasDerivAt w v y ∧ L ≤ s.weight y * v := by
  have p := sub_pos.mpr s.gap.2.1
  let u (y) := (1 - s.loss) * -s.r.k y
  have up : 0 < u s.c := mul_pos p (neg_pos.mpr (s.k_neg le_rfl))
  let B := (L+1) / u s.c
  let w (y) := B * s.r.q y ^ (1 - s.loss)
  have cw y (i : y ∈ s.I) : ContinuousAt w y :=
    continuousAt_const.mul ((s.q_smooth i).continuousAt.rpow_const (.inr p.le))
  have h : ∀ᶠ y in 𝓝 s.c, L < B*u y :=
    (continuousAt_const.mul (continuousAt_const.mul
      (s.k_smooth s.c_mem).continuousAt.neg)) (lt_mem_nhds (show L < B*u s.c by
        rw [show B * u s.c = L+1 from div_mul_cancel₀ _ up.ne']
        exact lt_add_one L))
  have low : ∀ᶠ y in 𝓝 s.c, w y - w s.c < 1 :=
    ((cw _ s.c_mem).sub continuousAt_const) (gt_mem_nhds (by simp [w]))
  obtain ⟨b, m, t⟩ := exists_Ico_subset_of_mem_nhds (h.and low) (exists_gt _)
  obtain ⟨a, l, r⟩ := exists_between (lt_min m s.c_lt_m)
  obtain ⟨rb, rm⟩ := lt_min_iff.mp r
  have i : Icc s.c a ⊆ s.I :=
    fun _ hy => s.base ⟨s.core_lt.le.trans hy.1, hy.2.trans rm.le⟩
  refine ⟨a, ⟨l, rm.le⟩, w, fun _ hy => (cw _ (i hy)).continuousWithinAt,
    fun _ hy => (t ⟨hy.1, hy.2.trans_lt rb⟩).2, ?_⟩
  intro y hy
  have m := i ⟨hy.1.le, hy.2⟩
  have q := s.q_pos m hy.1
  refine ⟨_, ((s.frozen m).dq.rpow_const (.inl q.ne')).const_mul B,
    (t ⟨hy.1.le, hy.2.trans_lt rb⟩).1.le.trans (le_of_eq ?_)⟩
  rw [weight, abs_of_pos q, show 1-s.loss-1 = -s.loss by ring, Real.rpow_neg q.le]
  unfold u
  linear_combination -B * (1 - s.loss) * (-s.r.k y) *
    (mul_inv_cancel₀ (Real.rpow_pos_of_pos q s.loss).ne')

/-- If the state and positive packet vanish at c, imposing zero
negative packet at the cut yields the zero solution on the bridge. -/
lemma boundary :
    ∃ a ∈ Ioc s.c s.m, ∀ h, s.Solution h → Empty h s.c → s.Cut h a →
      ∀ y ∈ s.I, s.c < y → Empty h y := by
  obtain ⟨G, p, gas⟩ := s.bridge_gas
  obtain ⟨L, _, r⟩ := s.radial isCompact_Icc s.base p
  obtain ⟨a, m, w, cw, low, dw⟩ := s.allowance L
  refine ⟨a, m, ?_⟩
  intro h H start cut
  have base : Icc s.c a ⊆ Icc (-4) s.m := Icc_subset_Icc s.core_lt.le m.2
  have c : ContinuousOn (state h) (Icc s.c a) :=
    fun _ i => (H.cont (s.base (base i))).continuousWithinAt
  obtain ⟨x, i, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr m.1.le) c.norm
  let M := ‖state h x‖
  have mp : 0 ≤ M := norm_nonneg _
  have st : ∀ t ∈ Icc s.c a, ‖state h t‖ ≤ M := fun _ j => mx j
  specialize gas a m h H start cut M st
  have cost : ‖state h x - state h s.c‖ ≤ w x * M - w s.c * M := by
    have sub : [[s.c, x]] ⊆ Icc s.c a := ordConnected_Icc.uIcc_subset ⟨le_rfl, m.1.le⟩ i
    have k := cost_bound (c.mono sub) ((cw.mono sub).mul (continuousOn_const (c := M)))
    rw [max_eq_right i.1, min_eq_left i.1] at k
    apply k
    intro t ti
    have j := interior_mono sub ti
    rw [interior_Icc] at j
    have m' : t ∈ Ioc s.c a := ⟨j.1, j.2.le⟩
    have bt := Ioc_subset_Icc_self m'
    obtain ⟨V, d, hv⟩ := r t (base bt) h H m'.1.ne' M (st t bt) (gas t m')
    obtain ⟨v, d', l⟩ := dw t m'
    refine ⟨_, _, d, d'.mul_const M, ?_⟩
    apply le_of_mul_le_mul_left _ (s.weight_pos (s.base (base bt)) m'.1.ne')
    exact hv.trans ((mul_le_mul_of_nonneg_right l mp).trans (mul_assoc _ _ _).le)
  rw [state_zero.mpr start.1, sub_zero, ← sub_mul] at cost
  have mz : M = 0 := by
    by_contra n
    have z := mul_lt_mul_of_pos_right (low x i) (mp.lt_of_ne (Ne.symm n))
    rw [one_mul] at z
    exact z.not_ge cost
  rw [mz] at st gas
  have a' := right_mem_Icc.mpr m.1.le
  intro y hy l
  exact H.bridge_unique (s.base (base a')) hy m.1 l
    ⟨state_zero.mp (by simpa using st _ a'), fun z zp =>
      by simpa using gas _ ⟨m.1, le_rfl⟩ z zp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Mode.Setup
