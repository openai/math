module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Clear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Tri
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-! # Comparing compactified ray feeds -/

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab

open Ultra Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Compactifying past time

Fold an exponentially decreasing field onto a finite interval by
b = 1/(T − t). The transformed field extends by zero, preserving
ordinary (budgeted) C^k bounds.
-/

@[expose] public section Fold

namespace Fold

def b (T t : ℝ) := (T - t)⁻¹
def t (T y : ℝ) := T - y⁻¹
def past (T : ℝ) {E : Type} (p : ℝ × E) := (t T p.1, p.2)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def wrap (T : ℝ) (f : ℝ × E → F) (p : ℝ × E) :=
  if 0 < p.1 then p.1⁻¹ ^ 2 • f (past T p) else 0

/- Extension lemma responding to quadratic jet decay on each side. -/

section Extension

variable {k : ℕ} {f : ℝ × E → F} {p : ℝ × E} {C : ℝ}

private def Data (k : ℕ) (f : ℝ × E → F) (C : ℝ) (x : ℝ × E) : Prop :=
  (x.1 = 0 → f x = 0) ∧
  (x.1 ≠ 0 → ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C * x.1 ^ 2)

private lemma flat (hp : p.1 = 0) (h : ∀ᶠ x in 𝓝 p, Data k f C x) :
    HasFDerivAt f (0 : ℝ × E →L[ℝ] F) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hl : Tendsto (fun x : ℝ × E => C * |x.1|) (𝓝 p) (𝓝 0) := by
    simpa [hp] using tendsto_const_nhds (x := C) |>.mul (continuousAt_fst (p := p)).abs
  filter_upwards [h, hl.eventually_lt_const hc] with x hx hm
  rw [h.self_of_nhds.1 hp, zero_apply, sub_zero, sub_zero]
  by_cases hz : x.1 = 0
  · rw [hx.1 hz, norm_zero]; positivity
  apply (norm_le_jnorm k f x).trans ((hx.2 hz).2.trans _)
  rw [← sq_abs, sq, ← mul_assoc]
  refine mul_le_mul hm.le ?_ (abs_nonneg _) hc.le
  have hy : ‖(x - p).1‖ ≤ ‖x - p‖ := le_max_left _ _
  simpa [hp] using hy

private lemma fill (hp : p.1 = 0) (h : ∀ᶠ x in 𝓝 p, Data k f C x) :
    ContDiffAt ℝ k f p ∧ jnorm k f p = 0 := by
  induction k generalizing F with
  | zero =>
    refine ⟨?_, by rw [jnorm_zero, h.self_of_nhds.1 hp, norm_zero]⟩
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, h.eventually_nhds, fun x hx => ContinuousAt.continuousWithinAt ?_⟩
    change ∀ᶠ y in 𝓝 x, _ at hx
    by_cases hz : x.1 = 0
    · exact (flat hz hx).continuousAt
    exact (hx.self_of_nhds.2 hz).1.continuousAt
  | succ k ih =>
    have hx : ∀ᶠ x in 𝓝 p, Data k (fderiv ℝ f) C x := by
      refine h.eventually_nhds.mono fun x hx => ⟨fun hz => (flat hz hx).fderiv, fun hz => ?_⟩
      have ⟨hc, hb⟩ := hx.self_of_nhds.2 hz
      exact ⟨hc.fderiv_right (by simp), jnorm_fderiv_le.trans hb⟩
    have ⟨hc, hb⟩ := ih hx
    refine ⟨?_, by rw [jnorm_succ', h.self_of_nhds.1 hp, norm_zero, hb, max_self]⟩
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨_, h.eventually_nhds, fun x hx => ?_⟩, hc⟩
    change ∀ᶠ y in 𝓝 x, _ at hx
    exact (if hz : x.1 = 0 then (flat hz hx).differentiableAt
      else (hx.self_of_nhds.2 hz).1.differentiableAt (by simp)).hasFDerivAt

end Extension

variable {B : Budget} {k : ℕ} {f : Hy (ℝ × E → F)} {p : Hy (ℝ × E)} {P : ℝ × E}

private lemma extend (hp : Near (𝓝 P) p) (he : Ev (∀ x, x.1 = 0 → f x = 0))
    (h : ∀ x : Hy (ℝ × E), Near (𝓝 P) x → Ev (x.1 ≠ 0) → JetAt B k (x.1^2) f x) :
    JetAt B k (p.1^2) f p := by
  by_cases hp₀ : Ev (p.1 = 0)
  swap; · exact h p hp (ev_not.mpr hp₀)
  obtain ⟨C, hC, hC₁⟩ := B.proper'
  have g : Ev (∀ᶠ x in 𝓝 p, Data k f C x) := by
    refine Pigment.Tri.germ hp fun x hx => ?_
    refine (he.mono fun he => he x).and (ev_imp.mpr fun hne => ?_)
    refine (h x hx hne).cd.and ?_
    have hc : 1 ≺[B] C := mt B.bound_one.mp hC₁
    have hs : jnorm k f x ≺[B] C * x.1^2 := by ugrow [hc, (h x hx hne).bound, hne]
    filter_upwards [hs.strict.lt, hC] with i hs hC
    rw [abs_of_nonneg (mul_nonneg hC.le (sq_nonneg _))] at hs
    exact (le_abs_self _).trans hs.le
  refine .of_bound .rfl ?_
  filter_upwards [hp₀, g] with i he g
  obtain ⟨hc, hb⟩ := fill he g
  exact ⟨hc, hb.trans_le (sq_nonneg _)⟩

variable {T c : ℝ} {y : Hy ℝ} {y₀ : ℝ}

lemma t_bot (T : ℝ) : Tendsto (t T) (𝓝[>] 0) atBot := by
  refine tendsto_atBot.mpr fun u => ?_
  exact (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (T-u))).mono fun _ h =>
    sub_le_comm.mp h

private lemma limited (B : Budget) (hy : Near (𝓝 y₀) y) : y ≲[B] 1 := by
  refine B.of_bound (bound_one_iff.mpr ?_)
  obtain ⟨C, -, h⟩ := hy.bounded
  exact ⟨C, h.mono fun h => h.le⟩

private lemma deep (hy : Near (𝓝 0) y) (hp : Ev (0 < y)) (hc : 0 < c) :
    ∃ A : Budget, y⁻¹ ≲[A] 1 ∧ Real.exp (t T y * c) ≺[A] y^2 := by
  let z : Hy ℝ := -(t T y * c)
  have hz₀ := ((t_bot T).comp (hy.within hp).tendsto).atBot_mul_const hc
  have hz : Huge 0 z := by
    have ht : Near atTop z := tendsto_neg_atBot_atTop.comp hz₀
    rintro u hu
    obtain ⟨u₀, he⟩ := std_zero_iff.mp hu
    filter_upwards [ht.mem (Ioi_mem_atTop u₀), he] with i h he using he ▸ h
  let A := Budget.subpow 0 (Real.exp z)
  have zl : z ≲[A] 1 := by simpa only [Real.log_exp] using hz.exp.log_subpow
  have hI : y⁻¹ ≲[A] 1 := by
    have he : Ev (y⁻¹ = T + z / c) := .of_forall (by intro; dsimp [z, t]; field_simp; ring)
    ugrow [zl, hc.ne', he]
  refine ⟨A, hI, ?_⟩
  have he : Ev (Real.exp (t T y * c) = (Real.exp z)⁻¹) := .of_forall (by simp [z, Real.exp_neg])
  ugrow [hI, he, hp, hz.exp.one_strict]

-- Allow losses polynomial in 1/y by temporarily enlarging the budget
-- in very deep time. Downgrade for free thanks to strict exponential gain.

private lemma extra (B : Budget) (T : ℝ) (hy : Near (𝓝 y₀) y) (hp : Ev (0 < y)) (hc : 0 < c) :
    ∃ A ≥ B, y⁻¹ ≲[A] 1 ∧
      ∀ z : Hy ℝ, z ≲[A] Real.exp (t T y * c) → z ≲[B] y^2 := by
  by_cases h : y₀ = 0
  · subst y₀
    obtain ⟨A, hI, hE⟩ := deep (T := T) hy hp hc
    rcases _root_.Std.Total.total (r := (· ≤ ·)) A B with H | H
    · exact ⟨B, le_rfl, hI.mono H, fun z hz => hz.trans (hE.bound.mono H)⟩
    refine ⟨A, H, hI, fun z hz => B.of_bound ?_⟩
    have hs : z ≺[A] y^2 := fun g => hE (g.trans hz)
    exact hs.strict.bound
  · have hI := limited B (hy.inv h)
    have ne : Near (𝓝 (t T y₀)) (t T y) := (Near.const T).sub (hy.inv h)
    have hE := limited B ((ne.mul (.const c)).map_nhds Real.continuous_exp.continuousAt)
    refine ⟨B, le_rfl, hI, fun z hz => (hz.trans hE).trans ?_⟩
    ugrow [hI, hp]

lemma decay (B : Budget) (T : ℝ) (hy : Near (𝓝 y₀) y) (hp : Ev (0 < y)) (hc : 0 < c) :
    Real.exp (t T y * c) ≲[B] y ^ 2 := by
  obtain ⟨_, -, -, h⟩ := extra B T hy hp hc
  exact h _ .rfl

private lemma jet_inv (k : ℕ) (hp : Near (𝓝 P) p) (hp₀ : Ev (0 < p.1)) (hi : p.1⁻¹ ≲[B] 1) :
    JetAt B k 1 (fun x => x.1⁻¹) p := by
  have hj := (Quiet.id (b := B) (k := k) hp).fst.jet.const_smul hi
  simp only [one_mul, smul_eq_mul] at hj
  have hn : Near (𝓝 (1:ℝ)) (p.1⁻¹ * p.1) :=
    (Near.const _).congr (hp₀.mono fun h => (inv_mul_cancel₀ h.ne').symm)
  have hj' := ((Quiet.post ⟨hj, hn⟩ (contDiffAt_id.inv one_ne_zero)).jet.const_smul hi)
  simp only [one_mul, smul_eq_mul] at hj'
  refine hj'.congr (hp₀.mono fun h => Eventually.of_forall fun x => ?_)
  simp only [Pi.inv_apply, id_eq, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

omit [NormedSpace ℝ E] in
lemma wrap_pos {f : ℝ × E → F} {p : ℝ × E} (h : 0 < p.1) :
    wrap T f =ᶠ[𝓝 p] fun x => x.1⁻¹ ^ 2 • f (past T x) :=
  (continuousAt_fst.eventually (eventually_gt_nhds h)).mono fun _ h => ite_eq_left h

private lemma regular (hp : Near (𝓝 P) p) (hp₀ : Ev (0 < p.1)) (hc : 0 < c)
    (hf : JetAt B k (Real.exp (t T p.1 * c)) f (past T p)) :
    JetAt B k (p.1 ^ 2) (wrap T f) p := by
  obtain ⟨A, hA, hI, h⟩ := extra B T hp.fst hp₀ hc
  have ji := jet_inv k hp hp₀ hI
  have jp : JetAt A k 1 (past T) p :=
    ((Quiet.const (.const T)).jet.sub ji).prodMk (Quiet.id hp).snd.jet
  have j := jp.comp_left (hf.mono_budget hA) (.const k)
  have j' := (ji.mul ji (.const k)).smul j (.const k)
  simp only [one_pow, one_mul, ← sq] at j'
  have jw := j'.congr (hp₀.mono fun hp => wrap_pos hp)
  exact ⟨jw.cd, h _ jw.bound⟩

lemma jet (hp : Near (𝓝 P) p) (hc : 0 < c)
    (h : ∀ x : Hy (ℝ × E), Near (𝓝 P) x → Ev (0 < x.1) →
      JetAt B k (Real.exp (t T x.1 * c)) f (past T x)) :
    JetAt B k 1 (wrap T f) p := by
  refine (extend hp (.of_forall fun x hx => by simp [wrap, hx]) ?_).mono
    (limited B (hp.fst.pow 2))
  intro x hx hn
  by_cases he : Ev (0 < x.1)
  · exact regular hx he hc (h x hx he)
  refine JetAt.zero.congr ?_
  filter_upwards [ev_not.mpr he, hn] with i he hn
  have hm := lt_of_le_of_ne (not_lt.mp he) hn
  exact (continuousAt_fst.eventually (eventually_lt_nhds hm)).mono fun _ h => ite_eq_right h.not_gt

/- Sometimes we want a genuinely smooth field across zero, without
advertising all-order decay (all standard order estimates needn't
hold simultaneously). Cut the field off in the far past. -/

private lemma switch (B : Budget) (k : ℕ) (z : Hy ℝ) :
    JetAt B k 1 Real.smoothTransition z := by
  by_cases h₀ : Ev (z < 0)
  · refine JetAt.zero.congr (h₀.mono fun h => (eventually_lt_nhds h).mono fun _ h => ?_)
    exact Real.smoothTransition.zero_of_nonpos h.le
  by_cases h₁ : Ev (1 < z)
  · have j : JetAt B k 1 (fun _ => (1:ℝ)) z := (Quiet.const (.const 1)).jet
    refine j.congr (h₁.mono fun h => (eventually_gt_nhds h).mono fun _ h => ?_)
    exact Real.smoothTransition.one_of_one_le h.le
  apply JetAt.of_compact (s := Icc 0 1) isCompact_Icc (fun _ _ =>
    Real.smoothTransition.contDiff.contDiffAt)
  filter_upwards [ev_not.mpr h₀, ev_not.mpr h₁] with i h g using ⟨not_lt.mp h, not_lt.mp g⟩

def cut (T a : ℝ) (f : ℝ × E → F) (x : ℝ × E) :=
  Real.smoothTransition ((1 + a - T) + x.1) • f x

lemma cut_jet {M : Hy ℝ} (T : ℝ) (a : Hy ℝ) (hf : JetAt B k M f p) :
    JetAt B k M (cut T a f) p := by
  let g := JetAt.comp_add_left (1+a-T) (x := p.1) (switch B k _)
  let j := (stepId B k p).fst.thenJet g
  simpa only [one_mul] using! j.smul hf (.const k)

lemma cut_error {a : Hy ℝ} (ha : 1 ≺[B] a) (ha' : Ev (0 < a))
    (hp : Near (𝓝 P) p) (hp₀ : Ev (0 < p.1)) (hc : 0 < c)
    (hf : JetAt B k (Real.exp (t T p.1 * c)) f (past T p)) :
    ‖wrap T (cut T a f) p - wrap T f p‖ ≺[B] 1 := by
  by_cases h : Ev (p.1⁻¹ ≤ a)
  · have he : Ev (‖wrap T (cut T a f) p - wrap T f p‖ = 0) := by
      filter_upwards [hp₀, h] with i hp h
      have hs : 1 ≤ (1 + a - T) + (past T p).1 := by dsimp [past, t]; linarith
      simp [wrap, cut, hp, Real.smoothTransition.one_of_one_le hs]
    ugrow [he]
  have j := (regular hp hp₀ hc (cut_jet T a hf)).sub (regular hp hp₀ hc hf)
  have haI : a ≲[B] p.1⁻¹ := B.of_bound (.of_abs_le (by
    filter_upwards [ha', ev_not.mpr h] with i ha ht
    rw [abs_of_pos ha]
    exact (lt_of_not_ge ht).le.trans (le_abs_self _)))
  ugrow [ha, haI, j.val]

lemma cut_smooth {f : ℝ × E → F} {p : ℝ × E} (a : ℝ)
    (hf : 0 < p.1 → ContDiffAt ℝ ∞ f (past T p)) :
    ContDiffAt ℝ ∞ (wrap T (cut T a f)) p := by
  by_cases hp : 0 < p.1
  · have hc : ContDiffAt ℝ ∞ (cut T a f) (past T p) :=
      (Real.smoothTransition.contDiff.contDiffAt.comp _
        (contDiffAt_const.add contDiffAt_fst)).smul (hf hp)
    have hi : ContDiffAt ℝ ∞ (fun y => y.1⁻¹) p := contDiffAt_fst.inv hp.ne'
    have ht : ContDiffAt ℝ ∞ (past T) p :=
      (contDiffAt_const.sub hi).prodMk contDiffAt_snd
    exact ((hi.pow 2).smul (hc.comp _ ht)).congr_of_eventuallyEq (wrap_pos hp)
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  -- Small positive b lies in the cut.
  obtain ⟨d, hd, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((t_bot T).eventually (eventually_le_atBot (-(1 + a - T))))
  have hp' := lt_of_le_of_lt (not_lt.mp hp) hd
  filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds hp')] with y hy
  unfold wrap
  split
  next h₀ =>
    have hs : (1+a-T) + (past T y).1 ≤ 0 := by
      have hy' : (past T y).1 ≤ -(1+a-T) := h ⟨h₀, hy⟩
      linarith only [hy']
    simp [cut, Real.smoothTransition.zero_of_nonpos hs]
  next => rfl

end Fold

end Fold

/-!
## Obtaining jet triples by interpolation

From C⁰ approximation of a sufficiently regular triple:
square-root loss on the slow match, one derivative loss on the fast match.

This is applied to the feeds in the compactified ODE. C⁰ comparison
there uses a geometric mean of two bounds (time decay and raw
comparison).
-/

@[expose] public section Fuse

open Laser Pigment Pigment.Tri Pigment.Tri.Layer

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Fuse (σ : Scale) (δ : Hy ℝ) (k : ℕ) (f : Triple (E → F)) (x : Hy E) : Prop where
  lower : AllJetAt σ.sub 1 (f lo) x
  middle : AllJetAt σ.sub 1 (f mid) x
  higher : JetAt σ.poly (k+1) 1 (f hi) x
  slow : ‖f mid x - f lo x‖ ≲[σ.sub] δ ^ 2
  fast : ‖f hi x - f mid x‖ ≺[σ.poly] 1
  smooth : Ev (ContDiffAt ℝ ∞ (f mid) x)

variable {k : ℕ} {σ : Scale} {δ : Hy ℝ} {x : Hy E} {x₀ : E}

lemma negl_jet {f : Hy (E → F)}
    (hj : ∀ y : Hy E, ‖y-x‖ ≺ 1 → JetAt σ.poly (k+1) 1 f y)
    (hv : ∀ y : Hy E, ‖y-x‖ ≺ 1 → ‖f y‖ ≺[σ.poly] 1) :
    jnorm k f x ≺[σ.poly] 1 := by
  have c := (InterpCone.of_ball (σ.a_pos.mono fun h => Metric.mem_ball_self (x := x) h)).scale
    σ.a_poly.2
  have hn (y : Hy E) (hy : Ev (y ∈ Metric.ball x σ.a)) : ‖y-x‖ ≺ 1 := by
    have h : ‖y-x‖ ≲ σ.a := .of_abs_le (hy.mono fun h => by
      rw [abs_norm, ← dist_eq_norm]; exact (Metric.mem_ball.mp h).le.trans (le_abs_self _))
    exact fun g => σ.a_sub.strict (g.trans h)
  have h := c.jnorm_little (.const (k+1)) (fun y hy => (hv y (hn y hy)).little)
    (fun y hy => hj y (hn y hy)) (.of_forall (Nat.lt_succ_self k))
  ugrow [h]

variable {f : Triple (E → F)}

lemma fuse (h : ∀ x : Hy E, Near (𝓝 x₀) x → Fuse σ δ k f x) :
    Halo σ δ k f x₀ := by
  intro x hx
  have hn (y : Hy E) (hy : ‖y-x‖ ≺ 1) : Fuse σ δ k f y := by
    refine h y (hx.trans_dist (near_zero_iff.mpr ?_))
    simpa only [← dist_eq_norm, dist_comm] using hy
  refine ⟨fun m => ?_, fun n => ?_, (h x hx).smooth⟩
  · refine .mk_same ((h x hx).middle m) ((h x hx).lower m) ?_
    have j := (AllJetAt.interp (θ := 1/2) (f := fun z => f mid z - f lo z)
      (fun y hy => (hn y hy.strict).slow)
      (fun y hy => (hn y hy.strict).middle.sub (hn y hy.strict).lower)
      (by norm_num) (by norm_num)) m
    refine j.mono (σ.sub.of_bound (.of_abs_le (.of_forall ?_)))
    intro
    norm_num [abs_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  · have J (y : Hy E) (hy : Fuse σ δ k f y) :=
      hy.higher.sub ((hy.middle (k+1)).mono_budget σ.sub_le)
    have hne := negl_jet (fun y hy => J y (hn y hy)) (fun y hy => (hn y hy).fast)
    refine .of_right ((h x hx).middle k) ?_ ⟨?_, ?_⟩
    · have hb : σ.K⁻¹ ≲[σ.sub] 1 := by ugrow [σ.K_sub]
      simpa only [one_pow] using hb.pow n
    · exact ((J x (h x hx)).of_le (.of_forall (Nat.le_succ k))).cd
    · refine σ.sub.of_bound (Budget.StrictBound.strict (b := σ.poly) ?_).bound
      simp only [inv_pow]
      ugrow [hne, σ.Kpow_poly n]

end

open Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Frame Ultra.Frame

local notation "Q" => Ten ℝ

variable {a : ℕ}

-- Fraction θ on the raw comparison. This leaves positive time decay.

def share (a : ℕ) (r : Rates) := rate a r / (2 * (rate a r + r.κ))

def gain (σ : Scale) (a : ℕ) (r : Rates) : Hy ℝ := σ.a ^ (share a r / 2)

variable {r : Rates}

lemma Slow.share_pos (hr : Slow r a) : 0 < share a r := by
  unfold share
  have := hr.rate_pos
  have := hr.rate_pos.trans_le hr.rate_le
  positivity

lemma Slow.share_lt (hr : Slow r a) : share a r < 1 := by
  unfold share
  rw [div_lt_one]
  all_goals linarith [hr.rate_pos, hr.rate_le]

variable {B : Budget}

private lemma small_pow (hb : B.StdPowers 0) {x : Hy ℝ} (h : x ≺[B] 1)
    (hx : Ev (0 ≤ x)) {d : ℝ} (hd : 0 < d) : x ^ d ≺[B] 1 := by
  intro he
  apply h
  refine (Budget.bound_rpow_iff hb (.const d) (.of_forall hd) (.of_forall zero_le_one) hx).mp ?_
  simpa using he

lemma Slow.gain_small (hr : Slow r a) (σ : Scale) : gain σ a r ≺[σ.sub] 1 :=
  small_pow (Budget.subpow_powers ..) σ.a_sub (σ.a_pos.mono fun h => h.le) (half_pos hr.share_pos)

private lemma gain_sq (σ : Scale) (a : ℕ) (r : Rates) :
    Ev (gain σ a r ^ 2 = σ.a ^ share a r) := by
  unfold gain
  exact σ.a_pos.mono fun h => by rw [sq, ← Real.rpow_add h, add_halves]

lemma Slow.gain_floor (hr : Slow r a) (σ : Scale) :
    Ev (σ.a ≤ gain σ a r ^ 2) := by
  filter_upwards [σ.a_pos, σ.a_sub.strict.lt, gain_sq σ a r] with i hp h hg
  rw [abs_of_pos hp, abs_one] at h
  rw [hg]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp h.le hr.share_lt.le

lemma Slow.gain_bound (hr : Slow r a) (σ : Scale) :
    σ.a ≲[σ.sub] gain σ a r ^ 2 := by
  ugrow [σ.a_pos, hr.gain_floor σ]

lemma Slow.gain_lower (hr : Slow r a) (σ : Scale) : Ev (σ.a ≤ gain σ a r) := by
  filter_upwards [hr.gain_floor σ, (hr.gain_small σ).strict.lt, σ.a_pos] with i h hg hp
  have hn : 0 ≤ gain σ a r := Real.rpow_nonneg hp.le _
  rw [abs_one, abs_of_nonneg hn] at hg
  rw [sq] at h
  exact h.trans (mul_le_of_le_one_right hn hg.le)

private lemma mix {z t M : Hy ℝ} (hb : B.StdPowers 0) (hr : Slow r a)
    (hz : Ev (0 ≤ z)) (hM : Ev (0 ≤ M))
    (hd : z ≲[B] Real.exp (t * rate a r))
    (he : z ≲[B] Real.exp (t * -r.κ) * M) :
    z ≲[B] Real.exp (t * (rate a r / 2)) * M ^ (share a r) := by
  have h₁ := hd.rpow hb (.const _) (.of_forall (sub_nonneg.mpr hr.share_lt.le))
    (.of_forall (Real.exp_pos _).le)
  have h₂ := he.rpow hb (.const _) (.of_forall hr.share_pos.le)
    (hM.mono (mul_nonneg (Real.exp_pos _).le))
  have hx : Ev (z ^ (1-share a r) * z ^ (share a r) = z) := hz.mono fun hz => by
    rw [← Real.rpow_add' hz (by simp), sub_add_cancel, Real.rpow_one]
  have hy : Ev (Real.exp (t * rate a r) ^ (1-share a r) *
      (Real.exp (t * -r.κ) * M) ^ share a r =
      Real.exp (t * (rate a r / 2)) * M ^ (share a r)) := hM.mono fun hm => by
    rw [Real.mul_rpow (Real.exp_pos _).le hm, ← mul_assoc, ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_add]
    congr 2
    unfold share
    have := hr.rate_pos
    have := hr.rate_pos.trans_le hr.rate_le
    field_simp; ring
  ugrow [hx, hy, h₁, h₂]

/-- One layer of the geometric and phase estimates. -/
structure Lit (B : Budget) (k : ℕ) (r : Rates) (o : Hy (Lens a)) (v : Hy (V 4 → Q))
    (p : Hy (ℝ × Phase)) (C : Snapshot a) : Prop where
  clear : Clear B k r o p C
  paid : Paid B k r o p v

/-- Local input for comparison at a point in the tube. The regularity
is layer-by-layer. Only values need be compared; they are evaluated
in each layer's own comoving coordinates. -/
structure Stack (σ : Scale) (k : ℕ) (r : Rates)
    (o : Triple (Lens a)) (v : Triple (V 4 → Q))
    (p : Hy (ℝ × Phase)) (C : Snapshot a) : Prop where
  lower (m : ℕ) : Lit σ.sub m r (o lo) (v lo) p C
  middle (m : ℕ) : Lit σ.sub m r (o mid) (v mid) p C
  higher : Lit σ.poly k r (o hi) (v hi) p C
  slot : Ev (ContDiffAt ℝ ∞ (o mid).s p.1)
  fieldQ : Ev (ContDiffAt ℝ ∞ ((o mid).eval r (o mid).q) p)
  wave : Ev (ContDiffAt ℝ ∞ ((o mid).eval r (v mid)) p)
  slow : ‖(o mid).scan r p - (o lo).scan r p‖ ≲[σ.sub] σ.a
  slow_wave : ‖(o mid).eval r (v mid) p - (o lo).eval r (v lo) p‖ ≲[σ.sub]
    σ.a * Real.exp (p.1 * (1/2))
  fast : ‖(o hi).scan r p - (o mid).scan r p‖ ≺[σ.poly] 1
  fast_wave : ‖(o hi).eval r (v hi) p - (o mid).eval r (v mid) p‖ ≺[σ.poly] Real.exp (p.1 * (1/2))

variable {σ : Scale} {k : ℕ} {o : Triple (Lens a)} {v : Triple (V 4 → Q)}
  {p : Hy (ℝ × Phase)} {P : ℝ × Phase} {C : Snapshot a}

attribute [local irreducible] Lens.feeds Lens.eval Lens.scan

lemma Stack.error (h : Stack σ k r o v p C) :
    ‖(o hi).eval r (v hi) p - (o lo).eval r (v lo) p‖ ≺[σ.sub] Real.exp (p.1 * (1/2)) := by
  have ht := Ev.of_forall (norm_sub_le_norm_sub_add_norm_sub
    ((o hi).eval r (v hi) p) ((o mid).eval r (v mid) p) ((o lo).eval r (v lo) p))
  ugrow [ht, h.slow_wave, σ.a_sub, σ.sub_le, h.fast_wave]

open Fold

variable {T : ℝ}

section Pairwise

variable [InstantAPI] {O : Hy (Lens a)} {w : Hy (V 4 → Q)}

private lemma Lit.feeds (h : Lit B k r O w p C) (hr : Slow r a) (ha : Aimed p) :
    JetAt B k (Real.exp (p.1 * rate a r)) (O.feeds r w) p :=
  h.clear.jet ha hr h.paid

private lemma Lit.error
    {O' : Hy (Lens a)} {w' : Hy (V 4 → Q)} {D : Budget} {M : Hy ℝ}
    (h : Lit B k r O w (Fold.past T p) C) (h' : Lit D k r O' w' (Fold.past T p) C)
    (hD : D ≤ B) (hb : B.StdPowers 0)
    (hp : Near (𝓝 P) p) (hp₀ : Ev (0 < p.1))
    (ha : Aimed (Fold.past T p)) (hr : Slow r a) (hM : Ev (0 ≤ M))
    (he : ‖O.scan r (Fold.past T p) - O'.scan r (Fold.past T p)‖ ≲[B] M)
    (hv : ‖O.eval r w (Fold.past T p) - O'.eval r w' (Fold.past T p)‖ ≲[B] M) :
    ‖wrap T (O.feeds r w) p - wrap T (O'.feeds r w') p‖ ≲[B] M ^ share a r := by
  have ht : Real.exp ((Fold.past T p).1 * (1/2)) ≲[B] 1 := ha.early.exp_one (by norm_num)
  have he := h.clear.compare h'.clear ha hr he hv
    ((JetAt.val h.paid).trans ht) (((JetAt.val h'.paid).mono hD).trans ht)
  have hd := ((h.feeds hr ha).sub ((h'.feeds hr ha).mono_budget hD)).val
  have hw := mix hb hr (.of_forall (norm_nonneg _)) hM hd he
  have hx : Ev (‖wrap T (O.feeds r w) p - wrap T (O'.feeds r w') p‖ =
      ‖p.1⁻¹ ^ 2‖ * ‖O.feeds r w (Fold.past T p) - O'.feeds r w' (Fold.past T p)‖) := by
    filter_upwards [hp₀] with i hp
    rw [wrap, wrap, ite_eq_left hp, ite_eq_left hp, ← smul_sub, norm_smul]
  have hdec : Real.exp ((Fold.past T p).1 * (rate a r / 2)) ≲[B] p.1^2 :=
    decay B T hp.fst hp₀ (half_pos hr.rate_pos)
  simp only [Real.norm_eq_abs] at hx
  ugrow [hx, hw, hp₀, hdec]

end Pairwise

/-- Folded fields. Low and high are exact; middle includes a far-past cutoff. -/
def packed (σ : Scale) (r : Rates) (o : Triple (Lens a)) (v : Triple (V 4 → Q))
    (T : ℝ) : Triple (ℝ × Bichar.Phase → ℝ × ℝ) :=
  trio
    (wrap T ((o lo).feeds r (v lo)))
    (wrap T (cut T σ.poly.proper'.choose ((o mid).feeds r (v mid))))
    (wrap T ((o hi).feeds r (v hi)))

variable [InstantAPI]

private lemma packed_compare (hp : Near (𝓝 P) p) (hr : Slow r a)
    (h : Ev (0 < p.1) → Aimed (Fold.past T p) ∧ ∃ C, Stack σ k r o v (Fold.past T p) C) :
    ‖packed σ r o v T mid p - packed σ r o v T lo p‖ ≲[σ.sub] gain σ a r ^ 2 ∧
    ‖packed σ r o v T hi p - packed σ r o v T mid p‖ ≺[σ.poly] 1 := by
  by_cases hp₀ : Ev (0 < p.1)
  swap
  · have he : Ev (∀ i j, ‖packed σ r o v T i p - packed σ r o v T j p‖ = 0) := by
      filter_upwards [ev_not.mpr hp₀] with w hw
      have hz (i) : packed σ r o v T i p = 0 := by cases i <;> exact ite_eq_right hw
      simp [hz]
    exact ⟨by ugrow [he.mono fun h => h mid lo], by ugrow [he.mono fun h => h hi mid]⟩
  obtain ⟨ha, C, h⟩ := h hp₀
  let m : Hy (ℝ × ℝ) := wrap T ((o mid).feeds r (v mid)) p
  have he₀ : ‖packed σ r o v T mid p - m‖ ≺[σ.poly] 1 := by
    obtain ⟨hpos, hbig⟩ := σ.poly.proper'.choose_spec
    exact cut_error (mt σ.poly.bound_one.mp hbig) hpos hp hp₀ hr.rate_pos
      (((h.middle k).feeds hr ha).mono_budget σ.sub_le)
  have ht := ha.early.exp_one (b := σ.sub) (show 0 ≤ (1/2:ℝ) by norm_num)
  constructor
  · have he : ‖m - packed σ r o v T lo p‖ ≲[σ.sub] σ.a ^ share a r :=
      (h.middle k).error (h.lower k) le_rfl (Budget.subpow_powers ..) hp hp₀ ha hr
        (σ.a_pos.mono fun h => h.le) h.slow (h.slow_wave.trans (by ugrow [ht]))
    have he₁ : ‖packed σ r o v T mid p - m‖ ≺[σ.poly] σ.a := fun g =>
      he₀ (σ.a_poly.2.trans g)
    have he₂ := (σ.sub.of_bound he₁.strict.bound).trans (hr.gain_bound σ)
    ugrow [he₂, he, gain_sq σ a r, Ev.of_forall (norm_sub_le_norm_sub_add_norm_sub
      (packed σ r o v T mid p) m (packed σ r o v T lo p))]
  · let z : Hy (ℝ × Bichar.Phase) := Fold.past T p
    let M : Hy ℝ :=
      ‖(o hi).scan r z - (o mid).scan r z‖ +
        ‖(o hi).eval r (v hi) z - (o mid).eval r (v mid) z‖
    have hM : Ev (0 ≤ M) := .of_forall (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hMs : M ≺[σ.poly] 1 := by
      unfold M z; ugrow [h.fast, h.fast_wave, ht.mono σ.sub_le]
    have he : ‖packed σ r o v T hi p - m‖ ≲[σ.poly] M ^ share a r :=
      h.higher.error (h.middle k) σ.sub_le (Budget.poly_powers ..) hp hp₀ ha hr hM
        (σ.poly.of_bound (.of_abs_le (.of_forall (by
          intro; rw [abs_norm]
          exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)))))
        (σ.poly.of_bound (.of_abs_le (.of_forall (by
          intro; rw [abs_norm]
          exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _)))))
    have hm := small_pow (Budget.poly_powers ..) hMs hM hr.share_pos
    have htri := Ev.of_forall (norm_sub_le_norm_sub_add_norm_sub (packed σ r o v T hi p)
      m (packed σ r o v T mid p))
    have sym := Ev.of_forall (norm_sub_rev m (packed σ r o v T mid p))
    ugrow [he, hm, he₀, htri, sym]

/-- Comparison on a halo of the compactified domain. -/
theorem packed_halo (hr : Slow r a)
    (h : ∀ p : Hy (ℝ × Bichar.Phase), Near (𝓝 P) p → Ev (0 < p.1) →
      Aimed (Fold.past T p) ∧ ∃ C, Stack σ (k+1) r o v (Fold.past T p) C) :
    Halo σ (gain σ a r) k (packed σ r o v T) P := by
  refine fuse fun p hp => ?_
  have he := packed_compare hp hr (h p hp)
  refine ⟨fun m => ?_, fun m => ?_, ?_, he.1, he.2, ?_⟩
  · refine Fold.jet hp hr.rate_pos fun y hy h₀ => ?_
    obtain ⟨ha, C, hs⟩ := h y hy h₀
    exact (hs.lower m).feeds hr ha
  · refine Fold.jet hp hr.rate_pos fun y hy h₀ => ?_
    obtain ⟨ha, C, hs⟩ := h y hy h₀
    exact cut_jet _ _ ((hs.middle m).feeds hr ha)
  · refine Fold.jet hp hr.rate_pos fun y hy h₀ => ?_
    obtain ⟨ha, C, hs⟩ := h y hy h₀
    exact hs.higher.feeds hr ha
  · have hc : Ev (0 < p.1 → ContDiffAt ℝ ∞ ((o mid).feeds r (v mid)) (Fold.past T p)) := by
      refine ev_imp.mpr fun h₀ => ?_
      obtain ⟨ha, C, hs⟩ := h p hp h₀
      exact (hs.middle 0).clear.smooth ha hr hs.slot hs.fieldQ hs.wave
    exact hc.mono fun hc => cut_smooth _ hc

end Fuse

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
