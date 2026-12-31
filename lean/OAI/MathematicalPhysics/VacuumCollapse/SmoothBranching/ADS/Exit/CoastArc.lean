module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Calibration arcs

Compact core, reference geometry.

First ODE estimates. In particular, transport along causal curves
through a compact region with temporal time has an a priori bound
on growth, measured using the time traversed.

Then consider an arc of the compact calibration flow on which the
field remains exact. On every such arc we have the tractor identities:
`I`, the velocity and all constant combinations are parallel, and the
lifted curve ξ is `I` plus the tick times the velocity. In particular
the position travels along scri, with nonzero speed even through a tip.
We also get nondegeneration estimates up to the edge of calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set hiding pair_comm
open _root_.Filter Cartan
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Tide

section

variable {E : Type*} {P : Evolution E} {a b t : ℝ} {x : E} {S : Set E}

def Reach (P : Evolution E) (a : ℝ) (x : E) (S : Set E) (b : ℝ) : Prop :=
  ∀ t ∈ uIcc a b, P.Lives a x t ∧ P.flow a x t ∈ S

lemma Reach.lives (h : Reach P a x S b) : P.Lives a x b := (h _ right_mem_uIcc).1
lemma Reach.mem (h : Reach P a x S b) : P.flow a x b ∈ S := (h _ right_mem_uIcc).2
lemma Reach.seg (h : Reach P a x S b) (ht : t ∈ uIcc a b) : Reach P a x S t :=
  fun _ hs => h _ (uIcc_subset_uIcc_left ht hs)

variable [TopologicalSpace E]

lemma reach_self (good : P.Good) (hd : (a, x) ∈ P.domain) (hx : x ∈ S) :
    Reach P a x S a := by
  simpa only [Reach, uIcc_self, mem_singleton_iff, forall_eq, Evolution.flow_self] using
    And.intro (good.lives_refl hd) hx

/-- Attainment criterion for paths staying in S. -/
lemma closed_reach [T2Space E] (good : P.Good) {I : Set ℝ} (hI : IsClosed I)
    {K : Set E} (hc : IsCompact K) (hs : K ⊆ S)
    (hd : ∀ t ∈ I, ∀ y ∈ K, (t, y) ∈ P.domain)
    (bound : ∀ t ∈ I, Reach P a x S t → P.flow a x t ∈ K) :
    IsClosed {t ∈ I | Reach P a x S t} := by
  refine isClosed_of_closure_subset fun b hb => ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp hb
  have he : ∀ᶠ r in 𝓝[{t ∈ I | Reach P a x S t}] b, r ∈ I ∧ Reach P a x S r :=
    self_mem_nhdsWithin
  have hb' := hI.mem_of_tendsto continuousWithinAt_id (he.mono fun _ hr => hr.1)
  have heK := he.mono fun r hr => bound r hr.1 hr.2
  have hl : P.Lives a x b := good.lives_of_frequently_isCompact (he.mono fun _ hr => hr.2.lives)
    continuousWithinAt_id hc (hd b hb') heK.frequently
  refine ⟨hb', fun t ht => ?_⟩
  rcases eq_or_ne t b with rfl|hne
  · exact ⟨hl, hs (hc.isClosed.mem_of_tendsto
      (good.continuousAt_flow hl).continuousWithinAt heK)⟩
  have ev : ∀ᶠ r in 𝓝 b, t ∈ uIcc a r := by
    rcases mem_uIcc.mp ht with h|h
    · filter_upwards [lt_mem_nhds (h.2.lt_of_ne hne)] with r hr
      exact mem_uIcc.mpr (Or.inl ⟨h.1, le_of_lt hr⟩)
    · filter_upwards [gt_mem_nhds (h.1.lt_of_ne hne.symm)] with r hr
      exact mem_uIcc.mpr (Or.inr ⟨le_of_lt hr, h.2⟩)
  obtain ⟨r, hr, htr⟩ := (he.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact hr.2 t htr

end

/-! ### Transport estimates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b : ℝ} {u d : ℝ → E} {k v : ℝ → ℝ}

private lemma growth_forward (hle : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (d t) t)
    (hk : ∀ t ∈ Icc a b, HasDerivAt k (v t) t)
    (hd : ∀ t ∈ Icc a b, ‖d t‖ ≤ v t * ‖u t‖) :
    ‖u b‖ ≤ Real.exp (k b - k a) * ‖u a‖ := by
  let B (e t : ℝ) := Real.exp ((k t - k a) + e * (t - a)) * (‖u a‖ + e)
  have db (e : ℝ) : ∀ t ∈ Icc a b, HasDerivAt (B e) ((v t + e) * B e t) t := by
    intro t ht
    rw [show (v t + e) * B e t = Real.exp ((k t - k a) + e * (t - a)) *
      (v t + e * 1) * (‖u a‖ + e) by dsimp [B]; ring]
    exact (((hk t ht).sub_const _).add
      (((hasDerivAt_id' t).sub_const _).const_mul e)).exp.mul_const _
  rw [show Real.exp (k b - k a) * ‖u a‖ = B 0 b by simp [B]]
  have cont : ContinuousWithinAt (fun e => B e b) (Ioi 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
      (continuous_const.add continuous_id)).continuousAt.continuousWithinAt
  apply ge_of_tendsto cont
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (B := B e)
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa [B] using he.le)
    (fun t ht => (db e t ht).continuousAt.continuousWithinAt)
    (fun t ht => (db e t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hle)
  intro t ht heq
  apply lt_of_le_of_lt (hd t (Ico_subset_Icc_self ht))
  rw [heq]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) (by unfold B; positivity)

/-- Growth bound using a primitive. -/
lemma growth
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (d t) t)
    (hk : ∀ t ∈ uIcc a b, HasDerivAt k (v t) t)
    (hd : ∀ t ∈ uIcc a b, ‖d t‖ ≤ v t * ‖u t‖) :
    ‖u b‖ ≤ Real.exp |k b - k a| * ‖u a‖ := by
  rcases le_total a b with hab|hba
  · rw [uIcc_of_le hab] at hu hk hd
    exact (growth_forward hab hu hk hd).trans (by gcongr; apply le_abs_self)
  · have hn : ∀ t ∈ Icc (-a) (-b), -t ∈ uIcc a b :=
      fun _ ht => mem_uIcc.mpr (Or.inr ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩)
    have h := growth_forward (u := u ∘ Neg.neg) (k := -(k ∘ Neg.neg))
      (d := fun t => (-1 : ℝ) • d (-t)) (v := fun t => -(-1 * v (-t)))
      (neg_le_neg hba)
      (fun t ht => (hu _ (hn t ht)).scomp t (hasDerivAt_id' t).neg)
      (fun t ht => ((hk _ (hn t ht)).scomp t (hasDerivAt_id' t).neg).neg)
      (fun t ht => by simpa using hd _ (hn t ht))
    simp only [Pi.neg_apply, Function.comp_apply, neg_neg] at h
    rw [← neg_sub'] at h
    exact h.trans (by gcongr; apply neg_le_abs)

variable {S : Set (V 4)} {g : V 4 → Mat 4 4}

lemma speed (hc : IsCompact S) (hg : ContinuousOn g S) (hs : ∀ p ∈ S, Sliced (g p)) :
    ∃ C > 0, ∀ p ∈ S, ∀ w, bil (g p) w w ≤ 0 → ‖w‖ ≤ C * |w 0| := by
  obtain ⟨C, Cp, he⟩ := exists_uniform_speed (hc.image_of_continuousOn hg)
    (by rintro _ ⟨p, hp, rfl⟩; exact hs p hp)
  exact ⟨C, Cp, fun p hp => subset_of_mem_nhdsSet he (mem_image_of_mem g hp)⟩

private lemma normalized (z : E) :
    ∃ y ∈ Metric.closedBall (0 : E) 1, ‖z‖ • y = z := by
  rcases eq_or_ne z 0 with rfl|hne
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩
  refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) _⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

variable [ProperSpace E]

/-- Uniform bound for transport in a compact temporal region. `s` accounts
for time-orientation along the curve. -/
lemma transport (hc : IsCompact S) (hg : ContinuousOn g S) (hs : ∀ p ∈ S, Sliced (g p))
    (L : V 4 → V 4 → E → E)
    (cont : ∀ p ∈ S, ∀ w z,
      ContinuousAt (fun t : V 4 × V 4 × E => L t.1 t.2.1 t.2.2) (p, w, z))
    (hom : ∀ p ∈ S, ∀ (r s : ℝ) w z, L p (r • w) (s • z) = (r * s) • L p w z) :
    ∃ C > 0, ∀ {a b s : ℝ} {p w : ℝ → V 4} {u : ℝ → E}, |s| = 1 →
      (∀ t ∈ uIcc a b, p t ∈ S ∧ HasDerivAt p (w t) t ∧
        bil (g (p t)) (w t) (w t) ≤ 0 ∧ 0 ≤ s * w t 0) →
      (∀ t ∈ uIcc a b, HasDerivAt u (L (p t) (w t) (u t)) t) →
      ‖u b‖ ≤ C * ‖u a‖ := by
  obtain ⟨A, Ap, hA⟩ := speed hc hg hs
  obtain ⟨M, hM⟩ := (hc.prod ((isCompact_closedBall (0 : V 4) 1).prod
    (isCompact_closedBall (0 : E) 1))).exists_bound_of_continuousOn
    (f := fun t => L t.1 t.2.1 t.2.2)
    (fun t ht => (cont t.1 ht.1 t.2.1 t.2.2).continuousWithinAt)
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
  let D := A * |M|
  have Dp : 0 ≤ D := mul_nonneg Ap.le (abs_nonneg _)
  refine ⟨Real.exp (D * (T + T)), Real.exp_pos _, ?_⟩
  intro a b s p w u us hp hu
  have h := growth (k := fun t => (D * s) * p t 0) (v := fun t => D * s * w t 0)
    hu (fun t ht => (hasDerivAt_pi.mp (hp t ht).2.1 0).const_mul _)
    (by
      intro t ht
      obtain ⟨hS, -, hw, hw'⟩ := hp t ht
      obtain ⟨x, hx, ex⟩ := normalized (w t)
      obtain ⟨y, hy, ey⟩ := normalized (u t)
      have he := hom _ hS ‖w t‖ ‖u t‖ x y
      rw [ex, ey] at he
      rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ A * |w t 0| * ‖u t‖ * |M| :=
          mul_le_mul (by gcongr; exact hA _ hS _ hw)
            ((hM (_, x, y) ⟨hS, hx, hy⟩).trans (le_abs_self _))
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show |w t 0| = s * w t 0 by rw [← abs_of_nonneg hw', abs_mul, us, one_mul]]
          unfold D
          ring)
  apply le_trans h
  rw [← mul_sub, abs_mul, abs_mul, us, abs_of_nonneg Dp, mul_one]
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hT _ (hp _ right_mem_uIcc).1) (hT _ (hp _ left_mem_uIcc).1))

end Tide

variable {k : ℕ∞ω} {m : Model} {f : Rig} {c p : V 4} {x : V 3} {t : ℝ}

namespace Tide

lemma Ω_pair (f : Rig) : f.Ω = fun p => pair X (f.I p) :=
  funext fun p => (pair_X_left (f.I p)).symm

lemma pair_eval (f : Rig) (p x y) :
    pair (evalOne (e (f.A p)) x) (evalOne (e (f.A p)) y) = bil (f.g p) x y := by
  rw [pair_evalOne, ← f.metric_A]
  rfl

lemma grad_bil {g : V 4 → Mat 4 4} (hs : Sliced (g p)) (w : V 4 → ℝ) (v) :
    bil (g p) (Coord.gradUp g w p) v = fderiv ℝ w p v := by
  rw [Coord.gradUp, bil_raise_left hs.isSymm hs.det_ne, dotProduct_comm,
    fderiv_apply_eq_sum_pd]
  rfl

lemma grad_bil_rev {g : V 4 → Mat 4 4} (hs : Sliced (g p)) (w : V 4 → ℝ) (v) :
    bil (g p) v (Coord.gradUp g w p) = fderiv ℝ w p v :=
  (bil_comm hs.isSymm ..).trans (grad_bil hs w v)

section

variable (h : f.Exact k p) (low : k ≠ 0)
include h low

lemma pd_Ω (i : Fin 4) : pd i f.Ω p = pair (e (f.A p) i) (f.I p) := by
  rw [Ω_pair, pd_pair_D (h.good_A.sk i) (differentiableAt_const X) (h.cd_I.differentiableAt low),
    D_X, h.parallel low, Pi.zero_apply, pair_zero_right, add_zero]

lemma dΩ (v) : fderiv ℝ f.Ω p v = pair (f.I p) (evalOne (e (f.A p)) v) := by
  rw [pair_comm, evalOne, pair_sum_left, fderiv_apply_eq_sum_pd]
  simp only [pd_Ω h low, pair_smul_left, smul_eq_mul]

lemma grad_pair (v) :
    bil (f.g p) (f.grad p) v = pair (f.I p) (evalOne (e (f.A p)) v) :=
  (grad_bil h.sliced f.Ω v).trans (dΩ h low v)

lemma decomp : f.I p = f.Ω p • Y (f.A p) + pair (Y (f.A p)) (f.I p) • X +
    evalOne (e (f.A p)) (f.grad p) := by
  have hg : f.grad p = horizontal (e (f.A p)) (f.I p) := by
    rw [Rig.grad, Coord.gradUp, ← f.metric_A]
    simp only [pd_Ω h low]
    rfl
  rw [hg, Ω_pair]
  exact h.good_A.basis.decomp _

lemma norm_grad :
    fderiv ℝ f.Ω p (f.grad p) = (-2 * pair (Y (f.A p)) (f.I p)) * f.Ω p := by
  have hn := h.norm_I
  conv_lhs at hn => arg 2; rw [decomp h low]
  rw [pair_add_right, pair_add_right, pair_smul_right, pair_smul_right,
    pair_comm (f.I p) X, pair_comm (f.I p) (Y _), ← dΩ h low, ← show f.Ω p = _ from
    congrFun (Ω_pair f) p] at hn
  linarith only [hn]

lemma parallel_B (v) : fderiv ℝ f.I p v = -(evalOne (f.B p) v *ᵥ f.I p) := by
  have he (i) : pd i f.I p = -(f.B p i *ᵥ f.I p) := by
    rw [h.same_I, ← add_eq_zero_iff_eq_neg]
    exact congrFun (h.parallel low) i
  rw [fderiv_apply_eq_sum_pd, evalOne_mulVec, evalOne]
  simp only [he, smul_neg, Finset.sum_neg_distrib]

end

lemma parallel_zero {a b : ℝ} {u : ℝ → V 6} {B : ℝ → Mat 6 6}
    (hc : ContinuousOn B (uIcc a b))
    (hu : ∀ s ∈ uIcc a b, HasDerivAt u (-(B s *ᵥ u s)) s)
    (ha : u a = 0) : u b = 0 := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hd : ‖u a‖ ≤ 0 := by simp [ha]
  have hb := norm_le_gronwall (K := ((6 : ℕ) : ℝ) * C) (ε := 0)
    (fun s hs => (hu s hs).hasDerivWithinAt) hd
    (fun s hs => by
      rw [norm_neg, add_zero]
      exact (norm_mulVec_le _ _).trans (by gcongr; exact hC s hs))
  rwa [gronwallBound_ε0, zero_mul, norm_le_zero_iff] at hb

end Tide

open Tide
namespace Model

/-! ### Exact arcs -/

/-- Exact germ and positive scale through this tick. -/
structure Eddy (m : Model) (k : ℕ∞ω) (x : V 3) (t : ℝ) : Prop where
  valid : m.Valid k
  ne : x ≠ 0
  lives : m.f.Lives m.sl (tx t x)
  scale (s) (hs : s ∈ uIcc 1 t) : 0 < m.line.lam (tx s x)
  field (s) (hs : s ∈ uIcc 1 t) : ∀ᶠ p in 𝓝 (m.line.pos (tx s x)), m.f.Exact k p

lemma pos_one (m : Model) (x) : m.line.pos (tx 1 x) = m.sl.map (m.sl.rim x) :=
  m.f.pos_one ..

lemma lam_one (m : Model) (x) : m.line.lam (tx 1 x) = m.sl.factor (m.sl.rim x) :=
  m.f.lam_one ..

namespace Eddy

variable (h : m.Eddy k x t)
include h

lemma seg {s} (hs : s ∈ uIcc 1 t) : m.Eddy k x s where
  valid := h.valid
  ne := h.ne
  lives := by
    simpa only [sp_tx] using h.lives.seg (t := s) (by rw [tx_zero]; exact hs)
  scale _ hu := h.scale _ (uIcc_subset_uIcc_left hs hu)
  field _ hu := h.field _ (uIcc_subset_uIcc_left hs hu)

lemma lam : 0 < m.line.lam (tx t x) := h.scale _ right_mem_uIcc
lemma exact_ : m.f.Exact k (m.line.pos (tx t x)) := (h.field _ right_mem_uIcc).self_of_nhds

lemma wheel : m.f.Wheel m.sl k (tx t x) := by
  have hx : sp (tx t x) ≠ 0 := by rw [sp_tx]; exact h.ne
  refine ⟨h.valid.low_one, h.valid.high, hx, h.valid.gauge hx, h.valid.seed hx, h.lives, ?_⟩
  rw [tx_zero, sp_tx]
  exact fun _ hs => ⟨(h.seg hs).lam.ne', (h.seg hs).exact_.toRegular⟩

lemma cd_pos : ContDiffAt ℝ k m.line.pos (tx t x) := h.wheel.cd.fst

local notation "P" => fun s => m.line.pos (tx s x)
local notation "W" => fun s => pd 0 m.line.pos (tx s x)
local notation "B" => fun s => evalOne (m.f.B (P s)) (W s)
local notation "U" => fun s => m.f.I (P s)
local notation "Z" => fun s => m.line.vel (tx s x)

lemma deriv_pos : HasDerivAt P (W t) t := hasDerivAt_tx_left h.wheel.diff_pos

lemma deriv_vel : HasDerivAt Z (-(B t *ᵥ Z t)) t := by
  have he : pd 0 m.line.vel (tx t x) = -(B t *ᵥ Z t) := add_eq_zero_iff_eq_neg.mp h.wheel.dvel
  rw [← he]
  exact hasDerivAt_tx_left h.wheel.diff_vel

lemma deriv_I : HasDerivAt U (-(B t *ᵥ U t)) t := by
  rw [← parallel_B h.exact_ h.wheel.not_zero]
  exact (h.exact_.cd_I.differentiableAt h.wheel.not_zero).hasFDerivAt.comp_hasDerivAt t h.deriv_pos

lemma deriv_linear (a b : ℝ) :
    HasDerivAt (fun s => a • U s + b • Z s) (-(B t *ᵥ (a • U t + b • Z t))) t := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    neg_add, ← smul_neg, ← smul_neg]
  exact (h.deriv_I.const_smul a).add (h.deriv_vel.const_smul b)

/-- Derivative of an initially zero combination including the lifted curve. -/
lemma deriv_error :
    HasDerivAt (fun s => m.line.ξ (tx s x) - (U s + s • Z s))
      (-(B t *ᵥ (m.line.ξ (tx t x) - (U t + t • Z t)))) t := by
  have he : pd 0 m.line.ξ (tx t x) + B t *ᵥ m.line.ξ (tx t x) = Z t := h.wheel.dξ_B
  have hd : HasDerivAt (fun s => m.line.ξ (tx s x)) (Z t - B t *ᵥ m.line.ξ (tx t x)) t := by
    rw [← eq_sub_iff_add_eq.mpr he]
    exact hasDerivAt_tx_left h.wheel.diff_ξ
  convert! hd.sub (h.deriv_I.add ((hasDerivAt_id' t).smul h.deriv_vel)) using 1
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, one_smul, smul_neg]
  abel

lemma cd_W : ContDiffAt ℝ 0 W t :=
  (h.cd_pos.pd _ (by simpa using h.valid.low_one)).comp t (contDiffAt_id.tx contDiffAt_const)

lemma continuous_B : ContinuousOn B (uIcc 1 t) := by
  intro s hs
  have g := h.seg hs
  have cd : ContDiffAt ℝ k P s := g.cd_pos.comp s (contDiffAt_id.tx contDiffAt_const)
  exact (cd_evalOne ((g.exact_.cd_B.comp s cd).of_le zero_le)
    g.cd_W).continuousAt.continuousWithinAt

lemma ξ : m.line.ξ (tx t x) = U t + t • Z t := by
  apply sub_eq_zero.mp
  refine parallel_zero (u := fun s => m.line.ξ (tx s x) - (U s + s • Z s))
    h.continuous_B (fun _ hs => (h.seg hs).deriv_error) ?_
  rw [one_smul, sub_eq_zero]
  exact m.f.ξ_one ..

/-- Pair the lifted curve identity with X. -/
lemma Ω : m.f.Ω (P t) = 0 := by
  have he := congrArg (pair X) h.ξ
  have hv : pair X (Z t) = 0 := h.wheel.orthogonal
  rw [Lace.ξ, pair_smul_right, h.exact_.good_A.frame.null, mul_zero,
    pair_add_right, pair_smul_right, hv, mul_zero, add_zero] at he
  rw [Ω_pair]
  exact he.symm

/-- Pair the same identity with solder vectors. -/
lemma grad : m.f.grad (P t) = (-t * m.line.lam (tx t x)) • W t := by
  have hv : Z t = pd 0 m.line.lam (tx t x) • X +
      m.line.lam (tx t x) • evalOne (e (m.f.A (P t))) (W t) := h.wheel.solder
  apply ext_bil_left h.exact_.sliced.det_ne
  intro v
  rw [grad_pair h.exact_ h.wheel.not_zero, bil_smul_left]
  have he : U t = m.line.ξ (tx t x) - t • Z t := eq_sub_iff_add_eq.mpr h.ξ.symm
  dsimp only at he hv
  rw [he, hv, Lace.ξ, pair_sub_left, pair_smul_left, pair_smul_left, pair_add_left,
    pair_smul_left, h.exact_.good_A.frame.eval, mul_zero, mul_zero, zero_add,
    pair_smul_left, pair_eval, zero_sub, neg_mul, neg_mul, mul_assoc]

lemma grad_one : 0 < m.f.grad (P 1) 0 := by
  have hp : m.line.pos (tx 1 x) ∈ m.Rim := (m.pos_one x).symm ▸ h.valid.mem_rim h.ne
  exact (h.valid.scri (h.valid.rim_mem hp) (h.valid.rim_not_tip hp) (h.valid.rim_Ω hp)).1

lemma past_one : W 1 0 < 0 := by
  have g := h.seg left_mem_uIcc
  have hg := h.grad_one
  rw [g.grad, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, neg_mul, neg_pos] at hg
  exact neg_of_mul_neg_right hg g.lam.le

lemma indep (a b : ℝ) (he : a • U t + b • Z t = 0) : a = 0 ∧ b = 0 := by
  have hc := h.continuous_B
  rw [uIcc_comm] at hc
  have he' := parallel_zero (u := fun s => a • U s + b • Z s) hc
    (fun s hs => (h.seg (by rw [uIcc_comm]; exact hs)).deriv_linear a b) he
  have g := h.seg left_mem_uIcc
  have hx := g.ξ
  rw [one_smul, Lace.ξ] at hx
  have hz : (a - b) • U 1 + b • (m.line.lam (tx 1 x) • X) = 0 := by
    rw [hx, smul_add, sub_smul, ← add_assoc, sub_add_cancel]
    exact he'
  have hg : (a - b) • m.f.grad (P 1) = 0 := by
    apply ext_bil_left g.exact_.sliced.det_ne
    intro v
    rw [bil_smul_left, grad_pair g.exact_ g.wheel.not_zero, bil_zero_left]
    have e := congrArg (fun z => pair z (evalOne (Cartan.e (m.f.A (P 1))) v)) hz
    dsimp only at e
    rw [pair_zero_left, pair_add_left, pair_smul_left, pair_smul_left, pair_smul_left,
      g.exact_.good_A.frame.eval, mul_zero, mul_zero, add_zero] at e
    exact e
  have hab : a - b = 0 := (smul_eq_zero.mp hg).resolve_right
    (fun hn => h.grad_one.ne' (congrFun hn 0))
  rw [hab, zero_smul, zero_add, smul_eq_zero, smul_eq_zero, or_iff_left X_ne,
    or_iff_left g.lam.ne'] at hz
  exact ⟨(sub_eq_zero.mp hab).trans hz, hz⟩

lemma vel_ne : W t ≠ 0 := by
  intro hv
  have he : Z t = pd 0 m.line.lam (tx t x) • X +
      m.line.lam (tx t x) • evalOne (e (m.f.A (P t))) (W t) := h.wheel.solder
  rw [hv, evalOne_zero, smul_zero, add_zero] at he
  let a := pd 0 m.line.lam (tx t x)
  have hz : a • U t + (a * t - m.line.lam (tx t x)) • Z t = 0 := by
    rw [sub_smul, ← add_sub_assoc, mul_smul, ← smul_add, ← h.ξ, he,
      Lace.ξ, smul_comm, sub_self]
  obtain ⟨ha, hb⟩ := h.indep _ _ hz
  rw [ha, zero_mul, sub_eq_zero] at hb
  exact h.lam.ne hb

lemma past : W t 0 < 0 := by
  by_contra! hg
  have hc : ContinuousOn (fun s => W s 0) (uIcc 1 t) :=
    fun s hs => ((continuous_apply 0).continuousAt.comp
      (h.seg hs).cd_W.continuousAt).continuousWithinAt
  obtain ⟨s, hs, he⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h.past_one.le, hg⟩)
  have g := h.seg hs
  exact g.vel_ne (g.exact_.sliced.spacelikeTime _ g.wheel.pos_null.le he)

lemma margin : m.Margin k (tx t x) :=
  ⟨h.lives, h.lam, h.wheel.cd, h.exact_, by rw [tx_zero]; exact h.ξ,
    h.Ω, h.past, h.wheel.pos_null, by rw [tx_zero]; exact h.grad⟩

lemma near : ∀ᶠ z in 𝓝 (t, x), m.Eddy k z.2 z.1 := by
  have he : ∀ᶠ z in 𝓝 (t, x), ∀ s ∈ uIcc 1 z.1,
      0 < m.line.lam (tx s z.2) ∧ ∀ᶠ p in 𝓝 (m.line.pos (tx s z.2)), m.f.Exact k p := by
    refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst ?_
    intro s hs
    rw [← nhds_prod_eq]
    have hc : Tendsto (fun z => tx z.2 z.1.2) (𝓝 ((t, x), s)) (𝓝 (tx s x)) :=
      continuousAt_snd.tx continuousAt_fst.snd
    have g := h.seg hs
    exact hc.eventually
      ((g.wheel.cd.snd.fst.continuousAt.eventually (lt_mem_nhds g.lam)).and
        (g.cd_pos.continuousAt.eventually (h.field _ hs).eventually_nhds))
  filter_upwards [he, continuousAt_snd.eventually (eventually_ne_nhds h.ne),
    (continuousAt_fst.tx continuousAt_snd).eventually h.wheel.lives_near] with z hz hne hl
  exact ⟨h.valid, hne, hl, fun _ hs => (hz _ hs).1, fun _ hs => (hz _ hs).2⟩

lemma margin_near : ∀ᶠ c in 𝓝 (tx t x), m.Margin k c := by
  have hc : Tendsto (fun c => (c 0, sp c)) (𝓝 (tx t x)) (𝓝 (t, x)) := by
    simpa only [ContinuousAt, tx_zero, sp_tx] using
      ((continuous_apply 0).prodMk continuous_sp).continuousAt (x := tx t x)
  filter_upwards [hc.eventually h.near] with c g
  simpa only [tx_sp] using g.margin

end Eddy

/-! ### Runs: a priori bounds and endpoint attainment -/

lemma runs_tx : m.Runs (tx t x) ↔ t ∈ Icc 0 1 ∧ ∀ s ∈ uIcc 1 t,
    m.f.Lives m.sl (tx s x) ∧ 0 < m.line.lam (tx s x) ∧ m.line.pos (tx s x) ∈ m.K := by
  unfold Runs
  rw [tx_zero, sp_tx]
  exact and_congr_right fun ht => by rw [uIcc_of_ge ht.2]

lemma Runs.time (h : m.Runs (tx t x)) : t ∈ Icc 0 1 := (runs_tx.mp h).1
lemma Runs.mem (h : m.Runs (tx t x)) : m.line.pos (tx t x) ∈ m.K :=
  ((runs_tx.mp h).2 t right_mem_uIcc).2.2

lemma Runs.seg (h : m.Runs (tx t x)) {s} (hs : s ∈ uIcc 1 t) : m.Runs (tx s x) := by
  refine runs_tx.mpr ⟨?_, fun _ hr => (runs_tx.mp h).2 _ (uIcc_subset_uIcc_left hs hr)⟩
  rw [uIcc_of_ge h.time.2] at hs
  exact ⟨h.time.1.trans hs.1, hs.2⟩

namespace Valid

variable (h : m.Valid k)
include h

lemma runs_one (hx : x ≠ 0) : m.Runs (tx 1 x) := by
  rw [runs_tx, uIcc_self]
  refine ⟨right_mem_Icc.mpr zero_le_one, ?_⟩
  rintro _ rfl
  rw [lam_one, pos_one]
  exact ⟨(h.wheel_one hx).lives, (h.gauge hx).pos, h.rim_mem (h.mem_rim hx)⟩

lemma eddy (hx : x ≠ 0) (r : m.Runs (tx t x)) : m.Eddy k x t := by
  have g := (runs_tx.mp r).2
  exact ⟨h, hx, (g t right_mem_uIcc).1, fun _ hs => (g _ hs).2.1,
    fun _ hs => h.exact_ (g _ hs).2.2⟩

lemma cont_g : ContinuousOn m.f.g m.K :=
  fun _ hp => (h.exact_mem hp).cd_g.continuousAt.continuousWithinAt

lemma sliced (p) (hp : p ∈ m.K) : Sliced (m.f.g p) := (h.exact_mem hp).sliced

local notation "combo" x:arg a:arg b:arg t:arg =>
  a • m.f.I (m.line.pos (tx t x)) + b • m.line.vel (tx t x)

lemma runs_est : ∃ C > 0, ∀ x, x ≠ 0 → ∀ t, m.Runs (tx t x) →
    ∀ (a b : ℝ), ‖combo x a b t‖ ≤ C * ‖combo x a b 1‖ ∧
      ‖combo x a b 1‖ ≤ C * ‖combo x a b t‖ := by
  let L (p w : V 4) (z : V 6) := -(evalOne (m.f.B p) w *ᵥ z)
  obtain ⟨C, Cp, hC⟩ := transport h.compact h.cont_g h.sliced L
    (fun p hp w z => (((cd_evalOne ((h.exact_mem hp).cd_B.comp _ contDiffAt_fst)
        contDiffAt_snd.fst).matrix_mulVec contDiffAt_snd.snd).neg).continuousAt)
    (fun _ _ r s w z => by
      dsimp only [L]
      rw [evalOne_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, mul_smul, smul_neg, smul_neg])
  · refine ⟨C, Cp, fun x hx t r a b => ?_⟩
    have g := h.eddy hx r
    have hp (s) (hs : s ∈ uIcc 1 t) :
        m.line.pos (tx s x) ∈ m.K ∧
        HasDerivAt (fun v => m.line.pos (tx v x)) (pd 0 m.line.pos (tx s x)) s ∧
        bil (m.f.g (m.line.pos (tx s x))) (pd 0 m.line.pos (tx s x))
          (pd 0 m.line.pos (tx s x)) ≤ 0 ∧ 0 ≤ -1 * pd 0 m.line.pos (tx s x) 0 :=
      ⟨(r.seg hs).mem, (g.seg hs).deriv_pos, (g.seg hs).wheel.pos_null.le,
        by rw [neg_one_mul]; exact neg_nonneg.mpr (g.seg hs).past.le⟩
    constructor
    · exact hC (u := fun s => combo x a b s) (by simp) hp (fun _ hs => (g.seg hs).deriv_linear a b)
    · rw [uIcc_comm] at hp
      exact hC (u := fun s => combo x a b s) (by simp) hp
        (fun _ hs => (g.seg (by rw [uIcc_comm]; exact hs)).deriv_linear a b)

lemma bounded_state (hx : x ≠ 0) :
    ∃ a > 0, ∃ b B, ∀ t, m.Runs (tx t x) →
      m.line.lam (tx t x) ∈ Icc a b ∧ ‖m.line.vel (tx t x)‖ ≤ B := by
  obtain ⟨C, Cp, hC⟩ := h.runs_est
  have h0 := h.eddy hx (h.runs_one hx)
  let z (t : ℝ) := combo x (1:ℝ) t 1
  have hc : ContinuousOn z (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨c, cp, lc⟩ := isCompact_Icc.exists_forall_le' hc.norm
    (fun t _ => norm_pos_iff.mpr fun he => one_ne_zero (h0.indep _ _ he).1)
  have xp : 0 < ‖X‖ := norm_pos_iff.mpr X_ne
  refine ⟨c / C / ‖X‖, by positivity, C * M / ‖X‖, C * ‖m.line.vel (tx 1 x)‖,
    fun t r => ?_⟩
  have g := h.eddy hx r
  have e : ‖combo x (1:ℝ) t t‖ = m.line.lam (tx t x) * ‖X‖ := by
    have he := g.ξ
    dsimp only at he
    rw [one_smul, ← he, Lace.ξ, norm_smul, Real.norm_of_nonneg g.lam.le]
  obtain ⟨hl, hu⟩ := hC x hx t r 1 t
  refine ⟨⟨(div_le_iff₀ xp).mpr ?_, (le_div_iff₀ xp).mpr ?_⟩, ?_⟩
  · rw [← e]
    exact (div_le_iff₀' Cp).mpr ((lc t r.time).trans hu)
  · rw [← e]
    exact hl.trans (mul_le_mul_of_nonneg_left (hM t r.time) Cp.le)
  · simpa only [zero_smul, one_smul, zero_add] using (hC x hx t r 0 1).1

lemma closed_runs (hx : x ≠ 0) : IsClosed {t | m.Runs (tx t x)} := by
  let S : Set State := {z | 0 < z.2.1 ∧ z.1 ∈ m.K}
  have he : ∀ t, m.Runs (tx t x) ↔ t ∈ Icc 0 1 ∧
      Reach m.f.evo 1 (m.f.start m.sl x) S t := by
    intro t
    simp only [runs_tx, Rig.Lives, sp_tx, tx_zero, Reach, ← Rig.state_tx]
    rfl
  obtain ⟨a, ap, b, B, hB⟩ := h.bounded_state hx
  simp only [he]
  refine closed_reach m.f.good isClosed_Icc
    (h.compact.prod ((isCompact_Icc (a := a) (b := b)).prod (isCompact_closedBall 0 B)))
    (fun _ hz => ⟨ap.trans_le hz.2.1.1, hz.1⟩)
    (fun _ _ _ hz => (h.exact_mem hz.1).domain (ap.trans_le hz.2.1.1).ne' h.low_one _) ?_
  intro t ht rg
  have r := (he t).mpr ⟨ht, rg⟩
  rw [← Rig.state_tx]
  exact ⟨r.mem, (hB _ r).1, by rw [Metric.mem_closedBall, dist_zero_right]; exact (hB _ r).2⟩

end Valid
end Model

namespace Tide

variable {a d : ℝ} {g : ℝ → ℝ}

lemma left_lt (h : HasDerivAt g d t) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[<] t, g s < g t := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE t)
  filter_upwards [ht.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with s hs hst
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hst), zero_mul] at hs
  exact sub_neg.mp hs

lemma left_gt (h : HasDerivAt g d t) (hd : d < 0) :
    ∀ᶠ s in 𝓝[<] t, g t < g s :=
  (left_lt h.neg (neg_pos.mpr hd)).mono fun _ hs => neg_lt_neg_iff.mp hs

lemma left_segment {G : ℝ → Prop} (hat : a < t)
    (he : ∀ᶠ s in 𝓝[<] t, G s) : ∃ b ∈ Ioo a t, ∀ s ∈ Ico b t, G s := by
  obtain ⟨c, hc, hg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨b, hb, hbt⟩ := exists_between (max_lt hat hc)
  exact ⟨b, ⟨(max_lt_iff.mp hb).1, hbt⟩, fun _ hs =>
    hg ⟨(max_lt_iff.mp hb).2.trans_le hs.1, hs.2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : E × ℝ → ℝ} {x₀ : E}

lemma implicit (hc : ContDiffAt ℝ k F (x₀, t)) (low : k ≠ 0)
    (hd : HasDerivAt (fun s => F (x₀, s)) d t) (hn : d ≠ 0) :
    ∃ r, ContDiffAt ℝ k r x₀ ∧ r x₀ = t ∧
      ∀ᶠ z in 𝓝 (x₀, t), F z = F (x₀, t) ↔ r z.1 = z.2 := by
  have hi : ((fderiv ℝ F (x₀, t)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hn),
      ContinuousLinearMap.ext_ring ?_⟩
    change 1 * d = _
    rw [one_mul]
    exact hd.unique ((hc.differentiableAt low).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ x₀).prodMk (hasDerivAt_id' _)))
  have h := hc.eventually_apply_eq_iff_implicitFunction low hi
  exact ⟨_, hc.contDiffAt_implicitFunction low hi, h.self_of_nhds.mp rfl, h⟩

/-- Smooth dependence of the first root looking leftward from `a`. -/
lemma cd_root {R : E → ℝ} (hc : ContDiffAt ℝ k F (x₀, R x₀)) (low : k ≠ 0)
    (hd : HasDerivAt (fun s => F (x₀, s)) d (R x₀)) (hn : d ≠ 0) (ha : R x₀ < a)
    (hz : ∀ᶠ x in 𝓝 x₀, R x ≤ a ∧ ∀ s ∈ Icc (R x) a, F (x, s) = 0 ↔ R x = s)
    (gap : ∀ s ∈ Ioc (R x₀) a, ∀ᶠ z in 𝓝 (x₀, s), F z ≠ 0) :
    ContDiffAt ℝ k R x₀ := by
  obtain ⟨r, hr, he, hroot⟩ := implicit hc low hd hn
  have hz₀ := (hz.self_of_nhds.2 _ (left_mem_Icc.mpr ha.le)).mpr rfl
  simp only [hz₀] at hroot
  have ht : Tendsto r (𝓝 x₀) (𝓝 (R x₀)) := he ▸ hr.continuousAt
  have ev : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ uIcc (r x) a, F (x, s) = 0 → r x = s := by
    refine Evolution.eventually_uIcc ht tendsto_const_nhds ?_
    rw [uIcc_of_le ha.le]
    rintro s ⟨hs, hsa⟩
    rw [← nhds_prod_eq]
    rcases hs.eq_or_lt with rfl|hlt
    · exact hroot.mono fun _ h => h.mp
    · exact (gap s ⟨hlt,hsa⟩).mono fun _ h h' => (h h').elim
  apply hr.congr_of_eventuallyEq
  filter_upwards [ev, hz, (tendsto_id.prodMk_nhds ht).eventually hroot,
    ht.eventually (gt_mem_nhds ha)] with y hy hzy hr' hra
  rcases le_total (R y) (r y) with hl|hl
  · exact (hzy.2 _ ⟨hl, le_of_lt hra⟩).mp (hr'.mpr rfl)
  · exact (hy _ (Icc_subset_uIcc ⟨hl, hzy.1⟩)
      ((hzy.2 _ (left_mem_Icc.mpr hzy.1)).mpr rfl)).symm

end Tide

namespace Model.Valid

variable (h : m.Valid k) (hx : x ≠ 0)
include h hx

lemma edge_least : IsLeast {t | m.Runs (tx t x)} (m.edge x) :=
  (h.closed_runs hx).isLeast_csInf ⟨_, h.runs_one hx⟩
    ⟨0, fun _ r => (Runs.time r).1⟩

lemma edge_runs : m.Runs (tx (m.edge x) x) := (h.edge_least hx).1

lemma runs_iff : m.Runs (tx t x) ↔ t ∈ Icc (m.edge x) 1 :=
  ⟨fun r => ⟨(h.edge_least hx).2 r, r.time.2⟩, fun ht =>
    (h.edge_runs hx).seg (mem_uIcc.mpr (Or.inr ht))⟩

lemma clock : StrictAntiOn (fun t => m.line.pos (tx t x) 0) (Icc (m.edge x) 1) := by
  have ge (s) (hs : s ∈ Icc (m.edge x) 1) := h.eddy hx ((h.runs_iff hx).mpr hs)
  have d (s) (hs : s ∈ Icc (m.edge x) 1) := hasDerivAt_pi.mp (ge s hs).deriv_pos 0
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hs => (d _ hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  have hs' := interior_subset hs
  exact (d _ hs').deriv.trans_lt (ge _ hs').past

lemma runs_bottom (r : m.Runs (tx t x)) : m.line.pos (tx t x) 0 = 0 ↔ t = 1 := by
  have e : m.line.pos (tx 1 x) 0 = 0 := by
    rw [pos_one, h.plot_rim hx, tx_zero]
  exact ⟨fun he => (h.clock hx).injOn ((h.runs_iff hx).mp r)
    ((h.runs_iff hx).mp (h.runs_one hx)) (he.trans e.symm), fun ht => ht ▸ e⟩

omit hx in
lemma grad_tip (ht : m.Tip p) : m.f.grad p = 0 := by
  have hc := h.cone ht.1
  apply ext_bil_left (h.sliced _ (ht.2.symm ▸ hc.vertex)).det_ne
  intro v
  rw [Rig.grad, ht.2, grad_bil (h.sliced _ hc.vertex), hc.crit, bil_zero_left]
  rfl

lemma runs_tip (r : m.Runs (tx t x)) : m.Tip (m.line.pos (tx t x)) ↔ t = 0 := by
  have g := h.eddy hx r
  constructor
  · intro ht
    have he := h.grad_tip ht
    have hg := g.margin.grad
    rwa [hg, tx_zero, smul_eq_zero, or_iff_left g.vel_ne, mul_eq_zero,
      or_iff_left g.lam.ne', neg_eq_zero] at he
  · intro he
    by_contra hn
    have hpos := (h.scri r.mem hn g.Ω).1
    rw [g.margin.grad, tx_zero, he, neg_zero, zero_mul, zero_smul] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos

/-- The attained endpoint is either at tick zero or at the top. -/
lemma edge_end : m.edge x = 0 ∨ m.w (m.line.pos (tx (m.edge x) x)) = 0 := by
  let a := m.edge x
  have r : m.Runs (tx a x) := h.edge_runs hx
  by_contra! hn
  have ha : 0 < a := r.time.1.lt_of_ne hn.1.symm
  have hw := (h.w_nonneg r.mem).lt_of_ne hn.2.symm
  have nt := (h.runs_tip hx r).not.mpr hn.1
  have g := h.eddy hx r
  have e : ∀ᶠ s in 𝓝[<] a,
      m.f.Lives m.sl (tx s x) ∧ 0 < m.line.lam (tx s x) ∧ m.line.pos (tx s x) ∈ m.K := by
    have htime := left_gt (hasDerivAt_pi.mp g.deriv_pos 0) g.past
    have he := (continuousAt_id.prodMk_nhds tendsto_const_nhds).eventually g.near
    have hs := g.deriv_pos.continuousAt.eventually
      ((h.local_iff r.mem nt).and (h.eventually_pos r.mem hw))
    filter_upwards [htime, he.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds]
      with s hst ge gk
    exact ⟨ge.lives, ge.lam, gk.1.mpr
      ⟨(h.time_nonneg r.mem).trans hst.le, ge.margin.scri.ge, gk.2.le⟩⟩
  obtain ⟨b, ⟨hb, hba⟩, he⟩ := left_segment ha e
  have rb : m.Runs (tx b x) := by
    have hb1 := hba.le.trans r.time.2
    rw [runs_tx, uIcc_of_ge hb1]
    refine ⟨⟨hb.le, hb1⟩, fun s hs => ?_⟩
    rcases lt_or_ge s a with lt|le
    · exact he s ⟨hs.1, lt⟩
    · exact (runs_tx.mp r).2 s (mem_uIcc.mpr (Or.inr ⟨le, hs.2⟩))
  exact hba.not_ge ((h.runs_iff hx).mp rb).1

lemma edge_zero : m.edge x = 0 ↔ m.quiet = true :=
  ⟨fun hz => ((h.runs_tip hx (h.edge_runs hx)).mpr hz).1, fun hq =>
    (h.edge_end hx).resolve_right ((h.no_top hq _).symm ▸ one_ne_zero)⟩

lemma edge_lt : m.edge x < 1 := by
  refine (h.edge_runs hx).time.2.lt_of_ne fun he => ?_
  have hz := (h.edge_end hx).resolve_left (he.symm ▸ one_ne_zero)
  rw [he, pos_one] at hz
  exact (h.rim_w (h.mem_rim hx)).ne' hz

lemma crossing {f : V 4 → ℝ} (r : m.Runs (tx t x)) (ht : 0 < t)
    (hd : DifferentiableAt ℝ f (m.line.pos (tx t x)))
    (htr : fderiv ℝ f (m.line.pos (tx t x)) (m.f.grad (m.line.pos (tx t x))) < 0) :
    ∃ d > 0, HasDerivAt (fun s => f (m.line.pos (tx s x))) d t := by
  have g := h.eddy hx r
  rw [g.margin.grad, tx_zero, map_smul, smul_eq_mul, neg_mul, neg_mul, neg_lt_zero] at htr
  exact ⟨_, pos_of_mul_pos_right htr (mul_pos ht g.lam).le,
    hd.hasFDerivAt.comp_hasDerivAt t g.deriv_pos⟩

lemma crossing_top (r : m.Runs (tx t x)) (hw : m.w (m.line.pos (tx t x)) = 0) :
    ∃ d > 0, HasDerivAt (fun s => m.w (m.line.pos (tx s x))) d t := by
  have ht : 0 < t := by
    refine r.time.1.lt_of_ne fun he => ?_
    have hq := ((h.runs_tip hx r).mpr he.symm).1
    exact one_ne_zero ((h.no_top hq _).symm.trans hw)
  have htr := (h.transverse r.mem hw (h.eddy hx r).margin.scri).2
  rw [topGrad, grad_bil_rev (h.sliced _ r.mem)] at htr
  exact h.crossing hx r ht
    ((h.cd_w r.mem hw).self_of_nhds.differentiableAt (h.eddy hx r).wheel.not_zero) htr

lemma runs_top (r : m.Runs (tx t x)) :
    m.w (m.line.pos (tx t x)) = 0 ↔ m.quiet = false ∧ t = m.edge x := by
  constructor
  · intro hw
    obtain ⟨d, dp, hd⟩ := h.crossing_top hx r hw
    refine ⟨Bool.eq_false_iff.mpr (fun hq => one_ne_zero ((h.no_top hq _).symm.trans hw)),
      (((h.runs_iff hx).mp r).1.eq_or_lt.resolve_right ?_).symm⟩
    intro hlt
    obtain ⟨s, ⟨hs, hst⟩, he⟩ := left_segment hlt (left_lt hd dp)
    have rs := (h.runs_iff hx).mpr ⟨hs.le, hst.le.trans r.time.2⟩
    exact ((he _ (left_mem_Ico.mpr hst)).trans_eq hw).not_ge (h.w_nonneg rs.mem)
  · rintro ⟨hq, rfl⟩
    exact (h.edge_end hx).resolve_left ((h.edge_zero hx).not.mpr (Bool.eq_false_iff.mp hq))

lemma cd_edge : ContDiffAt ℝ k m.edge x := by
  cases hq : m.quiet
  · have r := h.edge_runs hx
    have g := h.eddy hx r
    have hw := (h.runs_top hx r).mpr ⟨hq, rfl⟩
    obtain ⟨d, dp, hd⟩ := h.crossing_top hx r hw
    let F : V 3 × ℝ → ℝ := fun z => m.w (m.line.pos (tx z.2 z.1))
    have hc : ContDiffAt ℝ k F (x, m.edge x) :=
      (h.cd_w r.mem hw).self_of_nhds.comp (x, m.edge x)
        (g.cd_pos.comp (x, m.edge x) (contDiffAt_snd.tx contDiffAt_fst))
    apply cd_root hc g.wheel.not_zero hd dp.ne' (h.edge_lt hx)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      exact ⟨(h.edge_lt hy).le,
        fun _ hs => (h.runs_top hy ((h.runs_iff hy).mpr hs)).trans
          ((and_iff_right hq).trans eq_comm)⟩
    · intro s hs
      have rs := (h.runs_iff hx).mpr (Ioc_subset_Icc_self hs)
      have hw' := (h.w_nonneg rs.mem).lt_of_ne
        (fun he => hs.1.ne' ((h.runs_top hx rs).mp he.symm).2)
      exact (((h.eddy hx rs).cd_pos.comp (x, s)
        (contDiffAt_snd.tx contDiffAt_fst)).continuousAt.eventually
          (h.eventually_pos rs.mem hw')).mono (fun _ hp => hp.ne')
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((eventually_ne_nhds hx).mono fun _ hy => (h.edge_zero hy).mpr hq)

end Model.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
