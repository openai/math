module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Chamber.Material.SensingAperture
import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofBase
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff

namespace StableCascade.Chamber.Material

open scoped FastNormed FastVector

local notation "Field" => ℝ → R3 → R3

namespace Scope
variable {m : Scope} {k K : ℕ} {B : ℝ}

/-! ## Chords -/

def chord (m : Scope) (x y : R3) (p : ℝ × R3) :=
  m.chart m.X x p - m.chart m.X (x-y) p

variable {p : ℝ × R3}

/-- Uniform control of chord jets in a neighborhood of center. -/
lemma Steady.chord (hs : m.Steady B K) (hk : k ≤ K) :
    ∀ᶠ p in 𝓝 0, ∀ x y, JetBoundAt k 2 1 (fun q => m.chord x y q - y) p (‖y‖/(2*B)) := by
  filter_upwards [m.eventually_mem, (hs.deform.order hk).persist m.J_reg
    (A' := (2*B)⁻¹) (by pay [hs.large]),
    (hs.small.order hk).persist m.d_reg (lt_add_one _)] with p hp hj hd
  intro x y
  let f (t : ℝ) := m.chart m.d (x-y+t • y)
  let g (t : ℝ) q := m.chart m.J (x-y+t • y) q y
  rw [show (fun q => m.chord x y q - y) = fun q => f 1 q - f 0 q by
    funext q; simp [Scope.chord, chart, f, d, ξ]; abel]
  refine jetAt_path f g ?_ ?_ ?_ ((hd _).smooth.sub (hd _).smooth)
  · intro t _
    have hc : Continuous (fun z : ℝ × (ℝ × R3) => m.time z.2) := by unfold time; fun_prop
    filter_upwards [hc.continuousAt.eventually (m.open_.eventually_mem hp)] with q hq
    have h₁ : HasDerivAt (fun s => m.ξ (x-y+s • y) q.2) y q.1 := by
      simpa only [ξ, one_smul] using (((hasDerivAt_id' q.1).smul_const y).const_add (x-y)).add_const
        (m.r • q.2.2)
    exact (m.d_reg.diff hq _).hasFDerivAt.comp_hasDerivAt _ h₁
  · intro t _
    refine ContDiffAt.clm_apply (ContDiffAt.of_le (m.J_reg.comp (by exact hp) ?_ ?_)
      (nat_le_infty k)) contDiffAt_const
    · unfold time; fun_prop
    · unfold ξ; fun_prop
  · exact fun t _ => ((hj _).clm_apply (.const y)).weaken (by pay [hs.large])

/-! ## Kernel envelopes -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An envelope controls the kernel at comparable lengths,
with jet radius proportional to length. -/
def Envelope (B : ℝ) (k : ℕ) (S : R3 → E) (M : R3 → ℝ) : Prop :=
  ∀ y, y ≠ 0 → ∀ z : R3, ‖y‖/2 ≤ ‖z‖ → ‖z‖ ≤ 2*‖y‖ →
    JetBoundAt k 2 (‖y‖/(2*B)) S z (M y)

variable {M : R3 → ℝ}

lemma Envelope.stronglyMeasurable {S : R3 → E} (h : Envelope B k S M) : StronglyMeasurable S :=
  ContinuousOn.stronglyMeasurable_of_countable_compl (s := {0}ᶜ)
    (fun y hy => (h y hy y (by pay) (by pay)).smooth.continuousAt.continuousWithinAt) (by simp)

lemma Envelope.chord {S : R3 → E} (h : Envelope B k S M)
    (hs : m.Steady B K) (hk : k ≤ K) (x : R3) :
    ∀ᶠ p in 𝓝 0, ∀ y, y ≠ 0 →
      JetBoundAt k 2 1 (fun q => S (m.chord x y q)) p (M y) := by
  filter_upwards [hs.chord hk] with p hp
  intro y hy
  have hj := hp x y
  have hb : |‖m.chord x y p‖-‖y‖| ≤ ‖y‖/2 :=
    (abs_norm_sub_norm_le ..).trans (hj.norm_le.trans (by pay [hs.large]))
  rw [abs_le] at hb
  have hg := h y hy (m.chord x y p) (by linarith) (by linarith [norm_nonneg y])
  have hc : ContDiffAt ℝ k (m.chord x y) p := by
    simpa using hj.smooth.add (contDiffAt_const (c := y))
  exact hg.comp' hc ((jetSeminorm_sub_const hc y).symm.trans_le hj.hle)

variable {S : R3 → E →L[ℝ] F} {f : ℝ → R3 → E}

/-- Changing variables by the trajectory, using label corresponding
to chart center x-y for the source. -/
lemma chart_conv (hp : m.time p ∈ m.I) (x : R3) :
    m.chart (m.pull (fun t => kconv S (f t))) x p =
      ∫ y, S (m.chord x y p) (m.chart (m.pull f) (x-y) p) := by
  rw [chart, pull, kconv, ← (m.preserving hp).integral_comp (m.embedding hp),
    ← integral_sub_left_eq_self _ _ (m.ξ x p)]
  simp only [chord, chart, pull]
  simp_rw [show ∀ y, m.ξ (x-y) p = m.ξ x p - y by intro; unfold ξ; abel]

variable {A : ℝ}

/-- Change variables to estimate convolution in the pulled jet budget.
This also does all the differentiation at the singularity: we have
jet bounds on the integrand in a neighborhood, with an integrable
bound thanks to the envelope and cancellation on chords. -/
lemma Pulls.conv (h : m.Pulls k f A) (hf : SmoothPer m.L m.I f)
    (hs : m.Steady B K) (hk : k ≤ K) (he : Envelope B k S M) (hi : Integrable M) :
    m.Pulls k (fun t => kconv S (f t)) ((∫ y, M y) * A) := by
  intro x
  obtain ⟨U, hU, ho, hm⟩ := mem_nhds_iff.mp ((he.chord hs hk x).and (m.eventually_mem.and
    (h.costs.persist (m.pull_reg hf) (lt_add_one A))))
  let g y p := S (m.chord x y p) (m.chart (m.pull f) (x-y) p)
  have ae : ∀ᵐ y : R3, y ≠ 0 := volume.ae_ne 0
  have hsm : SmoothIntegrand (k : ℕ∞ω) g volume U := by
    refine smoothIntegrand_of_jetNorm_fd (σ := 2) ho zero_lt_one (hi.mul_const (A+1)) ?_ ?_
    · filter_upwards [ae] with y hy
      intro p hp
      exact ((hU hp).1 y hy).clm_apply ((hU hp).2.2 _)
    intro p hp
    have hp' := (hU hp).2.1
    have hc : Continuous (fun y => m.ξ (x-y) p) := by unfold ξ; fun_prop
    have hh : Continuous (fun y => m.chord x y p) :=
      continuous_const.sub ((m.X_diff hp').continuous.comp hc)
    have cf := Differentiable.continuous ((m.pull_reg hf).diff hp')
    exact ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((he.stronglyMeasurable.comp_measurable hh.measurable).prodMk
        (cf.comp hc).stronglyMeasurable)).aestronglyMeasurable
  rw [← integral_mul_const]
  refine ((SmoothIntegrand.integralJetAt hsm hm).bound (hi.mul_const A) ?_).congr
    (m.eventually_mem.mono fun _ hp => chart_conv hp x)
  filter_upwards [ae] with y hy
  exact ((hU hm).1 y hy).clm_apply (h _)

open Metric KernelProof

private lemma Pulls.major (h : m.Pulls k f A) (hf : SmoothPer m.L m.I f)
    (hs : m.Steady B K) (hk : k ≤ K) {D : ℝ} (hi : Major M D)
    (he : ∀ y, y ≠ 0 → ∀ z ∈ tsupport S, ‖y‖/2 ≤ ‖z‖ → ‖z‖ ≤ 2*‖y‖ →
      JetBoundAt k 2 (‖y‖/(2*B)) S z (M y)) :
    m.Pulls k (fun t => kconv S (f t)) (D*A) := by
  refine (h.conv hf hs hk ?_ hi.int).weaken (mul_le_mul_of_nonneg_right hi.mass h.nonneg)
  intro y hy z hz hz'
  by_cases hu : z ∈ tsupport S
  · exact he y hy z hu hz hz'
  exact (JetBoundAt.zero.congr (notMem_tsupport_iff_eventuallyEq.mp hu)).weaken (hi.nonneg y)

/-! ## Splitting -/

/-- Besides assumptions for calculus, largeness of B, room in
the period for kernel splitting and control on logarithmic loss. -/
structure Stable (m : Scope) (B : ℝ) (K : ℕ) : Prop extends Steady m B K where
  high : Large B
  fits : 2*m.r ≤ m.L
  log : Real.log (m.L/m.r) ≤ 129*B

variable [KernelTheory] {C : ℝ}
variable {P : ℝ → R3 → E →L[ℝ] F}

lemma Pulls.near_conv (h : m.Pulls k f A) (hf : SmoothPer m.L m.I f)
    (hs : m.Stable B K) (hk : k ≤ K) (hp : RieszBound 1 C P) (hc : C ≤ B) :
    m.Pulls k (fun t => kconv (P (2*m.r)) (f t)) (B^4*m.r*A) := by
  have hr : 0 < 2*m.r := by pay [m.size]
  refine (h.major hf hs.toSteady hk ((major_ball zero_lt_one hr 0).mul (sq_nonneg B)) ?_).weaken ?_
  · intro y hy z hz hz1 _
    have hy' := norm_pos_iff.mpr hy
    have hmem := reaches hp hr hz
    rw [mem_closedBall, dist_zero_right] at hmem
    rw [weight_mem (by rw [mem_closedBall, dist_zero_right]; linarith), dist_zero_left]
    refine ((hp.jetNorm _ (norm_pos_iff.mp (by linarith)) k).shrink
      (by pay [hp.one_le, hc, hz1, hy'])).weaken ?_
    norm_num
    pay [hs.large, hp.one_le, hc, hy', hz1]
  · rw [Real.rpow_one]
    pay [hs.high.shell, hs.large, m.size, h.nonneg, shellC_pos (d := 3)]

lemma Pulls.far_conv (h : m.Pulls k f A) (hf : SmoothPer m.L m.I f)
    (hs : m.Stable B K) (hk : k ≤ K) (hp : RieszBound 0 C P) (hc : C ≤ B) :
    m.Pulls k (fun t => kconv (kernelTail P m.L (2*m.r)) (f t)) (B^8*A) := by
  have hr : 0 < 2*m.r := by pay [m.size]
  have hl : m.r ≤ m.L := by pay [m.size, hs.fits]
  refine (h.major hf hs.toSteady hk ((major_log m.size hl 0).mul (sq_nonneg B)) ?_).weaken ?_
  · intro y hy z hz hz1 hz2
    have hy' := norm_pos_iff.mpr hy
    have sp := Split.full hr (.inr hs.fits)
    have hi := sp.inner hp hz
    have ho := sp.outer hp hz m.pos
    rw [weight_mem (by
      rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right]
      constructor <;> linarith), dist_zero_left]
    refine ((hp.tail_jetNorm (.inr hs.fits) z k).shrink
      (by pay [hp.one_le, hc, hz1, hy'])).weaken ?_
    norm_num
    pay [hs.large, hp.one_le, hc, hy', hz1]
  · pay [hs.high.shell, hs.large, h.nonneg, shellC_pos (d := 3), hs.log,
      Real.log_nonneg ((one_le_div m.size).mpr hl)]

/-- Near convolution: pay r⁻¹ for gradient and compensate by small kernel.
Far: put derivative on kernel. -/
lemma Pulls.gradient_bs {u : Field} (h : m.Pulls (k+1) u A)
    (hu : SmoothPer m.L m.I u) (hs : m.Stable B K) (hk : k+1 ≤ K) :
    m.Pulls k (fun t => fderiv ℝ (biotSavart m.L (u t))) (B^9*A) := by
  have hr : 0 < 2*m.r := by pay [m.size]
  have smooth := hu.lin m.pos m.open_ (.biotSavart hr)
  simp_rw [biotSavart_eq_conv] at smooth ⊢
  have hn := (h.near_conv hu hs hk bsKernel_bound hs.high.near).gradient hs.toSteady hk smooth
  have hp := (bsKernel_bound (𝕜 := ℝ)).kd
  rw [sub_self] at hp
  have hf := (h.order (Nat.le_succ _)).far_conv hu hs (by omega) hp hs.high.far
  refine ((hn.add hf).weaken (by pay [hs.large, m.size, h.nonneg])).congr ?_
  intro t ht x
  have hc := (hu.cx.slice t ht).smooth.continuous
  obtain ⟨hd, he⟩ := bsKernel_bound.fderiv_tail_conv hc (.inl m.pos) hr
  rw [bsKernel_bound.split_conv zero_lt_one hc (.inl m.pos) hr,
    fderiv_add (smooth.diff ht x) (hd.differentiable (by simp) x), he]

lemma Pulls.bs_curl {u : Field} (h : m.Pulls (k+1) u A)
    (hu : SmoothPer m.L m.I u) (hs : m.Stable B K) (hk : k+1 ≤ K) :
    m.Pulls k (fun t => biotSavart m.L (Analysis.VectorCalculus.curl (u t))) (B^10*A) := by
  refine ((h.gradient_bs hu hs hk).curl.weaken (by pay [hs.large, h.nonneg])).congr ?_
  exact fun t ht => congrFun (biotSavart_curl
    ((hu.cx.slice t ht).smooth.of_le (by per_order)) (.inl m.pos))

end Scope

/-! ## Bootstrap in time radius -/

namespace Priced

variable {X : Type*} [TopologicalSpace X] {S : Set X} {P Q : X → ℝ → Prop}

lemma and (h : Priced S P) (hq : Priced S Q) :
    Priced S (fun x a => P x a ∧ Q x a) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, hq⟩ := hq
  exact ⟨_, hc.sup hd, fun x hx a => (and_congr (h x hx a) (hq x hx a)).trans max_le_iff.symm⟩

lemma mul {b : ℝ} (h : Priced S P) (hb : 0 < b) : Priced S (fun x a => P x (a*b)) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨_, hc.div_const b, fun x hx a => (h x hx _).trans (div_le_iff₀ hb).symm⟩

end Priced

namespace Scope

/-- Simultaneous budget. Bootstrap C = 1, target C = 1/2. -/
def Candidate (m : Scope) (K : ℕ) (B : ℝ) (w : Field) (C : ℝ) : Prop :=
  m.Costs K m.d (C*(B^2)⁻¹) ∧
  m.Costs K m.J (C*(B^2)⁻¹) ∧
  m.Pulls K w (C*B^2) ∧
  m.Pulls K (selfVel m.L w) (C*B^2)

/-- Compatible setup and scope; the latter can dial its time scale δ
independently of setup time scale a. -/
structure Scene (m : Scope) (K : ℕ) (B ν T a : ℝ) (H w : Field) : Prop
    extends Setup K B m.L ν T m.s a m.I H m.v w where
  scale : rx B ν T = m.r
  high : Large B

/-- Bootstrap hypothesis. -/
structure Ready (m : Scope) (K : ℕ) (B ν T a : ℝ) (H w : Field) : Prop
    extends m.Scene K B ν T a H w where
  candidate : m.Candidate K B w 1
  rate : |m.δ| ≤ a

variable {m : Scope} {K k : ℕ} {B ν T a : ℝ} {H w : Field}

lemma zero_jets (m : Scope) :
    JetBoundOn K 2 m.r (m.d m.s) univ 0 ∧ JetBoundOn K 2 m.r (m.J m.s) univ 0 := by
  rw [m.d_init, m.J_init]
  exact ⟨fun _ _ => .zero, fun _ _ => .zero⟩

namespace Scene

variable (h : m.Scene K B ν T a H w)

include h

lemma big : 16 ≤ B := h.high.big

lemma fine : m.r ≤ (B^2)⁻¹ := by
  rw [← h.scale]; pay [h.two, h.rx_le, h.rx_pos]

lemma ratio : ν / m.r^2 = B^256/T := by rw [← h.scale, h.rx_eq]

lemma turn (d : ℝ) : (m.turn d).Scene K B ν T a H w :=
  ⟨h.toSetup, h.scale, h.high⟩

variable [KernelTheory]

lemma priced :
    Priced (Icc 0 a) (fun d => (m.turn d).Candidate K B w) := by
  have hd := m.priced_turn m.d_reg K (Icc 0 a)
  have hJ := m.priced_turn m.J_reg K (Icc 0 a)
  have hw := m.priced_turn (m.pull_reg h.smooth.2) K (Icc 0 a)
  have hq := m.priced_turn (m.pull_reg h.smooth_self) K (Icc 0 a)
  have hs : 0 < B^2 := by pay [h.two]
  exact (hd.mul (inv_pos.mpr hs)).and ((hJ.mul (inv_pos.mpr hs)).and
    ((hw.mul hs).and (hq.mul hs)))

lemma start (he : m.δ = 0) : m.Candidate K B w 1 := by
  obtain ⟨hw, hq, -⟩ := h.initial h.high
  rw [h.scale] at hw hq
  refine ⟨(Costs.of_init m.zero_jets.1 he).weaken ?_, (Costs.of_init m.zero_jets.2 he).weaken ?_,
    (Pulls.of_init hw he).weaken ?_, (Pulls.of_init hq he).weaken ?_⟩ <;> pay [h.big]

end Scene

namespace Ready

variable (h : m.Ready K B ν T a H w)

include h

/-! ### Dynamics under the bootstrap hypothesis

First this gives the scope bounds, w and q bounds, and velocity
by ambient comparison. Now we can get ∇q (by singular estimates)
and ∇v at affordable cost one order lower. Combine with the equations
to bound material derivatives two orders lower.
-/

lemma steady : m.Steady B K where
  large := h.big
  order := h.order_le
  fine := h.fine
  small := by simpa using h.candidate.1
  deform := by simpa using h.candidate.2.1

lemma stable : m.Stable B K where
  toSteady := h.steady
  high := h.high
  fits := by pay [m.size, h.fine, h.big, h.period]
  log := by rw [← h.scale]; exact h.log_rx

lemma w_pull : m.Pulls K w (B^2) := by simpa using h.candidate.2.2.1

lemma q_pull : m.Pulls K (selfVel m.L w) (B^2) := by simpa using h.candidate.2.2.2

lemma v_pull : m.Pulls K m.v (B^3) :=
  (((ambient h.steady h.radius h.rate h.joint).add h.q_pull).weaken
    (by pay [h.big])).congr (fun t ht => congrFun (h.velocity t ht))

variable [KernelTheory]

lemma q_gradient (hk : k+1 ≤ K) :
    m.Pulls k (fun t => fderiv ℝ (selfVel m.L w t)) (B^12) :=
  ((h.w_pull.order hk).gradient_bs h.smooth.2 h.stable hk).weaken (by pay [h.big])

lemma v_gradient (hk : k+1 ≤ K) : m.Pulls k (fun t => fderiv ℝ (m.v t)) (B^13) := by
  have hg := ambient_gradient h.steady h.radius h.rate h.joint hk
  refine ((hg.add (h.q_gradient hk)).weaken (by pay [h.big])).congr ?_
  intro t ht x
  rw [h.velocity t ht, fderiv_add (h.ambient.diff ht x) (h.smooth_self.diff ht x)]

lemma w_dt (hk : k+2 ≤ K) : m.Pulls k (md m.v w) (B^300/T) := by
  have hf := ((h.w_pull.order hk).lap h.steady hk h.smooth.2).const_smul ν
  have hg := (h.v_gradient (k := k) (by omega)).clm_apply (h.w_pull.order (by omega))
  refine ((hf.add hg).weaken ?_).congr (fun _ ht => h.md_w ht)
  pay [h.big, h.ratio, h.past, h.past_le, h.visc, m.size]

lemma flux_pull (hk : k+1 ≤ K) :
    m.Pulls k (flux ν m.v w) (B^270/T) := by
  have hc := ((h.w_pull.order hk).gradient h.steady hk h.smooth.2).curl.const_smul ν
  refine (((h.v_pull.cross h.w_pull).order (by omega)).sub hc).weaken ?_
  pay [h.big, h.ratio, h.past, h.past_le, h.visc, m.size, h.fine]

lemma q_dt (hk : k+2 ≤ K) :
    m.Pulls k (md m.v (selfVel m.L w)) (B^300/T) := by
  have hf := (h.flux_pull hk).bs_curl h.smooth_flux h.stable (by omega)
  have hg := (h.q_gradient (k := k) (by omega)).clm_apply (h.v_pull.order (by omega))
  refine ((hf.add hg).weaken ?_).congr (fun _ ht => h.md_self ht)
  pay [h.big, h.past, h.past_le]

/-- Improve all four budgets by integrating the dynamics. -/
lemma step : m.Candidate K B w (1/2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h.order
  obtain ⟨hw, hq, -⟩ := h.initial h.high
  rw [h.scale] at hw hq
  have hd := (h.v_pull.order (Nat.le_add_right k 2)).costs
  have hj := Jdot_cost h.steady (Nat.le_add_right k 2) (h.v_gradient (by omega))
  refine ⟨
    (hd.grow m.d_dt m.d_reg m.zero_jets.1).weaken ?_,
    (hj.grow m.J_dt m.J_reg m.zero_jets.2).weaken ?_,
    ((h.w_dt le_rfl).grow h.smooth.2 hw).weaken ?_,
    ((h.q_dt le_rfl).grow h.smooth_self hq).weaken ?_⟩
  all_goals pay [h.big, h.rate, h.radius, h.radius_le, h.past, h.past_le]

end Ready

variable [KernelTheory]

/-- Close at δ = a, by ramping from 0 to a. -/
lemma Scene.close (h : m.Scene K B ν T m.δ H w) :
    m.Ready K B ν T m.δ H w := by
  refine ⟨h, h.priced.bootstrap h.radius.le ((h.turn 0).start rfl) ?_,
    le_of_eq (abs_of_pos h.radius)⟩
  intro d hd hc
  have hr : (m.turn d).Ready K B ν T m.δ H w :=
    ⟨h.turn d, hc d (right_mem_Icc.mpr hd.1), le_trans (abs_of_nonneg hd.1).le hd.2⟩
  exact ⟨_, by norm_num, hr.step⟩

/-! ## Memory -/

namespace Ready
variable (h : m.Ready K B ν T m.δ H w) {f : Field} {A : ℝ}
include h

/-- At full radius we can iterate D, losing two orders and paying
a multiple of inverse time radius per iteration. -/
lemma pulse (hf : SmoothPer m.L m.I f) (hj : m.Pulls (k+2) f A) (hk : k+2 ≤ K) :
    m.Pulls k (D m.L ν m.v w f) (B^128/m.δ*A) := by
  have ht := hj.md hf h.radius
  have hg := (h.v_gradient (k := k) (by omega)).transp.clm_apply (hj.order (by omega))
  have hl := (hj.lap h.steady hk hf).const_smul ν
  have hb :=
    ((hj.order (l := k+1) (by omega)).bs_curl hf h.stable (by omega)).cross
      (h.w_pull.order (by omega))
  refine ((((ht.add hg).sub hl).sub hb).weaken ?_).congr ?_
  · have hk' := h.steady.cast hk
    push_cast at hk'
    pay [h.big, h.radius, h.radius_le, h.past, h.past_le, h.ratio, m.size, h.visc,
      hj.nonneg, hk', Nat.cast_nonneg (α := ℝ) k]
  · intro t _ x
    rw [D, md, lieOne, advect_eq_fderiv, jacobian_eq_fderiv, add_assoc]

lemma pulses (hf : SmoothPer m.L m.I f) (hj : Ambient K B m.s m.δ f A)
    (j : ℕ) (hK : 2*j ≤ K) :
    m.Pulls (K-2*j) (memory m.L ν m.v w f j) (B^8*(B^128/m.δ)^j*A) := by
  induction j with
  | zero =>
    rw [memory, pow_zero, Nat.mul_zero, Nat.sub_zero]
    exact ((ambient h.steady h.radius h.rate hj).cross h.w_pull).weaken
      (by pay [h.big, (hj 0).nonneg])
  | succ j ih =>
    have hm := ih (by omega)
    rw [show K-2*j = K-2*(j+1)+2 by omega] at hm
    rw [memory, pow_succ]
    exact (h.pulse (h.smooth_memory hf j) hm (by omega)).weaken (by apply le_of_eq; ring)

end Ready
end Scope

open Scope

variable [KernelTheory]

variable {K : ℕ} {B L ν T s a : ℝ} {I : Set ℝ} {H v w : Field}
  (h : Setup K B L ν T s a I H v w)

def Setup.scope : Scope where
  v := v
  L := L
  I := I
  s := s
  r := rx B ν T
  δ := a
  pos := h.pos
  open_ := h.open_
  interval := h.interval
  mem := h.mem
  size := h.rx_pos
  smooth := h.smooth.1
  div := h.div_v

/-- Material readings estimate. -/
theorem eventually_material :
    ∀ᶠ B in atTop, MaterialBounds B := by
  filter_upwards [eventually_large] with B hb
  intro K L ν T s a I H v w h
  have hc : h.scope.Scene K B ν T h.scope.δ H w := ⟨h, rfl, hb⟩
  have hr := hc.close
  refine ⟨hr.w_pull.reads hr.steady le_rfl hc.scale h.smooth.2, (h.initial hb).2.2, ?_⟩
  intro f A hf hj j hK
  exact (hr.pulses hf hj j hK).reads hr.steady (by omega) hc.scale (h.smooth_memory hf j)

end StableCascade.Chamber.Material

end

end OAI.MathematicalPhysics.NavierStokes
