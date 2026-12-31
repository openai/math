module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sampling at the carrier frequency

We often have a `2π`-periodic function `g(t,θ)` observed on the slice
`θ = L t`. This slice already detects the function up to negligible
errors if `g` varies slowly in the first variable and `L` is large.
We also record an averaging version.

"Negligible" is with reference to a Laser scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Sampling

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow
open Set Filter Ultra Stab.Laser
open scoped FastInstances FastInstances.Normed

variable {W : Scale} {A B D : Hy ℝ}

/-! ## Interpolation without loss -/

/-- A tiny gain, iterated enough times, pays any polynomial loss. -/
lemma iterate_gain (h : B ≲[W.poly] A) (hD : D ≺[W.sub] 1) (hp : Ev (0 < D))
    (j : ℕ) : ∃ k ≥ j, B * D^k ≲[W.sub] A := by
  have g : 1 ≺[W.sub] D⁻¹ := by ugrow [hD, hp]
  have gd : Huge 0 D⁻¹ := by
    intro x hx
    have s : x ≲[W.sub] 1 := (W.sub.bound_one).mpr (hx.subpow_ok _)
    ugrow [s, g, hp]
  obtain ⟨n, hn⟩ := (Scale.poly_iff ⟨_, gd⟩).mp
    (h.mono ((W.huge.poly_le_iff_lt gd).mpr g))
  refine ⟨n+j, Nat.le_add_left .., .of_abs_le ?_⟩
  have d1 : Ev (D ≤ 1) := by ugrow [hD]
  filter_upwards [hp, d1, hn] with i dp d1 hn
  change |B| ≤ D⁻¹ ^ n * |A| at hn
  rw [abs_mul, abs_pow, abs_of_pos dp]
  calc
    _ ≤ (D⁻¹ ^ n * |A|) * D^n := mul_le_mul hn
      (pow_le_pow_of_le_one dp.le d1 (Nat.le_add_right ..)) (by positivity) (by positivity)
    _ = |A| := by rw [mul_right_comm, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Promote a bound on the values to the jets at no (power) loss,
assuming a priori jet bounds worse by a fixed polynomial factor. -/
lemma all_of_val {f : Hy (E → F)} {x : Hy E}
    (h : B ≲[W.poly] A)
    (ha : ∀ y : Hy E, ‖y-x‖ ≺[W.sub] 1 → ‖f y‖ ≲[W.sub] A)
    (hb : ∀ y : Hy E, ‖y-x‖ ≺[W.sub] 1 → AllJetAt W.sub B f y) :
    AllJetAt W.sub A f x := by
  intro j
  refine JetAt.of_iter (hb x (by simp only [sub_self, norm_zero]; ugrow []) j).cd fun i hi =>
    Budget.Bound.of_tiny_mul_pow ((Budget.PowClosed.const j).of_le hi) fun D hD hp => ?_
  obtain ⟨k, hj, hk⟩ := iterate_gain h hD hp j
  exact iteratedFDeriv_interp (.const k) ha (fun y hy => hb y hy k) hD.bound hk
    (hi.mono fun hi => hi.trans hj)

variable [CompleteSpace F]

lemma sub_bound {b : Budget} {f : Hy (E → F)} {x y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b B f z) :
    ‖f x - f y‖ ≲[b] B * ‖x-y‖ := by
  have d : Ev (∀ z ∈ segment ℝ x y, ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz 1).cd
  have s : Ev (‖f x - f y‖ ≤ ‖chord f (x,y)‖ * ‖x-y‖) := by
    filter_upwards [d] with i d
    rw [← chord_apply_sub d]
    exact ContinuousLinearMap.le_opNorm ..
  ugrow [s, (AllJetAt.chord h).val]

/-- Dense sample criterion, quantitative in the mesh. -/
lemma grid {f : Hy (E → F)}
    (hB : B ≲[W.poly] 1)
    (hf : ∀ y : Hy E, ‖y‖ ≺[W.sub] 1 → AllJetAt W.sub B f y)
    (hD : D ≺[W.sub] 1)
    (hg : ∀ x : Hy E, ‖x‖ ≺[W.sub] 1 → ∃ y : Hy E,
      ‖x-y‖ ≲[W.sub] D ∧ ‖f y‖ ≺[W.poly] 1)
    (A : Hy ℝ) (hA : 1 ≲[W.poly] A)
    (x : Hy E) (hx : ‖x‖ ≺[W.sub] 1) :
    AllJetAt W.sub A f x := by
  let d : Hy ℝ := |D|+W.a
  have dp : Ev (0 < d) := by unfold d; ugrow [W.a_pos]
  have ds : d ≺[W.sub] 1 := by unfold d; ugrow [hD,W.a_sub]
  have de : 1 ≲[W.poly] d := by unfold d; ugrow [W.a_poly,W.a_pos]
  have dd : D ≲[W.sub] d := by unfold d; ugrow [W.a_pos]
  have hd (n : ℕ) : 1 ≲[W.poly] d^n := by simpa using de.pow n
  let M : Hy ℝ := |B|+1
  have hm : M ≐[W.poly] 1 := by unfold M; ugrow [hB]
  -- Bootstrap the value bound by the dense samples + the current
  -- first derivative bound. Feed each improvement back to the derivative.
  suffices ∀ n : ℕ, ∀ y : Hy E, ‖y‖ ≺[W.sub] 1 → AllJetAt W.sub (M*d^n) f y by
    obtain ⟨k, _, hk⟩ := iterate_gain (hm.1.trans hA) ds dp 0
    exact (this k x hx).mono hk
  intro n
  induction n with
  | zero => exact fun y hy => (hf y hy).mono (by unfold M; simp only [pow_zero]; ugrow [])
  | succ n ih =>
    simp only [pow_succ]
    have m1 : 1 ≲[W.poly] M * (d^n*d) := by ugrow [hm,hd n,de]
    intro y hy
    have hy' (z : Hy E) (hz : ‖z-y‖ ≺[W.sub] 1) : ‖z‖ ≺[W.sub] 1 := by vgrow! [hz,hy]
    refine all_of_val (hB.trans m1) (fun z hz => ?_) (fun z hz => hf z (hy' z hz))
    obtain ⟨u, hu, fu⟩ := hg z (hy' z hz)
    have step : ‖f z - f u‖ ≲[W.sub] M * d^n * ‖z-u‖ := sub_bound fun t ht => ih t (by
      have l : Ev (‖t-z‖ ≤ ‖z-u‖) := by
        filter_upwards [ht] with i h
        simpa only [Metric.mem_closedBall, dist_eq_norm] using
          segment_subset_closedBall_left z u h
      vgrow! [l,hy' z hz,hu,hD])
    vgrow! [step, hu.trans dd, fu, m1, W.sub_le]

lemma negl_of_test {x : Hy ℝ} (h : ∀ A : Hy ℝ, 1 ≲[W.poly] A → x ≲[W.sub] A) :
    x ≺[W.poly] 1 := by
  intro hx
  have f := h (W.a*x) (by ugrow [W.a_poly,hx])
  exact W.a_sub (by ugrow [f,hx])

/-! ## Carrier observations -/

open Real
variable {L : Hy ℝ}

private lemma to_phase (hL : 1 ≺[W.sub] L) (p : ℝ) (hp : 0 < p) (t θ c : Hy ℝ) :
    ∃ u : Hy ℝ, ∃ n : Hy ℤ,
      t-u ≲[W.sub] L⁻¹ ∧ Ev (L*u+c = θ+n • p) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (fun [UIdx] =>
    (existsUnique_add_zsmul_mem_Ico hp θ (L*t+c)).exists))
  let u : Hy ℝ := (θ+n • p-c)/L
  have nl : Ev (L ≠ 0) := by ugrow [hL]
  have eq : Ev (L*u+c = θ+n • p) := nl.mono fun l => by
    unfold u
    rw [mul_div_cancel₀ _ l, sub_add_cancel]
  refine ⟨u,n,?_,eq⟩
  have h : Ev (|L*(t-u)| ≤ p) := by
    filter_upwards [hn,eq] with i hn eq
    rw [←eq] at hn
    rw [mul_sub, abs_le]
    rcases hn with ⟨l,r⟩
    constructor
    · linarith only [r]
    · exact (sub_nonpos.mpr (le_of_add_le_add_right l)).trans hp.le
  ugrow [h,hL]

/-- Sampling in a halo. For a general angular center θ, translate g first
and subtract θ in c. High derivatives in t here refer to a rescaled
variable; accordingly L is also scaled. -/
lemma carrier {g : Hy (ℝ × ℝ → F)}
    (hL : 1 ≺[W.sub] L)
    (hB : B ≲[W.poly] 1)
    (hf : ∀ x : Hy (ℝ × ℝ), ‖x‖ ≺[W.sub] 1 → AllJetAt W.sub B g x)
    (hp : ∀ t : Hy ℝ, t ≺[W.sub] 1 →
      Ev (Function.Periodic (fun θ => g (t,θ)) (2*π)))
    (c : Hy ℝ)
    (hs : ∀ t : Hy ℝ, t ≺[W.sub] 1 → ‖g (t,L*t+c)‖ ≺[W.poly] 1)
    (hA : 1 ≲[W.poly] A) :
    AllJetAt W.sub A g 0 := by
  refine grid hB hf (D := L⁻¹) (by ugrow [hL]) ?_ A hA 0 (by vgrow [])
  intro x hx
  obtain ⟨u, n, d, e⟩ := to_phase hL _ two_pi_pos x.1 x.2 c
  have hu : u ≺[W.sub] 1 := by vgrow! [hx,hL,d]
  have eq : Ev (g (u,L*u+c) = g (u,x.2)) := by
    filter_upwards [hp u hu,e] with i hp e
    rw [e]
    exact hp.zsmul n x.2
  have ex : Ev (x - (u,x.2) = (x.1-u,0)) := .of_forall (Prod.ext rfl (sub_self _))
  exact ⟨(u,x.2), by vgrow [ex,d], by vgrow [eq,hs u hu]⟩

/-! ## Averaging of odd modes -/

open Filter Topology Metric MeasureTheory
open scoped ContDiff

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Criterion for negligibility of the integral of the actual (angle-zero)
slice. We ask for slow variation of the demodulation along a single family
of parallel lines. -/
lemma odd_integral (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant]
    {g : Hy (E × ℝ → F)}
    {v x₀ : Hy E}
    (hL : 1 ≺[W.sub] L)
    (hB : B ≲[W.poly] 1)
    (hc : Ev (ContDiff ℝ ∞ g))
    (ho : Ev (∀ x, Function.Antiperiodic (fun θ => g (x,θ)) π))
    (hs : Ev (∀ x θ, 1 < ‖x-x₀‖ → g (x,θ) = 0))
    (hd : ∀ (x : Hy E) (θ : Hy ℝ),
      AllJetAt W.sub B (fun t : ℝ => g (x+t • v, θ-L*t)) 0) :
    ‖∫ x, g (x,0) ∂μ‖ ≺[W.poly] 1 := by
  -- The integral is now a function of an angle alone. Use translation
  -- invariance to see that it varies slowly on many periods.
  let l : Hy (ℝ → F) := fun θ => ∫ x, g (x,θ) ∂μ
  let k : Hy (ℝ → F) := fun t => l (-(L*t))
  let s := closedBall (0 : E) 2
  have hk (t : Hy ℝ) : AllJetAt W.sub B k t := by
    let f : Hy (ℝ → E → F) := fun u x => g (x+x₀+u • v,-(L*t) - L*u)
    let p : Hy (ℝ → F) := fun u => ∫ x in s, f u x ∂μ
    have hp : AllJetAt W.sub B p 0 := by
      refine fun j => (.mono (.setIntegral_compact'
        (.of_forall (fun [UIdx] => isCompact_closedBall ..))
        ?_ (fun y _ => hd (y+x₀) (-(L*t)) j)) (by ugrow []))
      intro y _
      filter_upwards [hc] with i h
      exact ((h.of_le (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := ↑j)))).comp
        (f := fun u : ℝ × E => (u.2+x₀+u.1 • v,-(L*t) - L*u.1)) (by fun_prop)).contDiffAt
    refine (AllJetAt.comp_add_left (-t)
      (hp.congr_point (.of_forall (neg_add_cancel _).symm))).congr ?_
    filter_upwards [hs] with i hs
    have b : ∀ᶠ u : ℝ in 𝓝 t, ‖(-t+u) • v‖ < 1 :=
      (show Continuous fun u : ℝ => ‖(-t+u) • v‖ by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [b] with u b
    change (∫ x, g (x,-(L*u)) ∂μ) = ∫ x in s, f (-t+u) x ∂μ
    rw [← integral_add_right_eq_self (fun x => g (x,-(L*u))) (x₀+(-t+u) • v)]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [f, add_assoc, mul_add, mul_neg, sub_add_eq_sub_sub, sub_self, zero_sub]
    intro x hx
    apply hs
    simp only [s, mem_closedBall, dist_zero_right, not_le] at hx
    rw [add_right_comm, add_sub_cancel_right]
    have n := norm_sub_le (x+(-t+u) • v) ((-t+u) • v)
    rw [add_sub_cancel_right] at n
    linarith only [n,hx,b]
  have odd : Ev (Function.Antiperiodic l π) := by
    filter_upwards [ho] with i h
    intro θ
    unfold l
    rw [← integral_neg]
    simp_rw [show ∀ x, g (x,θ+π) = -g (x,θ) from fun x => h x θ]
  refine negl_of_test fun A hA => ?_
  suffices ‖k 0 + k 0‖ ≲[W.sub] A by
    simp only [k,l,mul_zero,neg_zero, ← two_smul ℝ, norm_smul] at this
    ugrow [this]
  refine (grid (f := fun t => k t + k 0) hB
    (fun t _ => (hk t).add (.const (hk 0).val)) (D := (-L)⁻¹) (by ugrow [hL]) ?_ A hA 0
    (by vgrow [])).val
  intro x _
  have h : 1 ≺[W.sub] -L := by ugrow [hL]
  obtain ⟨y,n,d,e⟩ := to_phase h _ two_pi_pos x π 0
  refine ⟨y, by ugrow [d], ?_⟩
  have z : Ev (k y + k 0 = 0) := by
    filter_upwards [odd,e] with i o e
    rw [add_zero, neg_mul] at e
    have p : Function.Periodic l (2*π) := by simpa [two_smul,two_mul] using o.periodic
    have h := o 0
    rw [zero_add] at h
    unfold k
    rw [e, p.zsmul n π, mul_zero, neg_zero,h,neg_add_cancel]
  vgrow [z]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Sampling
