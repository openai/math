module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bounds
import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.Analysis.NormEstimates.Triangle

/-!
# Second velocity estimates on the active chart

Complete the velocity bounds using the spectator moment comparison
(`Match`), under a `Limit`. In particular the directional prices
at U labels are suitable for using the frame estimates.

## Reading exterior velocity from weak data

The observer is near the working region. For distant sources,
the impulse weak norm is just tested on a periodized row of the
tail kernel; close to the observer we use tails in the fields.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set _root_.MeasureTheory Metric
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration

namespace Quiet
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {L A B : ℝ} {m : R3 → R3}

/-- Test a weak moment against a localized operator-valued cut. -/
lemma box (hL : 0 < L) (h : Quiet L m B A) (hm : Continuous m)
    {K : R3 → R3 →L[ℝ] F} (hk : JetBoundOn 2 1 1 K univ B)
    {r} (hs : Function.support K ⊆ closedBall 0 r) (hr : r < L / 2) :
    ‖∫ y, K y (m y)‖ ≤ A := by
  have supp : Function.support (fun y => K y (m y)) ⊆ closedBall 0 r :=
    fun y hy => hs (fun e => hy (by simp [e]))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := perBox L) (fun _ hy =>
      not_not.mp (fun hn => hy (ball_subset_perBox L ((supp hn).trans_lt hr))))]
  obtain ⟨g, hg, eq⟩ := exists_dual_vector'' ℝ (∫ x in perBox L, K x (m x))
  rw [RCLike.ofReal_real_eq_id, id_eq] at eq
  rw [← eq, ← g.integral_comp_comm
    (continuous_integrableOn_perBox (hf := (hk.contDiff.continuous.clm_apply hm)) L)]
  -- The test vector field is the dual of each periodized kernel row.
  let dual : (R3 →L[ℝ] ℝ) ≃ₗᵢ[ℝ] R3 := (InnerProductSpace.toDual ℝ R3).symm
  have hj : JetBoundOn 2 1 1 (fun y => dual (g.comp (periodize L K y))) univ B :=
    fun _ hz =>
      have j := JetBoundOn.periodize (hj := hk) hL hr hs _ hz
      ((((JetBoundAt.const g).weaken hg).clm_comp j).isom dual).weaken (one_mul _).le
  refine Eq.trans_le ?_ ((le_abs_self _).trans (h _ ?_ hj))
  · refine setIntegral_congr_fun (measurableSet_perBox _) fun y hy => ?_
    beta_reduce
    rw [dot_comm, dot_eq_inner, (eventually_periodize hL hr hy).self_of_nhds K hs]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := m y) (y := g.comp (K y))).symm
  · exact (isPer_periodize L K).comp (fun T => dual (g.comp T))

end Quiet

namespace Phys.Fast

variable {d : Rigging}

/-- Far piece with velocity kernel (or derivative kernel). -/
lemma outside [RieszTheory] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : d.OK) {m} {A}
    (hm : Quiet d.L m (weight d) A) (hc : Continuous m)
    {s C} (hs : s = (0 : ℝ) ∨ s = -1)
    {K : ℝ → R3 → R3 →L[ℝ] F} (hk : RieszBound s C K) (le : C ≤ d.p.tierBudget 1)
    {y} (hy : ‖y‖ ≤ d.p.seat) :
    ‖kconv (kernelTail K d.L (radius d)) m y‖ ≤ A := by
  refine hm.box h.length_pos hc (K := fun z => kernelTail K d.L (radius d) (y - z))
    ?_ ?_ (r := 0.4 * d.L) (by linarith only [h.length_pos])
  · intro z _
    have j := hk.tail_jetNorm (r := radius d) (L := d.L)
      (.inr (by payfund [h.length_lower])) (y - z) 2
    simp only [sub_eq_add_neg] at j ⊢
    refine (JetBoundAt.pull (a := y) (-1 : Mat 3 3)
      ((j.lower 1).scale (show 1 ≤ d.p.E ^ 50 by payfund [])) ?_).weaken ?_
    · payfund [le, hk.one_le]
    · rcases hs with rfl | rfl <;> payfund [le, hk.one_le]
  · intro z hz
    rw [mem_closedBall, dist_zero_right]
    have hi : ‖y - z‖ ≤ 3 * d.L / 8 :=
      le_of_not_gt fun gt => hz (hk.tail_far (by payfund []) (by payfund [h.length_lower]) gt)
    rw [norm_sub_rev] at hi
    have hy' : ‖y‖ ≤ 0.01 * d.L := by payfund [h.length_lower, hy]
    linarith only [hi, hy', h.length_pos, norm_sub_norm_le z y]

/-- Fixed constants paid here. -/
class Fees (p : TierBudgets) : Prop where
  mild : TailBS.C ≤ p.tierBudget 0
  kernel : newtonC ≤ p.tierBudget 0

open Filter in
lemma Fees.eventually : ∀ᶠ p in funded, Fees p := by
  filter_upwards [pennies TailBS.C, pennies newtonC] with p h g using ⟨h, g⟩

/-- Value and gradient along a set of directions. -/
structure Ping (v : R3 → R3) (y : R3) (X : Mat 3 3) (A : ℝ) (C : ℝ := A) : Prop where
  diff : DifferentiableAt ℝ v y
  val : ‖v y‖ ≤ A
  grad : ‖fderiv ℝ v y * X‖ ≤ C

variable {y : R3} {f g : R3 → R3} {A B C D : ℝ} {X : Mat 3 3}

lemma Ping.raise (h : Ping f y X A C) (a : A ≤ B) (c : C ≤ D) : Ping f y X B D :=
  ⟨h.diff, h.val.trans a, h.grad.trans c⟩

lemma Ping.weaken (h : Ping f y X A) (hab : A ≤ B) : Ping f y X B :=
  h.raise hab hab

lemma Ping.add (h : Ping f y X A C) (b : Ping g y X B D) :
    Ping (f + g) y X (A + B) (C + D) :=
  ⟨h.diff.add b.diff, (norm_add_le ..).trans (add_le_add h.val b.val),
    by rw [fderiv_add h.diff b.diff, add_mul]
       exact (norm_add_le ..).trans (add_le_add h.grad b.grad)⟩

variable [KernelTheory] [Fees d.p]

lemma distant (h : d.OK) (hy : ‖y‖ ≤ d.p.seat) (hx : ‖X‖ ≤ 1)
    (hm : Quiet d.L f (weight d) A) (hc : ContDiff ℝ 1 f) :
    Ping (biotSavart d.L (curl f) - biotSavart (radius d) (curl f)) y X A := by
  have hr : 0 < radius d := by payfund []
  rw [TailBS.tail_eq hr h.length_pos hc]
  have hk := lerayKernel_bound (𝕜 := ℝ)
  obtain ⟨sm, der⟩ := hk.fderiv_tail_conv hc.continuous (.inl h.length_pos) hr
  refine ⟨sm.differentiable (by simp) y,
    outside h hm hc.continuous (.inl rfl) hk (by payfund [Fees.kernel (p := d.p)]) hy, ?_⟩
  rw [der]
  exact comp_bound_left (outside h hm hc.continuous (.inr (by norm_num)) hk.kd
    (by payfund [Fees.kernel (p := d.p), hk.one_le]) hy) hx

lemma from_near {r} (hr : 0 < r) (hl : r ≤ radius d) (hx : ‖X‖ ≤ 1)
    (hc : ContDiff ℝ 1 f)
    (ha : JetBoundOn 1 1 1 f (closedBall y (radius d)) (d.p.bond 8800)⁻¹) :
    Ping (biotSavart r f) y X (d.p.bond 8800)⁻¹ := by
  obtain ⟨a, b⟩ := TailBS.near_C1 hr hc (A := (d.p.bond 8800)⁻¹)
    (x := y) fun z hz =>
      have j := ha z (closedBall_subset_closedBall hl hz)
      ⟨j.norm_le, by simpa using j.fderiv_le one_pos le_rfl⟩
  exact ⟨(contDiff_biotSavart (k := 1) hc (.inl hr)).differentiable (by simp) y,
    by payfund [hr, hl, a, Fees.mild (p := d.p)],
    by payfund [hr, hl, b, hx, Fees.mild (p := d.p)]⟩

end Phys.Fast
end VorticityPreparation.LayerGeneration

/-! ## Application to fast strain -/

open Filter
open scoped Topology FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open VortexLayer LP
variable {d : Rigging} {k : ℕ} {t : ℝ} {x : Exposure d k}

namespace Exposure

/-- Velocity from ideal spectator, or zero for the variation. -/
def model (x : Exposure d k) (δ) (t) := biotSavart d.L (curl (x.ideal δ t))

lemma model_true [KernelTheory] (x : Exposure d k) : x.model true t = 0 := by
  change biotSavart _ (curl 0) = _
  rw [curl_op.zero, biotSavart_zero]

end Exposure

namespace Fast

namespace View

variable (h : View x t)
include h

lemma quiet_region (δ) {y} (hy : d.sfire t y ≤ 0) :
    curl (x.m .S δ t - x.ideal δ t) =ᶠ[𝓝 y] x.vor .S δ t := by
  have g := ((h.spect.mask.reg.slice _ h.now).smooth.continuous.continuousAt (x := y)).eventually
    (gt_mem_nhds (hy.trans_lt zero_lt_one))
  have hz : (x.ideal δ t) =ᶠ[𝓝 y] 0 := by
    cases δ with
    | true => rfl
    | false =>
      exact g.mono fun z lt => not_not.mp fun ne =>
        lt.ne (x.w.license.ripple.ideal.inside _ h.time z ne)
  rw [← h.curl_m]
  apply eventuallyEq_diffOp curl_op
  exact (EventuallyEq.rfl.sub hz).trans (by rw [sub_zero])

variable [KernelTheory]

lemma model (δ) {z} (hz : z ∈ d.U.dom) :
    Ping (x.model δ t) (d.U.F t z) (col d t z) (d.p.T ^ (-0.15 : ℝ) / d.p.V) := by
  cases δ with
  | true =>
    rw [x.model_true]
    constructor
    · exact differentiableAt_const _
    · simp; pay []
    · simp; pay []
  | false =>
    have hf := x.w.license.ripple.ideal
    obtain ⟨a, b⟩ := hf.far _ h.time (d.U.F t z)
      (by payfund [h.chartU.near _ h.row _ hz, h.length_lower])
      (fun _ hy => le_trans (by payfund [h.q]) (h.safe.spectator _ h.fast _ hz _ hy))
    exact show Ping (x.w.r.u d t) .. from
      ⟨(hf.u_reg.slice t h.time).smooth.differentiable (by simp) _,
        by payfund [a],
        by payfund [b, h.norm_col hz, h.span_cap, h.q]⟩

end View

lemma View.ideal_quiet (h : View x t) (δ) :
    Quiet d.L (x.ideal δ t) 1000 (d.p.E ^ (-29 : ℝ) / d.p.V) := by
  cases δ with
  | true =>
    intro J _ _
    change |samplePair d.L 0 J| ≤ _
    rw [samplePair.zero]; pay []
  | false =>
    intro J p j
    let c := (1000 : ℝ)⁻¹
    have g := (j.const_smul c).weaken (show _ ≤ 1 by norm_num [c])
    have a : |samplePair d.L (x.ideal false t) (c • J)| ≤ _ :=
      x.w.license.ripple.ideal.moment t h.time _
        ⟨g.contDiff.of_le (by decide), p.comp (c • ·)⟩ fun y =>
        max_le (g y trivial).norm_le
          (by simpa using! (g y trivial).fderiv_le one_pos (by decide))
    rw [samplePair.smul_right] at a
    unfold c at a
    payfund [a]

lemma Limit.spectator_quiet (h : Limit x t) (m : Match x t) (δ) :
    Quiet d.L (x.m .S δ t) 1000 (d.p.E ^ (-28 : ℝ) / d.p.V) := by
  have c := ((x.ideal_reg δ).slice _ h.time).smooth.continuous
  have q := ((m δ).test (show 1000 ≤ _ by payfund [])).add (h.ideal_quiet δ)
    (((h.mHigh .S δ).slice h.now).smooth.continuous.sub c) c
  rw [sub_add_cancel] at q
  exact q.mono (by payfund [])

/-- Moment condition needed by the environment. -/
lemma Limit.moment (h : Limit x t) (m : Match x t) (δ) :
    MomentSmall d.L (x.total.vortex δ t) (d.p.V⁻¹ * d.p.T ^ (-20 : ℝ)) := by
  have u (i) : MomentSmall d.L (x.vor i δ t) (d.p.E ^ (-26 : ℝ) / d.p.V) := by
    rw [← h.curl_m]
    apply Quiet.curl_small h.length_pos _ le_rfl (((h.mHigh i δ).down 1).slice h.now)
    cases i
    · exact (Quiet.small h.length_pos (h.active_m δ)).mono
        (by payfund [h.lengthShort, h.length_pos])
    · exact (h.spectator_quiet m δ).mono (by payfund [])
    · exact (Quiet.small h.length_pos (fun y => (h.current.pilot y).1 δ)).mono
        (by payfund [h.lengthShort, h.length_pos])
  have c i := ((h.wHigh i δ).slice h.now).smooth.continuous
  rw [h.sum _ _ h.now]
  exact (((u .A).add (u .S) (c _) (c _)).add (u .P) ((c _).add (c _)) (c _)).mono
    (by payfund [])

lemma Limit.floats (h : Limit x t) : x.w.floats x.u 140000 t := by
  constructor
  · intro y
    change ‖x.m .A false t y + x.m .S false t y + x.m .P false t y‖ ≤ _
    payfund [h.global_m .A false y, h.global_m .S false y, h.global_m .P false y]
  · intro y
    change ‖x.vor .A false t y + x.vor .S false t y + x.vor .P false t y‖ ≤ _
    payfund [h.global_w .A y, h.global_w .S y, h.global_w .P y]

variable [KernelTheory]

namespace Limit

variable (h : Limit x t) {z : R3} (hz : z ∈ d.U.dom)
include h hz

/-- Compared with the model: in the far kernel by the weak estimate,
in the near kernel because both sources are tiny on the active chart. -/
lemma spectator [Fees d.p] (m : Match x t) (δ) :
    Ping (biotSavart d.L (x.vor .S δ t) - x.model δ t) (d.U.F t z) (col d t z)
      (d.p.E ^ (-26 : ℝ) / d.p.V) := by
  have a : ContDiff ℝ 2 (x.m .S δ t) := (((h.mHigh .S δ).down 2).slice h.now).smooth
  have b : ContDiff ℝ 2 (x.ideal δ t) := ((x.ideal_reg δ).slice t h.time).smooth.of_le (by decide)
  have sub : ContDiff ℝ 2 (x.m .S δ t - x.ideal δ t) := a.sub b
  have lin : curl (x.m .S δ t - x.ideal δ t) = curl (x.m .S δ t) - curl (x.ideal δ t) :=
    funext fun y => curl_op.sub (a.differentiable (by decide) y) (b.differentiable (by decide) y)
  rw [Exposure.model, ← h.curl_m, ← biotSavart_sub (contDiff_curl a (k := 1) (by decide)).continuous
    (contDiff_curl b (k := 1) (by decide)).continuous (.inl h.length_pos), ← lin]
  have hx : ‖col d t z‖ ≤ 1 := by payfund [h.norm_col hz, h.prices]
  have dist := distant h.zone.toOK (h.chartU.near t h.row _ hz) hx (m δ)
    (sub.of_le (by decide))
  have near := from_near (by payfund []) le_rfl hx (contDiff_curl sub (by decide))
    (y := d.U.F t z) fun y hy =>
      have low := (h.remote hz hy).1
      (((h.tail_w (i := .S) (low.trans (by norm_num)) δ).congr
        (h.quiet_region δ low)).weaken (by payfund []))
  have both := dist.add near
  rw [sub_add_cancel] at both
  exact both.weaken (by payfund [])

variable {r : ℝ}

omit hz in
private lemma bs_diff (i δ) (hr : r ∈ Ranges d) :
    Differentiable ℝ (biotSavart r (x.vor i δ t)) :=
  (contDiff_biotSavart (k := 1) (((h.wHigh i δ).down 1).slice h.now).smooth
    (.inl hr.1)).differentiable (by simp)

variable [SonarLaw d.p ℝ]

lemma active_ping (δ) (hr : r ∈ Ranges d) :
    Ping (biotSavart r (x.vor .A δ t)) (d.U.F t z) (col d t z) (d.p.E ^ (-26 : ℝ) / d.p.V) :=
  ⟨h.bs_diff _ _ hr _, (h.active_bs δ hz hr).1, (h.active_bs δ hz hr).2⟩

lemma pilot_ping (δ) (hr : r ∈ Ranges d) :
    Ping (biotSavart r (x.vor .P δ t)) (d.U.F t z) (col d t z) (d.p.E ^ (-26 : ℝ) / d.p.V) := by
  have g := h.sonar (fun y => (h.current.pilot y).1 δ) (by payfund []) hr
  refine ⟨h.bs_diff _ _ hr _, (g.sup _).trans (by payfund []), ?_⟩
  have far := g.far (d := radius d) (by constructor <;> payfund []) fun _ hy =>
    (h.tail_w (i := .P) ((h.remote hz hy).2.trans (by norm_num)) δ).norm_le
  payfund [far, h.norm_col hz, h.prices]

variable [Fees d.p]

lemma model_bs (m : Match x t) (δ) :
    Ping (biotSavart d.L (x.total.vortex δ t) - x.model δ t) (d.U.F t z) (col d t z)
      (d.p.E ^ (-25 : ℝ) / d.p.V) := by
  rw [h.bs_sum _ h.length_pos, add_sub_right_comm, add_sub_assoc]
  exact (((h.active_ping hz δ h.range).add (h.spectator hz m δ)).add
    (h.pilot_ping hz δ h.range)).weaken (by payfund [])

lemma near_bs (δ) :
    Ping (biotSavart (nearScale d / d.R t) (x.total.vortex δ t)) (d.U.F t z) (col d t z)
      (d.p.E ^ (-25 : ℝ) / d.p.V) := by
  have hr : nearScale d / d.R t ∈ Ranges d := by
    unfold nearScale
    constructor <;> payfund [h.prices, h.length_lower]
  have g := from_near hr.1 (by unfold nearScale; payfund [h.prices])
    (X := col d t z) (by payfund [h.norm_col hz, h.prices])
    (((h.wHigh .S δ).down 1).slice h.now).smooth
    (fun _ hy => (h.tail_w ((h.remote hz hy).1.trans (by norm_num)) δ).weaken (by payfund []))
  rw [h.bs_sum _ hr.1]
  exact (((h.active_ping hz δ hr).add g).add (h.pilot_ping hz δ hr)).weaken (by payfund [])

/-- Apart from the model velocity, all other contributions (including
those external to the packets) are small even in frame derivatives. -/
lemma discrepancy (m : Match x t) (δ) :
    Ping (x.v δ t - x.model δ t) (d.U.F t z) (col d t z)
      (d.p.T ^ (-0.91 : ℝ) / d.p.V) (d.p.E ^ (-21 : ℝ) / d.p.V) := by
  have e : Ping (x.env δ t) (d.U.F t z) (col d t z)
      (d.p.T ^ (-0.92 : ℝ) / d.p.V) (d.p.E ^ (-22 : ℝ) / d.p.V) := by
    have e := h.env δ (d.U.F t z)
    exact ⟨e.smooth.differentiableAt (by simp), e.norm_le,
      by payfund [e.fderiv_le one_pos le_rfl, h.norm_col hz, h.prices]⟩
  have both := e.add (h.model_bs hz m δ)
  rw [Exposure.env, ← add_sub_assoc, sub_add_cancel] at both
  exact both.raise (by payfund []) (by payfund [])

lemma active_velocity (m : Match x t) (δ) :
    Ping (x.v δ t) (d.U.F t z) (col d t z) (d.p.T ^ (-0.13 : ℝ) / d.p.V) := by
  have g := (h.discrepancy hz m δ).add (h.model δ hz)
  rw [sub_add_cancel] at g
  exact g.raise (by payfund []) (by payfund [])

omit hz in
lemma labeled (m : Match x t) (δ) {y} (hy : Label d t y z) :
    Ping (x.v δ t) y (col d t z) (d.p.T ^ (-0.13 : ℝ) / d.p.V) := by
  obtain ⟨hz, j, rfl⟩ := hy
  have g := h.active_velocity hz m δ
  refine ⟨(h.air δ).smooth.differentiable one_ne_zero _, ?_, ?_⟩
  · rw [(h.air δ).per.perShift]; exact g.val
  · rw [(h.air δ).per.fderiv.perShift]; exact g.grad

end Limit
end Fast
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
