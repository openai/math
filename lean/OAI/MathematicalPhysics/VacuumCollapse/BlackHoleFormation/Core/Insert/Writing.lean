module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert.Script
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VariesAt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Average
import Mathlib.MeasureTheory.Group.Integral

/-!
# Writing the polynomial program

Given a target, write a script (`ScriptAPI`). First we show the kind of
control we get by programming the wind accurately. Then we construct
inward-pointing polynomial approximants to the target and store the result
with an allowance for the background field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Core.Insert
open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped SmoothBranching.FastInstances _root_.ContDiff Topology
open Stat (disk)

/-!
## How accurately do we need to program the wind?

Approximation in value (for velocity and toll) and space derivative
(of velocity) suffices. No time-derivative bounds: time in the
normalized flow corresponds to very *long* physical time, during
which the chamber winds are only approximately stationary locally.

Proof by ODE comparison, including first variation.
-/

namespace Control

lemma target_performance (Q : Stat.Target) :
    Performance (target Q) Q.path Q.turn.cost where
  smooth _ _ _ _ := (Q.smooth.of_le (by decide)).contDiffAt
  diff t _ _ _ := (Q.smoothX.differentiable (by simp)).differentiableAt.comp _
    ((differentiableAt_const t).prodMk differentiableAt_id)
  start _ _ := Eventually.of_forall Q.start
  evolves t ht _ _ := Eventually.of_forall (Q.evolves t ht)
  pay x _ :=
    let h : Continuous (fun t => Q.q (Q.path t x)) :=
      Q.smoothq.continuous.comp
        (Q.smooth.continuous.comp (continuous_id.prodMk continuous_const))
    ⟨_, intervalIntegral.integral_same .., Q.integrated x,
      fun t _ => (h.integral_hasStrictDerivAt 0 t).hasDerivAt⟩

variable {F : Field} {go : ℝ → V 2 → V 2} {fare : V 2 → ℝ} {x : V 2}

lemma lift_start (h : Performance F go fare) (hx : x ∈ disk) (v : V 2) :
    lift go 0 (x, v) = (x, v) := by
  refine Prod.ext (h.start x hx).self_of_nhds ?_
  change fderiv ℝ (go 0) x v = v
  rw [(h.start x hx).fderiv_eq, fderiv_id]
  rfl

/-- Flow of first variations; commute time and data derivatives. -/
lemma lift_evolves (h : Performance F go fare) (hx : x ∈ disk)
    (v : V 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => lift go s (x, v)) (rhs F t (lift go t (x, v))).2 t := by
  let b y := (F (t, y)).2
  have hc := h.smooth t ht x hx
  have he := h.evolves t ht x hx
  have hv : VariesAt 2 (fun s => go (s+t)) x (go t) (b ∘ go t) := by
    refine ⟨?_, by simp, ?_⟩
    · have c : ContDiffAt ℝ (↑(2 : ℕ)) (Function.uncurry go) (0+t, x) := by
        rwa [zero_add, Nat.cast_ofNat]
      exact c.comp (0, x) ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
    · exact he.mono fun y hy => HasDerivAt.comp_add_const 0 t (by rwa [zero_add])
  have d := (hv.directional v (m := 1) le_rfl le_rfl).deriv
  have hd : DifferentiableAt ℝ (go t) x :=
    (hc.differentiableAt (by decide)).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [fderiv_comp x (show DifferentiableAt ℝ b (go t x) from h.diff t ht x hx) hd,
      ← sub_self t] at d
  have hv' := d.comp_sub_const t t
  simp only [sub_add_cancel] at hv'
  exact he.self_of_nhds.prodMk hv'

lemma lift_bound (Q : Stat.Target) : ∃ R : ℝ,
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ disk, ∀ v : V 2, ‖v‖ ≤ 1 →
      ‖lift Q.path t (x, v)‖ + 1 ≤ R := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (disk ×ˢ Metric.closedBall (0 : V 2) 1)) :=
    isCompact_Icc.prod ((isCompact_rad_le _).prod (isCompact_closedBall ..))
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn
    (cd_lift Q.smooth).continuous.continuousOn
  refine ⟨M+1, fun t ht x hx v hv => ?_⟩
  have h := hM (t, x, v) ⟨ht, hx, mem_closedBall_zero_iff.mpr hv⟩
  exact add_le_add_left h 1

lemma rhs_lip (Q : Stat.Target) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      dist (rhs (target Q) t u) (rhs (target Q) t v) ≤ K * dist u v := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : TV) R) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨K, h⟩ := (cd_rhs (cd_target Q)).contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc ..).prod (convex_closedBall ..)) hc
  refine ⟨K, K.2, fun t ht u v hu hv => ?_⟩
  have hl := h.dist_le_mul (t, u) ⟨ht, mem_closedBall_zero_iff.mpr hu⟩
    (t, v) ⟨ht, mem_closedBall_zero_iff.mpr hv⟩
  have : dist (t, u) (t, v) = dist u v := by rw [Prod.dist_eq]; simp
  rwa [this] at hl

/-- Small forcing gives small final error; we need the
differential estimate only while the error stays at most one. -/
lemma barrier {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y y' : ℝ → ℝ × TV,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (y' t) t) →
      y 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ 1 → ‖y' t‖ ≤ ε + K * ‖y t‖) →
      ‖y 1‖ ≤ d := by
  let B t := Real.exp ((K+1) * (t-1)) * min d 1
  have hBp : 0 < B 0 := mul_pos (Real.exp_pos _) (lt_min hd one_pos)
  have hB : Monotone B := fun _ _ h =>
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right h _) (add_nonneg hK zero_le_one)))
      (lt_min hd one_pos).le
  have hB' (t) : HasDerivAt B (B t + K * B t) t := by
    have cm := ((((hasDerivAt_id' t).sub_const 1).const_mul (K+1)).exp.mul_const (min d 1))
    rw [← one_add_mul, add_comm 1]
    rw [mul_one, mul_comm _ (K+1), mul_assoc] at cm
    exact cm
  have hB1 : B 1 = min d 1 := by simp only [B, sub_self, mul_zero, Real.exp_zero, one_mul]
  obtain ⟨ε, he, he'⟩ := exists_between hBp
  refine ⟨ε, he, fun y y' hy h0 hs => ?_⟩
  have hc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  suffices ‖y 1‖ ≤ B 1 from this.trans (hB1.trans_le (min_le_left ..))
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary hc
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by rw [h0, norm_zero]; exact hBp.le) hB' ?_ ⟨zero_le_one, le_rfl⟩
  intro t ht heq
  have h := hs t (Ico_subset_Icc_self ht)
    (heq.trans_le ((hB ht.2.le).trans (hB1.trans_le (min_le_right ..))))
  rw [heq] at h
  exact h.trans_lt (add_lt_add_left (he'.trans_le (hB ht.1)) _)

/-- Full trajectory including the toll. -/
lemma path (h : Performance F go fare) (hx : x ∈ disk) (v : V 2) :
    ∃ y : ℝ → ℝ × TV, y 0 = (0, x, v) ∧ (y 1).1 = fare x ∧
      (∀ t, (y t).2 = lift go t (x, v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (rhs F t (y t).2) t := by
  obtain ⟨z, h0, h1, hz⟩ := h.pay x hx
  exact ⟨fun t => (z t, lift go t (x, v)), Prod.ext h0 (lift_start h hx v),
    h1, fun _ => rfl, fun t ht => (hz t ht).prodMk (lift_evolves h hx v ht)⟩

theorem exists_control (Q : Stat.Target) :
    ∃ R ε, 0 < ε ∧ Control Q R ε := by
  obtain ⟨R, hb⟩ := lift_bound Q
  obtain ⟨K, hK, hl⟩ := rhs_lip Q R
  have hd : 0 < Q.tol / 8 := div_pos Q.tol_pos (by norm_num)
  obtain ⟨ε, he, hbarr⟩ := barrier hK hd
  refine ⟨R, ε, he, ?_⟩
  intro F go fare hp hc
  have hmain (x) (hx : x ∈ disk) (v : V 2) (hv : ‖v‖ ≤ 1) :
      |fare x - Q.turn.cost x| ≤ Q.tol / 8 ∧
      dist (go 1 x) (Q.turn.go x) ≤ Q.tol / 8 ∧
      ‖(fderiv ℝ (go 1) x - fderiv ℝ Q.turn.go x) v‖ ≤ Q.tol / 8 := by
    obtain ⟨a, a0, a1, atv, ha⟩ := path hp hx v
    obtain ⟨b, b0, b1, btv, hb'⟩ := path (target_performance Q) hx v
    suffices hs : ‖a 1 - b 1‖ ≤ Q.tol / 8 by
      rw [← dist_eq_norm, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff,
        a1, b1, atv, btv] at hs
      rw [← Q.endpoint, sub_apply, ← dist_eq_norm]
      exact hs
    refine hbarr (fun t => a t - b t) _
      (fun t ht => (ha t ht).sub (hb' t ht)) (by rw [a0, b0, sub_self]) ?_
    intro t ht hsmall
    have hu : ‖(b t).2‖ + 1 ≤ R := btv t ▸ hb t ht x hx v hv
    have hu' : ‖(b t).2‖ ≤ R := (le_add_of_nonneg_right zero_le_one).trans hu
    have step : dist (a t).2 (b t).2 ≤ ‖a t - b t‖ := by
      rw [← dist_eq_norm, Prod.dist_eq (x := a t)]
      exact le_max_right ..
    have hw : ‖(a t).2‖ ≤ R := calc
      _ ≤ ‖(b t).2‖ + dist (a t).2 (b t).2 := by
        rw [add_comm, ← dist_zero_right, ← dist_zero_right (b t).2]
        exact dist_triangle ..
      _ ≤ _ := (add_le_add le_rfl (step.trans hsmall)).trans hu
    rw [← dist_eq_norm]
    exact (dist_triangle ..).trans (add_le_add
      (hc t ht _ hw).le
      ((hl t ht _ _ hw hu').trans (mul_le_mul_of_nonneg_left step hK)))
  have hzero : ‖(0 : V 2)‖ ≤ 1 := by simp
  refine ⟨fun x hx => (hmain _ hx 0 hzero).2.1, ?_, ?_⟩
  · exact fun x hx => ContinuousLinearMap.opNorm_le_of_unit_norm hd.le
      (fun v hv => (hmain _ hx v hv.le).2.2)
  · intro x hx
    rw [sub_zero]
    exact (hmain _ hx 0 hzero).1

end Control

open SmoothBranching.Sphere

section Peak

/-!
## Polynomial approximation in the space variables

Technique: integrate translates of compactly supported functions
against powers of a polynomial peaked at zero, then write in translated
coordinates. We get smooth coefficients in parameters for free.
-/

open MeasureTheory

/-- Dot product with polynomial entries. -/
lemma dot_poly {n m : ℕ} {p q : V 2 → V 2}
    (hp : IsPoly id n p) (hq : IsPoly id m q) :
    IsPoly id (n+m) (fun x => p x ⬝ᵥ q x) :=
  IsPoly.sum fun i _ => (hp.apply i).mul (hq.apply i)

lemma self_poly : IsPoly id 1 (fun x : V 2 => x) :=
  IsPoly.pi (IsPoly.coord id)

lemma exists_peak {K : Set (V 2)} (hK : IsCompact K) (h0 : K ∈ 𝓝 0) :
    ∃ P : Peak K 0, ContDiff ℝ ∞ P.base ∧
      ∀ y, IsPoly id 2 (fun x => P.base (y - x)) := by
  obtain ⟨z, _, hz⟩ := hK.exists_isMaxOn ⟨0, mem_of_mem_nhds h0⟩
    (continuous_rad.pow 2).continuousOn
  let C := (rad z)^2 + 1
  have hC : (rad z)^2 < C := lt_add_one _
  let w (x : V 2) := C - (rad x)^2
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub contDiff_sq_rad
  have e : w 0 = C := by simp [w]
  have hm (x) (hx : x ≠ 0) : w x < w 0 := by
    rw [e]
    exact sub_lt_self _ (sq_pos_of_pos ((norm_pos_iff.mpr hx).trans_le (norm_le_rad x)))
  let P : Peak K 0 := ⟨w, hK, mem_interior_iff_mem_nhds.mpr h0,
    hw.continuous.continuousOn,
    fun _ hx => sub_nonneg.mpr ((hz hx).trans hC.le),
    e.symm ▸ ((sq_nonneg _).trans_lt hC),
    fun x _ => hm x⟩
  refine ⟨P, hw, fun y => ?_⟩
  change IsPoly id 2 (fun x => w (y - x))
  simp only [w, rad_sq]
  have := (IsPoly.const y).sub self_poly
  exact (IsPoly.const _).sub (dot_poly this this)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × V 2 → E}

lemma family {K : Set (V 2)} {m : ℕ} {u : (ℝ × V 2) × V 2 → E}
    (h : ContDiff ℝ ∞ u) :
    Fam m K univ (fun y z => u (z, y)) := by
  intro z _ y _
  exact (tendsCAt_id.prodMk (tendsCAt_const tendsto_id)).post
    ((contDiff_infty.mp h m).contDiffAt)

lemma smooth_integral {K : Set (V 2)} {u : (ℝ × V 2) × V 2 → E}
    (h : ContDiff ℝ ∞ u) (hK : IsCompact K) :
    ContDiff ℝ ∞ (fun z => ∫ y in K, u (z, y)) := by
  refine contDiff_infty.mpr fun m => contDiff_iff_contDiffAt.mpr fun z => ?_
  have h' := (family (m := m) h).contDiffAt_av (μ := volume)
    hK (continuousOn_const (c := 1)) isOpen_univ (mem_univ z)
  unfold avField avg at h'
  simpa only [one_smul] using h'

lemma change_variable (hs : ∀ t x, 1 ≤ ‖x‖ → f (t, x) = 0)
    {L : ℝ} (w : V 2 → ℝ) (t x) (hx : ‖x‖ < L) :
    (∫ y in Metric.closedBall 0 (L + 1), w y • f (t, x + y)) =
      ∫ y in Metric.closedBall 0 (L + 1), w (y - x) • f (t, y) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa only [add_sub_cancel_left] using
      (integral_add_left_eq_self (μ := volume) (fun y => w (y - x) • f (t, y)) x)
  · intro y hy
    rw [hs, smul_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact ((le_add_of_nonneg_left ((norm_nonneg x).trans hx.le)).trans hy.le)
  · intro y hy
    rw [hs, smul_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have h : ‖y‖ ≤ ‖x‖ + ‖x+y‖ := by
      simpa only [neg_add_cancel_left, norm_neg] using norm_add_le (-x) (x+y)
    exact le_of_add_le_add_left ((hy.le.trans h).trans (add_le_add_left hx.le _))

/-- Approximation by periodic polynomials in the space variables. -/
theorem peak_approx [CompleteSpace E]
    (hf : ContDiff ℝ ∞ f) (hp : ∀ t x, f (t+1, x) = f (t, x))
    (hs : ∀ t x, 1 ≤ ‖x‖ → f (t, x) = 0) {L : ℝ} (hL : 0 < L) :
    ∃ p : ℕ → ℝ × V 2 → E, (∀ n, ContDiff ℝ ∞ (p n)) ∧
      (∀ n t x, p n (t+1, x) = p n (t, x)) ∧
      (∀ n t, IsPoly id (n*2) (fun x => p n (t, x))) ∧
      ∀ z : ℝ × V 2, ‖z.2‖ < L → TendsCAt 1 atTop p f z := by
  let K := Metric.closedBall (0 : V 2) (L+1)
  have hK : IsCompact K := isCompact_closedBall ..
  obtain ⟨P, hb, hpoly⟩ := exists_peak hK
    (Metric.closedBall_mem_nhds _ (add_pos hL one_pos))
  let w := P.kernel volume
  have hw n : ContDiff ℝ ∞ (w n) := contDiff_const.mul (hb.pow n)
  refine ⟨fun n z => ∫ y in K, w n (y - z.2) • f (z.1, y), ?_, ?_, ?_, ?_⟩
  · exact fun n => smooth_integral
      (((hw n).comp (contDiff_snd.sub contDiff_fst.snd)).smul
        (hf.comp (contDiff_fst.fst.prodMk contDiff_snd))) hK
  · intro n t x
    simp only [hp]
  · intro n t
    apply IsPoly.integral (a := fun y x => w n (y-x) • f (t, y))
    · exact Eventually.of_forall fun y =>
        (((hpoly y).pow n).const_mul _).smul_const _
    · exact fun x => (((hw n).continuous.comp
        (continuous_id.sub continuous_const)).smul
        (hf.continuous.comp (continuous_const.prodMk continuous_id))
        ).continuousOn.integrableOn_compact hK
  · intro z hz
    have hu : ContDiff ℝ ∞ (fun r : (ℝ × V 2) × V 2 => f (r.1.1, r.1.2 + r.2)) :=
      hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_snd))
    have ha := P.tendsto_av (μ := volume) (m := 1)
      (family hu) isOpen_univ (mem_univ z)
    rw [Nat.cast_one] at ha
    have : ∀ᶠ z in 𝓝 z, ‖z.2‖ < L :=
      continuousAt_snd.norm.eventually (gt_mem_nhds hz)
    refine ha.congr ((tendsto_snd.eventually this).mono fun a h =>
      change_variable hs (w a.1) a.2.1 a.2.2 h) ?_
    exact Eventually.of_forall fun a => by simp only [add_zero]

end Peak

section Repair

/-!
## Repairing the radial sign outside the disk

We approximate the compactly supported part of the angular velocity
by a polynomial. But we also want a strict inward sign globally outside
the disk. To enforce it, we subtract a radial power correction, proportional
to the square of the radial component of our approximation. Then we
compensate for this subtraction using another approximation with an
appropriate switch `1 - r²`.
-/

abbrev Packet := (ℝ × V 2) × ℝ

variable (Q : Stat.Target)

def kick (z : ℝ × V 2) := Q.X z.1 z.2 + Q.rate • z.2

lemma kick_zero {t x} (h : 1/10 ≤ rad x) : kick Q (t, x) = 0 := by
  simp only [kick, (Q.outside t x h).1, neg_smul, neg_add_cancel]

def gate (x : V 2) := 1 - x ⬝ᵥ x

lemma gate_pos {x} (h : rad x < 1) : 0 < gate x := by
  rw [gate, sub_pos, ← rad_sq]
  exact pow_lt_one₀ (rad_nonneg _) h (by decide)

def pack (z : ℝ × V 2) : Packet :=
  ((Q.q z.2, kick Q z), z.2 ⬝ᵥ kick Q z / √(gate z.2))

lemma pack_periodic (t x) : pack Q (t+1, x) = pack Q (t, x) := by
  simp only [pack, kick, Q.periodicX t]

lemma pack_zero (t x) (h : 1/10 ≤ rad x) : pack Q (t, x) = 0 := by
  simp only [pack, kick_zero Q h, dotProduct_zero, zero_div, (Q.outside t x h).2]
  rfl

lemma gate_cd : ContDiff ℝ ∞ gate :=
  contDiff_const.sub (contDiff_id.dotProduct contDiff_id)

lemma small : (1/10 : ℝ) < 1 := by norm_num

lemma pack_cd : ContDiff ℝ ∞ (pack Q) := by
  have hk : ContDiff ℝ ∞ (kick Q) :=
    Q.smoothX.add ((contDiff_const (c := Q.rate)).smul
      (contDiff_snd (E := ℝ) (F := V 2)))
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_or_ge (rad z.2) 1 with h | h
  · have hg := gate_pos h
    exact ((Q.smoothq.comp contDiff_snd).prodMk hk).contDiffAt.prodMk
      ((contDiff_snd.dotProduct hk).contDiffAt.div
        ((gate_cd.comp contDiff_snd).contDiffAt.sqrt hg.ne')
        (Real.sqrt_pos.mpr hg).ne')
  · have : ∀ᶠ z in 𝓝 z, 1/10 < rad z.2 :=
      (continuous_rad.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (small.trans_le h))
    exact contDiffAt_const.congr_of_eventuallyEq (this.mono fun z hz =>
      pack_zero Q z.1 z.2 hz.le)

/-- The subtracted coefficient is at least `rate + (x ⬝ᵥ u)²/rate`
outside the disk, dominating the radial component `x ⬝ᵥ u`. -/
def repair (z : V 2 × Packet) : ℝ × V 2 :=
  (z.2.1.1, z.2.1.2 - (Q.rate +
    ((z.1 ⬝ᵥ z.2.1.2)^2 - gate z.1 * z.2.2^2) * Q.rate⁻¹) • z.1)

lemma repair_cd : ContDiff ℝ ∞ (repair Q) :=
  contDiff_snd.fst.fst.prodMk (contDiff_snd.fst.snd.sub
    ((contDiff_const.add
      ((((contDiff_fst.dotProduct contDiff_snd.fst.snd).pow 2).sub
        ((gate_cd.comp contDiff_fst).mul (contDiff_snd.snd.pow 2))).mul contDiff_const)
    ).smul contDiff_fst))

lemma recover : (fun z => repair Q (z.2, pack Q z)) = target Q := by
  funext z
  have hc : gate z.2 * (z.2 ⬝ᵥ kick Q z / √(gate z.2))^2 = (z.2 ⬝ᵥ kick Q z)^2 := by
    rcases lt_or_ge (rad z.2) 1 with h | h
    · rw [div_pow, Real.sq_sqrt (gate_pos h).le, mul_div_cancel₀ _ (gate_pos h).ne']
    · have hk : kick Q z = 0 := kick_zero Q (small.le.trans h)
      simp [hk]
  simp only [repair, pack, hc, sub_self, zero_mul, add_zero]
  simp only [kick, target, add_sub_cancel_right]

lemma dominate_sq (u : ℝ) {b : ℝ} (h : 0 < b) :
    u < b + u^2 * b⁻¹ := by
  rw [← sub_lt_iff_lt_add', ← div_eq_mul_inv, lt_div_iff₀ h]
  linarith only [sq_nonneg (u - b/2), sq_pos_of_pos h]

lemma repair_inward (w : Packet) {x} (h : 1 ≤ rad x) :
    x ⬝ᵥ (repair Q (x, w)).2 < 0 := by
  simp only [repair, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_neg]
  have hxx : 1 ≤ x ⬝ᵥ x := rad_sq x ▸ one_le_pow₀ h
  have hg : gate x ≤ 0 := sub_nonpos.mpr hxx
  have b := Q.rate_pos.le
  refine (dominate_sq _ Q.rate_pos).trans_le ?_
  refine (le_mul_of_one_le_right
    (add_nonneg b (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr b))) hxx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hxx)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr b)
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_right
    (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hg (sq_nonneg _)))

lemma repair_poly {n} {p : V 2 → Packet} (h : IsPoly id n p) :
    IsPoly id (2*(1+n) + 1) (fun x => repair Q (x, p x)) := by
  have hp := h.map (LinearMap.fst _ _ _)
  have hv := hp.map (LinearMap.snd _ _ _)
  have hw := h.map (LinearMap.snd _ _ _)
  have hg : IsPoly id 2 gate := (IsPoly.const _).sub (dot_poly self_poly self_poly)
  have hsub := ((dot_poly self_poly hv).pow 2).sub
    ((hg.mul (hw.pow 2)).mono (by omega))
  have hn : n ≤ 2*(1+n)+1 := by omega
  exact ((hp.map (LinearMap.fst _ _ _)).mono hn).pair
    ((hv.mono hn).sub (((IsPoly.const _).add (hsub.mul_const _)).smul self_poly))

theorem repaired {L : ℝ} (hL : 0 < L) :
    ∃ F : ℕ → Field, (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n t x, F n (t+1, x) = F n (t, x)) ∧
      (∀ n, ∃ k, ∀ t, IsPoly id k (fun x => F n (t, x))) ∧
      (∀ n t x, 1 ≤ rad x → x ⬝ᵥ (F n (t, x)).2 < 0) ∧
      ∀ z : ℝ × V 2, ‖z.2‖ < L → TendsCAt 1 atTop F (target Q) z := by
  obtain ⟨p, hc, hp, hpoly, hlim⟩ := peak_approx (pack_cd Q) (pack_periodic Q)
    (fun t x h => pack_zero Q t x (small.le.trans (h.trans (norm_le_rad x)))) hL
  refine ⟨fun n z => repair Q (z.2, p n z),
    fun n => (repair_cd Q).comp (contDiff_snd.prodMk (hc n)),
    fun n t x => by simp only [hp],
    fun n => ⟨_, fun t => repair_poly Q (hpoly n t)⟩,
    fun _ _ _ h => repair_inward Q _ h, ?_⟩
  intro z hz
  rw [← recover]
  exact (tendsCAt_id.snd.prodMk (hlim z hz)).post
    (((repair_cd Q).of_le (by simp)).contDiffAt)

end Repair

/-! ## Obtaining the program -/

/-- Convert the (coordinate-free domain) sphere-library notion of polynomial
to the jet library's notion for coordinate spaces. -/
lemma poly_taylor {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {f : (ι → ℝ) → E}
    (h : IsPoly id k f) : Taylor.IsPoly k f := by
  obtain ⟨a, ha⟩ := h.expansion
  have fac (i : Option ι) : Taylor.IsPoly 1 (fun x => Option.elim i 1 x) := by
    cases i with
    | none => exact .const 1
    | some j => exact .proj j
  rw [funext ha]
  refine Taylor.IsPoly.sum fun j _ => Taylor.IsPoly.smul_const ?_ _
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin] using!
    Taylor.IsPoly.prod (u := Finset.univ) (fun i _ => fac (j i))

/-- Record the repair result; assign simple linear wind to the south. -/
lemma record {F : Field} (hc : ContDiff ℝ ∞ F)
    (hp : ∀ t x, F (t+1, x) = F (t, x))
    {k : ℕ} (h : ∀ t, IsPoly id k (fun x => F (t, x))) :
    ∃ p : Script, p.toll = (fun x => (F (0, x)).1) ∧
      p.wind true = (fun t x => (F (t, x)).2) ∧
      p.wind false = (fun _ x => (100 : ℝ) • x) := by
  let L := (100 : ℝ) • ContinuousLinearMap.id ℝ (V 2)
  refine ⟨⟨k+1, Nat.succ_pos _, _, ?_,
    fun b => if b then fun t x => (F (t, x)).2 else fun _ => L, ?_, ?_, ?_⟩,
    rfl, rfl, rfl⟩
  · exact ((poly_taylor (h 0)).mono k.le_succ).clm (ContinuousLinearMap.fst ℝ _ _)
  · rintro (_|_)
    · exact L.contDiff.comp contDiff_snd
    · exact hc.snd
  · rintro (_|_) t
    · exact (((poly_taylor self_poly).clm L).mono (Nat.succ_pos _))
    · exact ((poly_taylor (h t)).mono k.le_succ).clm (ContinuousLinearMap.snd ℝ _ _)
  · rintro (_|_) t
    · rfl
    · exact funext fun x => congrArg Prod.snd (hp t x)

/-- Setting the toll at phase zero preserves the approximation. -/
lemma freeze {F : Field} {Q : Stat.Target} {R ε} (h : Contact Q R ε F) :
    Contact Q R ε (fun z => ((F (0, z.2)).1, (F z).2)) := by
  intro t ht x hx
  have h₁ := h 0 ⟨le_rfl, zero_le_one⟩ x hx
  have h₂ := h t ht x hx
  rw [Prod.dist_eq, max_lt_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₂.2⟩

lemma play_tc (p : Script) (b z) :
    TendsCAt 1 (𝓝 (0 : ℝ)) (fun μ => p.play μ b) (p.play 0 b) z := by
  have h : TendsCAt 1 (𝓝 (0 : ℝ)) (fun μ z => p.tone b μ 1 z.1 z.2)
      (fun z => p.tone b 0 1 z.1 z.2) z :=
    (((tendsCAt_const tendsto_id).prodMk
    ((tendsCAt_const (tendsto_const_nhds (x := (1 : ℝ)))).prodMk tendsCAt_id.fst)).prodMk
      tendsCAt_id.snd).post
        (((p.cd_tone b).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
  simpa only [p.tone_one] using h

open SmoothBranching.Ultra in
lemma Contact.steady {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {Q : Stat.Target} {R ε : ℝ} {F : ι → Field} {G : Field} (h : Contact Q R ε G)
    (ha : ∀ z : ℝ × V 2, ‖z.2‖ ≤ R → TendsCAt 1 l F G z) :
    ∀ᶠ i in l, Contact Q R ε (F i) := by
  refine eventually_iff_near.mpr fun i hi => h.stable (F := F i) ?_
  intro t t₀ ht x hx
  exact ((tendsCAt_const ht.tendsto).prodMk tendsCAt_id).andThen
    ((ha (t₀, x) hx).reindex hi)

public theorem scriptAPI : ScriptAPI where
  write Q := by
    obtain ⟨R, ε, he, ctrl⟩ := Control.exists_control Q
    obtain ⟨L, hL⟩ := exists_gt (max 0 R)
    obtain ⟨hL, hR⟩ := max_lt_iff.mp hL
    obtain ⟨F, hc, hp, hpoly, hi, hlim⟩ := repaired Q hL
    have h : Contact Q R ε (target Q) := fun _ _ _ _ => by rwa [dist_self]
    obtain ⟨n, hn⟩ := (h.steady fun z hz => hlim z (hz.trans_lt hR)).exists
    obtain ⟨k, hk⟩ := hpoly n
    obtain ⟨p, toll, north, south⟩ := record (hc n) (hp n) hk
    have hp0 : Contact Q R ε (p.play 0 true) := by
      unfold Script.play
      simpa only [toll, north, neg_zero, zero_mul,
        zero_smul, zero_add] using freeze hn
    have hn : ∀ᶠ μ in 𝓝 0, Contact Q R ε (p.play μ true) :=
      hp0.steady fun z _ => play_tc p _ z
    let D := (100 : ℝ) • ContinuousLinearMap.id ℝ (V 2)
    have hs : ∀ᶠ μ in 𝓝 0, ∀ z ∈ Icc 0 1 ×ˢ disk,
        dist (fderiv ℝ (fun y => (p.play μ false (z.1, y)).2) z.2) D < 1 := by
      apply (isCompact_Icc.prod (isCompact_rad_le _)).eventually_all
      intro z hz
      have hL : fderiv ℝ (fun y => (p.play 0 false (z.1, y)).2) z.2 = D := by
        simp only [Script.play, south, neg_zero, zero_mul, zero_smul, zero_add]
        exact D.fderiv
      have t := ((play_tc p false z).snd.fderiv2 (m := 0) (by simp)).tendsto
      rw [hL] at t
      exact t.eventually (Metric.ball_mem_nhds D one_pos)
    refine ⟨p, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (hn.and hs).filter_mono nhdsWithin_le_nhds] with μ pos h
    refine ⟨pos, ?_, ⟨R, ε, ctrl, h.1⟩, fun t ht x hx => h.2 (t, x) ⟨ht, hx⟩⟩
    intro b t x hx
    cases b
    · rw [Toll.mark_false, neg_one_mul, neg_neg_iff_pos, south, dotProduct_smul,
        smul_eq_mul, ← rad_sq]
      exact mul_pos (by norm_num) (pow_pos (one_pos.trans_le hx) _)
    · rw [Toll.mark_true, one_mul, north]
      exact hi n t x hx

end Core.Insert
end

public section
namespace Assembly.Core
attribute [scoped instance] BlackHoleFormation.Core.Insert.scriptAPI
end Assembly.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
