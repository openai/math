module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Evolution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SpatialIncrements
import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.Volterra.PowerWeights

/-!
# Cancelling jumps with heat flows

We subtract from the piecewise evolution the sum of heat evolutions
of **all past** jumps (strict inequality). This yields a trajectory
with a single Duhamel identity for each slab, including across jumps.

This applies whether or not the jumps are small. The curl equation
we only need from the left, so there we can fully restrict to the
last piece.

Then a uniform interior smoothing result `smoothing`, via
translation increments in the mild identity, and `regularOn`:
turning the trajectory into a GH input after starting at a positive
time. Compare Paper IV `th:JUMP`.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology

namespace StableCascade.Jump

open scoped FastNormed FastVector FastLp

namespace History

open BoundedMild (Slab duhamelIntegrand)

/-- Heat response to jumps, summed over the strict past since we take left traces. -/
@[expose] public def w {ν : ℝ} (p : History ν) (t : ℝ) (x : R3) : R3 :=
  ∑ s ∈ p.times with 0 ≤ s ∧ s < t, heat (ν * (t - s)) (p.jump s) x

/-- Corrected velocity; `vel` is the sum `v + w`. -/
@[expose] public def v {ν : ℝ} (p : History ν) (t : ℝ) : R3 → R3 :=
  p.vel t - p.w t

variable {ν : ℝ} (p : History ν) (hν : 0 < ν) {s t : ℝ}

/-! ## Strict past heat -/

abbrev cloud (t : ℝ) := p.impulses t 0 t

section
include hν

lemma cloud_step (hs : 0 ≤ s) (hst : s < t) :
    p.cloud t = BoundedMild.free ν (p.cloud s) (t - s) + p.impulses t s t := by
  rw [cloud, p.impulses_split hs hst.le, cloud, add_left_inj, BoundedMild.free,
    impulses, impulses, map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have sd := sub_nonneg.mpr (Finset.mem_filter.mp hr).2.2.le
  exact ((BoundedMild.canRestart (t := t) hν sd).free _ (sub_nonneg.mpr hst.le)).trans
    (by rw [add_comm, sub_add_sub_cancel]) |>.symm

lemma w_rep (t) : p.w t =ᵐ[volume] p.cloud t := by
  have term : ∀ᵐ x ∂volume, ∀ r ∈ p.times.filter (fun r => 0 ≤ r ∧ r < t),
      heatLp ⊤ ⊤ (ν * (t - r)) (p.jump r) x = heat (ν * (t - r)) (p.jump r) x :=
    (eventually_all_finset _).mpr fun r hr => heatLp_ae le_rfl
      (mul_pos hν (sub_pos.mpr (Finset.mem_filter.mp hr).2.2)) _
  symm
  refine (Lp.coeFn_finsetSum _ _).trans (term.mono fun x hx => ?_)
  rw [w, Finset.sum_apply]
  exact Finset.sum_congr rfl hx

lemma v_rep (ht : 0 < t) (hl : t < p.life) :
    p.v t =ᵐ[volume] (p.u t - p.cloud t : Leb ⊤ R3) :=
  ((p.vel_ae hν ht hl).sub (p.w_rep hν t)).trans (Lp.coeFn_sub ..).symm

lemma w_bc (t) (k : ℕ) : BoundedContDiff k (p.w t) := by
  unfold w
  exact BoundedContDiffOn.sum fun r hr =>
    bc_heat (mul_pos hν (sub_pos.mpr (Finset.mem_filter.mp hr).2.2))
      le_top (Lp.memLp (p.jump r)) k

lemma w_smooth (t) : ContDiff ℝ ∞ (p.w t) :=
  contDiff_infty.mpr fun k => (p.w_bc hν t k).contDiff

lemma w_step (g : p.Run s t) (ns : s ∉ p.times) :
    p.w t = heat (ν * (t - s)) (p.w s) := by
  have hp : 0 < RCLike.re (ν * (t - s)) := mul_pos hν (sub_pos.mpr g.lt)
  have eq := p.cloud_step hν g.start g.lt
  rw [g.impulses, p.off _ ns] at eq
  have eq : p.cloud t = BoundedMild.free ν (p.cloud s) (t - s) := by
    simpa only [BoundedMild.free, map_zero, add_zero] using eq
  rw [heat_congr hp (p.w_rep hν s)]
  refine Measure.eq_of_ae_eq ((p.w_rep hν t).trans ?_) (p.w_smooth hν t).continuous
    (contDiff_heat hp le_top (Lp.memLp _)).continuous
  rw [eq]
  exact heatLp_ae le_rfl hp _

lemma curl_w_step (g : p.Run s t) (ns : s ∉ p.times) :
    curl (p.w t) = heat (ν * (t - s)) (curl (p.w s)) := by
  rw [p.w_step hν g ns]
  exact curl_heat_comm (mul_pos hν (sub_pos.mpr g.lt)) (p.w_bc hν s 1)

end

/-! ## Duhamel across jumps -/

lemma cancel_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {a b c d j : E} (f : ℝ → E) (h : s < t)
    (hab : b = L a + j + ∫ r in s..t, -f r)
    (hcd : d = L c + j) :
    b - d = L (a - c) - ∫ r in Ioo s t, f r := by
  rw [hab, hcd, map_sub, intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo,
    integral_neg, add_sub_right_comm, add_sub_add_right_eq_sub]
  exact (sub_eq_add_neg ..).symm

include hν

lemma cancel_slab (hs : 0 ≤ s) (lt : s < t) (hl : t < p.life) :
    Slab ν s t (p.u s - p.cloud s) p.u (p.v t) := by
  have ht := hs.trans_lt lt
  obtain ⟨i, e⟩ := p.mild hν hs lt.le hl
  change IntervalIntegrable (-(duhamelIntegrand ν p.u t)) volume s t at i
  refine ⟨hν, lt, ((contRep _).continuous.sub (p.w_smooth hν t).continuous),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le lt.le).mp ?_, ?_⟩
  · simpa only [neg_neg] using i.neg
  · refine (p.v_rep hν ht hl).trans ?_
    exact EventuallyEq.of_eq (congrArg (fun f : Leb ⊤ R3 => (f : R3 → R3))
      (cancel_integral _ _ lt e (p.cloud_step hν hs lt)))

lemma balance (hs : 0 < s) (lt : s < t) (hl : t < p.life) (x) :
    BoundedMild.Balance s t (p.v t x) (heat (ν * (t - s)) (p.v s) x)
      (fun r => BoundedMild.source ν p.vel t r x) :=
  (p.cancel_slab hν hs.le lt hl).pointwise
    (p.v_rep hν hs (p.before lt.le hl))
    (fun _ hr => p.vel_ae hν (hs.trans hr.1) (p.before hr.2.le hl)) x

lemma vel_smooth (ht : 0 < t) (hl : t < p.life) : ContDiff ℝ ∞ (p.vel t) :=
  let ⟨_, h, _⟩ := p.prev ht hl
  contDiff_infty.mpr (fun k => (h.bc hν k).contDiff)

/-! ## Equation from the left -/

section
variable {p} (h : p.Run s t)
include h

omit hν in
lemma Run.left {f g : ℝ → R3} {d}
    (der : HasDerivWithinAt g d (Iic t) t)
    (eq : ∀ r, p.Run s r → f r = g r) :
    HasDerivWithinAt f d (Iic t) t :=
  der.congr_of_eventuallyEq
    (eventually_of_mem (Ioc_mem_nhdsLE h.lt) fun _ hr => eq _ (h.part hr)) (eq _ h)

lemma Run.total (hp : p.Sol) (x) :
    HasDerivWithinAt (fun r => curl (p.vel r) x)
      (ν • coordLaplacian (curl (p.vel t)) x + advect (curl (p.vel t)) (p.vel t) x -
        advect (p.vel t) (curl (p.vel t)) x) (Iic t) t := by
  have sol := (p.sol hν hp h.start h.start_lt).2
  have der := (BoundedMild.curl_pde hν sol h.time x).scomp t ((hasDerivAt_id' t).sub_const s)
  rw [one_smul, ← h.play] at der
  exact h.left der.hasDerivWithinAt
    fun _ g => congrArg (fun f => curl f x) g.play

lemma Run.drift (ns : s ∉ p.times) (x) :
    HasDerivWithinAt (fun r => curl (p.w r) x)
      (ν • coordLaplacian (curl (p.w t)) x) (Iic t) t := by
  have bc : BoundedContDiff 0 (curl (p.w s)) := (p.w_bc hν s 1).curl
  have main : HasDerivAt (fun z : ℝ => heat z (curl (p.w s)) x)
      (coordLaplacian (curl (p.w t)) x) (ν * (t - s)) := by
    rw [p.curl_w_step hν h ns]
    exact KernelOperators.evolutionOperator_heat.deriv
      (mul_pos hν (sub_pos.mpr h.lt)) le_top (KernelOperators.bc_memLp bc) x
  have der := main.scomp t (((hasDerivAt_id' t).sub_const s).const_mul ν)
  rw [mul_one] at der
  exact h.left der.hasDerivWithinAt
    fun _ g => congrFun (p.curl_w_step hν g ns) x

lemma Run.curl_v : curl (p.v t) = curl (p.vel t) - curl (p.w t) :=
  funext fun x => curl_op.sub
    ((h.bc hν 1).contDiff.differentiable (by simp) x)
    ((p.w_bc hν t 1).contDiff.differentiable (by simp) x)

lemma Run.pde (ns : s ∉ p.times) (hp : p.Sol) (x) :
    HasDerivWithinAt (fun r => curl (p.v r) x)
      (drivenCurlRhs ν (p.v t) (p.w t) x) (Iic t) t := by
  have split : coordLaplacian (curl (p.v t)) x =
      coordLaplacian (curl (p.vel t)) x - coordLaplacian (curl (p.w t)) x := by
    rw [h.curl_v hν]
    exact coordLaplacian_sub (h.bc hν 3).curl.contDiff.contDiffAt
      (p.w_bc hν t 3).curl.contDiff.contDiffAt
  rw [drivenCurlRhs, show p.v t + p.w t = p.vel t from sub_add_cancel .., split, smul_sub,
    ← add_sub_right_comm, sub_right_comm]
  exact h.left ((h.total hν hp x).sub (h.drift hν ns x))
    fun _ g => congrFun (g.curl_v hν) x

end

lemma pde (hp : p.Sol) (ht : 0 < t) (hl : t < p.life) (x) :
    HasDerivWithinAt (fun r => curl (p.v r) x)
      (drivenCurlRhs ν (p.v t) (p.w t) x) (Iic t) t :=
  let ⟨_, h, no⟩ := p.prev ht hl
  h.pde hν no hp x

/-! ## Jump budget -/

/-- The same jump budget controls the heat drift at all times. -/
public lemma w_small {k δ} (b : p.Budget k δ) (t) :
    JetBoundOn k 1 1 (p.w t) univ δ := by
  obtain ⟨rep, c, hc, total⟩ := b
  unfold w
  refine (JetBoundOn.sum (B := c) (fun r hr => ?_)).weaken ?_
  · have hp := mul_pos hν (sub_pos.mpr (Finset.mem_filter.mp hr).2.2)
    have bc := (hc r).bcOn zero_lt_one
    rw [heat_congr hp (rep r).symm, ← anisoHeat_scalar (bc.order k.zero_le) hp.le]
    exact anisoHeat_jetOn bc (hc r) _
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun r _ _ => ((hc r).everywhere 0).nonneg)).trans total

end History

/-!
## Interior smoothing

If speed and jets of `w` through some order are uniformly bounded on
[0,T], conclude uniform bounds for jets of velocity through that
order at positive times (bounded away from zero). Use just the
pointwise mild identity for values and spatial smoothness on
individual slices.

Here u is the velocity (thus v + w).
Induct. To pass from order k to k+1, fix a sufficiently short interval
of length δ in the slab and work from its initial time. For displacement h,
let B control

    √(elapsed time) * jet k (δ_h u),

where δ_h is the spatial translation difference. We know such a bound
exists by the order-k bounds. Duhamel lets us replace B by

    F * ‖h‖ + √δ * K * B.

Indeed the free part (including w) costs the first summand by heat smoothing.
In the nonlinear contribution there's no shortness gain yet after integrating
the two inverse-square-roots (elapsed and reverse time); the √δ comes from
returning to the elapsed-time-weighted norm after the integration.

Absorb for short enough δ, uniformly in h and the subinterval. This yields
the next jet bound at the end of any such interval.
-/

namespace History

open BoundedMild.Increments

local notation "J(" k ", " f ", " A ")" => JetBoundOn k 1 1 f univ A
local notation "χ" => (-1 / 2 : ℝ)

variable {ν A : ℝ}

/-- The single-order smoothing step. -/
lemma upgrade
    (k : ℕ) {d : ℝ} (hd : 0 < d) (hν : 0 < ν) (hA : 0 < A) :
    ∃ C > 0, ∀ (p : History ν) (T : ℝ), d < T → T < p.life →
      (∀ t ∈ Icc (T - d) T, J(k, p.vel t, A)) →
      (∀ t, J(k + 1, p.w t, 1)) →
      J(k + 1, p.vel T, C) := by
  obtain ⟨F, hF, HF⟩ := free k hν (add_pos hA zero_lt_one)
  obtain ⟨K, HK⟩ := duhamel k hν A
  obtain ⟨δ, hcost, hδ, hδ'⟩ := (((tendsto_rpow_neg_nhdsGT_zero (by norm_num : χ < 0)).eventually
    (eventually_ge_atTop (2 * K))).and (eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (lt_min hd zero_lt_one)))).exists
  refine ⟨A + 2 * F * δ ^ χ, by positivity, ?_⟩
  intro p T hT hl hu hw
  let s := T - δ
  have hgap : T - s = δ := sub_sub_cancel _ _
  have hsT : s < T := sub_lt_self _ hδ
  have low : T - d ≤ s := sub_le_sub_left (le_min_iff.mp hδ').1 _
  have hs := (sub_pos.mpr hT).trans_le low
  have get {t} (ht : t ∈ Icc s T) := hu t ⟨low.trans ht.1, ht.2⟩
  have jet : J(k, p.v s, A + 1) :=
    (get ⟨le_rfl, hsT.le⟩).sub ((hw s).order (Nat.le_succ _))
  refine recover (get ⟨hsT.le, le_rfl⟩)
    ((p.vel_smooth hν (hd.trans hT) hl).of_le (nat_le_infty _)) (by positivity) ?_
  intro h
  -- Predicate on bounds for the increments.
  let P (B) := ∀ t ∈ Ioc s T, J(k, delta h (p.vel t), B * (t - s) ^ χ)
  have short t (ht : t ∈ Ioc s T) : t - s ≤ δ := (sub_le_sub ht.2 le_rfl).trans_eq hgap
  have small t ht : t - s ≤ 1 := (short t ht).trans (le_min_iff.mp hδ').2
  have price : AbsorptionTest P := .all fun _ => .all fun ht =>
    JetBoundOn.priceTest.scaleRight (Real.rpow_nonneg (sub_pos.mpr ht.1).le _)
  suffices ph : P (2 * (F * ‖h‖)) by
    rw [mul_right_comm, mul_assoc 2 F ‖h‖, ← hgap]
    exact ph T ⟨hsT, le_rfl⟩
  apply price.absorb_half
  · refine ⟨A + A, fun t ht => ?_⟩
    have hv' := get ⟨ht.1.le, ht.2⟩
    exact ((hv'.shift h).sub hv').weaken (le_mul_of_one_le_right (by positivity)
      (weight (sub_pos.mpr ht.1) (small t ht)))
  · -- Improvement step.
    intro B larger hp t ht
    have hB : 0 < B := lt_of_le_of_lt (by positivity) larger
    have pos := sub_pos.mpr ht.1
    have bal := p.balance hν hs ht.1 (p.before ht.2 hl)
    rw [show p.vel t = heat (ν * (t - s)) (p.v s) + p.w t -
      (fun x => ∫ r in Ioo s t, BoundedMild.source ν p.vel t r x) from funext fun x => by
        rw [← sub_add_eq_add_sub, Pi.add_apply, ← sub_eq_iff_eq_add]
        exact (bal x).eq,
      delta_sub, add_mul]
    refine (HF pos (small t ht) jet ((hw t).weaken (le_add_of_nonneg_left hA.le)) h).sub
      ((HK ht.1 (fun x => (bal x).integrable) (B := B) ?_).weaken ?_)
    · intro r hr
      have he := hr.2.le.trans ht.2
      exact ⟨get ⟨hr.1.le, he⟩, hp r ⟨hr.1, he⟩⟩
    · calc
        K * B = B / 2 * (2 * K) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (hcost.trans (Real.rpow_le_rpow_of_nonpos pos (short t ht) (by norm_num)))
          (by positivity)

end History

/-- Uniform interior jet bound, given speed bound and unit cost of jumps at the required
order (we just ask for a unit bound on the drift in that norm). -/
public lemma smoothing {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ (p : History ν) (T : ℝ), a ≤ T → T < p.life →
      (∀ t, JetBoundOn k 1 1 (p.w t) univ 1) →
      (∀ t ∈ Ioc 0 T, ‖p.u t‖ ≤ M) →
      JetBoundOn k 1 1 (p.vel T) univ C := by
  induction k generalizing a with
  | zero =>
    refine ⟨max M 1, by positivity, fun p T h hl _ hu x _ =>
      ⟨(p.vel_smooth hν (ha.trans_le h) hl).contDiffAt.of_le (nat_le_infty _), ?_⟩⟩
    simpa using (p.vel_le T x).trans
      (le_max_of_le_left (hu T ⟨ha.trans_le h, le_rfl⟩) (c := (1 : ℝ)))
  | succ k ih =>
    obtain ⟨A, hA, hj⟩ := ih (half_pos ha)
    obtain ⟨C, hc, f⟩ := History.upgrade k (half_pos ha) hν hA
    refine ⟨C, hc, fun p T h hl w u =>
      f p T ((half_lt_self ha).trans_le h) hl (fun t ht => ?_) w⟩
    exact hj p t (by linarith [ht.1]) (p.before ht.2 hl) (fun _ => (w _).order (Nat.le_succ _))
      (fun _ hr => u _ ⟨hr.1, hr.2.trans ht.2⟩)

/-! ## GH input -/

/-- Shift the corrected trajectory to start at positive time. -/
public lemma History.regularOn {ν : ℝ} (p : History ν) (hν : 0 < ν) (hp : p.Sol)
    {k : ℕ} {σ a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hl : ↑(a + T : ℝ) < p.life)
    (w : ∀ t, JetBoundOn k 1 1 (p.w t) univ (min σ 1)) :
    DriftRegularOn ν k σ (fun t => p.v (a + t)) (fun t => p.w (a + t)) 0 T := by
  have early {t} (ht : t ∈ Icc 0 T) := add_le_add_right ht.2 a
  have end_lt {t} (ht : t ∈ Icc 0 T) := p.before (early ht) hl
  have pos {t} (ht : t ∈ Icc 0 T) := add_pos_of_pos_of_nonneg ha ht.1
  have sm t (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (p.v (a + t)) :=
    (p.vel_smooth hν (pos ht) (end_lt ht)).sub (p.w_smooth hν _)
  refine ⟨⟨sm, ?_⟩, ?_, fun _ _ => (w _).weaken (min_le_left ..), ?_, ?_⟩
  · intro s hs t ht lt x
    have phys t : p.v t + p.w t = p.vel t := sub_add_cancel ..
    simp only [phys]
    simpa only [BoundedMild.source, add_sub_add_left_eq_sub] using!
      (p.balance hν (pos hs) (add_lt_add_right lt a) (end_lt ht) x).shift lt.le
  · obtain ⟨B, b⟩ := p.bdd hν (add_nonneg ha.le hT) hl
    obtain ⟨C, _, j⟩ := smoothing hν ha k B
    exact ⟨_, fun t ht =>
      (j p (a + t) (le_add_of_nonneg_right ht.1) (end_lt ht)
        (fun _ => (w _).weaken (min_le_right ..))
        (fun _ hr => b _ ⟨hr.1.le, hr.2.trans (early ht)⟩)).sub (w _)⟩
  · intro t ht x
    refine congrFun ((solenoidal_iff_coordDivergence ((sm t ht).of_le (by simp))).mp ?_) x
    exact (p.cancel_slab hν le_rfl (pos ht) (end_lt ht)).solenoidal
      (by rw [History.cloud, History.impulses_self, sub_zero]; exact hp.1)
  · intro t ht x
    have it := Ioc_subset_Icc_self ht
    have der := (p.pde hν hp (pos it) (end_lt it) x).scomp t
      (s := Iic t) ((hasDerivAt_id' t).const_add a).hasDerivWithinAt
      (fun _ hr => add_le_add_right (show _ ≤ t from hr) a)
    simpa only [one_smul] using! der

end StableCascade.Jump

end

end OAI.MathematicalPhysics.NavierStokes
