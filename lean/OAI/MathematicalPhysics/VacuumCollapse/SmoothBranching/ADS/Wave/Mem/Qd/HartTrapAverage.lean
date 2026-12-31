module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd.HartTrapExchange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapTrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Fixed-width averaging: modulation and response to narrower sources

Through the analysis of one angle we may rotate freely to physical
quadrature. But angular averaging at a half-angle produces special good
bounds from cancellations and from the spacetime estimate on oscillator
propagation. Here:

* `qSize` in angular L⁴;
* arbitrary mean-zero weights (equal widths), by the point band estimate,
  point approximation, and commuting annihilators;
* the averaged point approximation at even oscillator orders. Here
  commute the number operator instead; the quadrature derivative becomes
  an angular derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open scoped ZoomCalc.KGrow ZoomCalc.ZMove
open Ultra Set Filter
open scoped FastAdd
set_option linter.unusedSectionVars false

variable [Zoom] [ModeTheory] [RotateTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
  [ArcTheory] [RenderIntegrationTheory] [ElemTheory] [FourierTheory] [PhaseTheory]
  [LinChangeTheory] [PolarTheory]
  [TransferTheory] [FilterTheory]

open Wt

variable [Hart.Point.Kernel] [Hart.Point.L4] [QuadTheory] [ForceTheory]
variable {w v u z V : Y → KC} {s t : K} {p q : ℝ}

variable {σ A B : K}

/-! ### Angular estimates -/

abbrev half (σ x : K) := σ * x/2

abbrev twice (σ x : K) := (2 * σ) * x

theorem sign_int (e : σ ^ 2 = 1) : IntK σ :=
  (sq_eq_one_iff.mp e).elim (fun h => h.symm ▸ IntK.one) (fun h => h.symm ▸ IntK.one.neg)

theorem half_twice (e : σ ^ 2 = 1) (x) : half σ (twice σ x) = x := by
  unfold half twice
  linear_combination x * e

theorem half_step (σ x k) : half σ (x + 2 * K.pi * k) = half σ x + K.pi * (σ * k) := by
  unfold half; ring

theorem half_lift (σ) : Lifts (half σ) := by unfold half; zmove

abbrev avg {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] :=
  integralZ (B := A) circleZ

section
open scoped ZoomCalc.ZMove.Side
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem twice_avg (e : σ ^ 2 = 1) {f : K → A} (p : PeriodicAngle f) (l : Lifts f) :
    avg f = avg (fun x => f (twice σ x)) := by
  have k : IntK (2 * σ) := by rw [two_mul]; exact (sign_int e).add (sign_int e)
  have h := integralZ_swap_finite (μ := circleZ) (ν := circleZ) (f := fun x y => f (y + twice σ x))
    (by unfold twice Function.uncurry; zmove [l]; zside)
  have d y : avg (fun x => f (y + twice σ x)) = avg (fun x => f (twice σ x)) := by
    have t := circleZ_translate' (y / (2 * σ)) (p.comp_mul k)
      ((LiftsOn.mul (.const _) .id).post l)
    simpa only [mul_add, mul_div_cancel₀ y (show 2 * σ ≠ 0 by kgrow [e])] using t
  simpa only [circleZ_translate _ p l, d, circleZ_const] using h

end

theorem parity_op {k} (h : IntK k) :
    ∃ e : Y → Y, KOrth e ∧ ∀ ⦃u⦄, SoftZ u → qRot (K.pi * k) u = u ∘ e := by
  rcases phase_split h with a|a
  · rw [a]
    exact ⟨_, .id, fun _ hu => qRot_zero hu⟩
  · rw [a]
    exact ⟨_, minus, fun _ hu => qRot_pi hu⟩

theorem parity_cross (hu : SoftZ u) (hz : SoftZ z) (θ) {k} (h : IntK k) :
    ∃ e : Y → Y, KOrth e ∧ qCross (θ + K.pi * k) u z = qCross θ u z ∘ e := by
  obtain ⟨e, l, f⟩ := parity_op h.neg
  refine ⟨e, l, ?_⟩
  funext x
  rw [qCross, neg_add, ←mul_neg, add_comm, qRot_add hu, qRot_add hz,
    f (soft_qRot hu _), f (soft_qRot hz _)]
  rfl

theorem test_periodic (hu : SoftZ u) (hz : SoftZ z) (e : σ ^ 2 = 1) :
    PeriodicAngle (fun x => qTest (half σ x) u z) := by
  intro x k h
  obtain ⟨_, l, f⟩ := parity_cross hu hz (half σ x) ((sign_int e).mul h)
  dsimp only
  rw [half_step, qTest, f]
  exact logPair_orth (cross_s hu hz _).integrableZ l

theorem fourth_step (hu : SoftZ u) (θ) {k} (h : IntK k) :
    fourth u (θ + K.pi * k) = fourth u θ := by
  obtain ⟨_, l, f⟩ := parity_cross hu hu θ h
  rw [fourth, f]
  exact congrArg (· ^ 2) (Wt.sob_orth (cross_s hu hu _) l 0)

theorem fourth_avg (hu : SoftZ u) :
    avg (fourth u) ≲ₖ knorm2 u ^ 4 := by
  have p : PeriodicAngle (fourth u) := by
    intro x k h
    rw [show 2 * K.pi * k = K.pi * (k + k) by ring]
    exact fourth_step hu x (h.add h)
  rw [avg, ←circleZ_neg p (fourth_lift hu)]
  simp only [fourth_eq hu, neg_neg]
  exact Hart.Point.L4.bound hu

variable {f g : K → K} {m : K → KC}

theorem avg_int {X R : Type} [Zero X] [Reps X R] {f : K → X}
    (h : Lifts f) : IntegrableZ f circleZ := (h.restrict _).integrableZ

theorem knorm_k (x : K) : knorm x = |x| := by
  simp [knorm, ←sq, K.sqrt_sq_eq_abs]

theorem avg_bound (h : Lifts f) (k : Lifts g)
    (p : ∀ x, 0 ≤ g x) (e : ∀ x, f x ≲ₖ g x) :
    avg f ≲ₖ avg g := by
  refine (ksame_abs _).symm.bound.trans ?_
  simpa only [knorm_k] using integral_cost (avg_int h) (avg_int k)
    (fun x _ => p x) (fun x _ => by rw [knorm_k];exact (e x).abs)

theorem size_four (hu : SoftZ u) :
    avg (fun x => qSize x u ^ 4) ≲ₖ knorm2 u ^ 4 := by
  have l : Lifts (fun x => knorm2 u ^ 4 + fourth u x) := (LiftsOn.const _).add (fourth_lift hu)
  refine (avg_bound (by zmove [size_lift hu]) l
    (fun x => add_nonneg (by positivity) (sq_nonneg _)) (fun x => ?_)).trans ?_
  · rw [qSize, ←fourth_eq hu]
    kgrow []
  · rw [avg, integralZ_add, circleZ_const]
    exact KBound.add .rfl (fourth_avg hu)

abbrev hsiz (σ : K) (u : Test KC) x := qSize (half σ x) u

theorem hsiz_lift (hu : SoftZ u) (σ) : Lifts (hsiz σ u) :=
  (half_lift σ).post (size_lift hu)

theorem half_four (hu : SoftZ u) (e : σ ^ 2 = 1) :
    avg (fun x => hsiz σ u x ^ 4) ≲ₖ knorm2 u ^ 4 := by
  rw [twice_avg e _ (by zmove [hsiz_lift hu σ])]
  · simp only [hsiz, half_twice e]
    exact size_four hu
  · intro x k h
    simp only [hsiz, qSize, ←fourth_eq hu, half_step, fourth_step hu _ ((sign_int e).mul h)]

abbrev avgAbs (m : K → KC) x := (m x).abs
abbrev power (m : K → KC) := K.sqrt (avg (fun x => avgAbs m x ^ 2))

theorem lifts_abs (l : Lifts m) : Lifts (avgAbs m) := by unfold avgAbs; zmove [l]

theorem power_sq (l : Lifts m) :
    power m ^ 2 = avg (fun x => avgAbs m x ^ 2) :=
  K.sq_sqrt (integralZ_nonneg (avg_int (by zmove [lifts_abs l])) (fun _ _ => sq_nonneg _))

theorem avg_CS (h : Lifts f) (k : Lifts g)
    (a : avg (fun x => f x ^ 2) ≲ₖ A ^ 2)
    (b : avg (fun x => g x ^ 2) ≲ₖ B ^ 2) :
    avg (fun x => f x * g x) ≲ₖ A * B := by
  apply sqB
  rw [mul_pow]
  exact (KBound.of_le (sq_nonneg _) (integralZ_mul_sq_le (avg_int h) (avg_int k))).trans (a.mul b)

theorem power_CS (l : Lifts m)
    (k : Lifts g) (b : avg (fun x => g x ^ 2) ≲ₖ B ^ 2) :
    avg (fun x => avgAbs m x * g x) ≲ₖ power m * B :=
  avg_CS (lifts_abs l) k (by rw [power_sq l]) b

theorem avg_abs (l : Lifts m) : avg (avgAbs m) ≲ₖ power m := by
  simpa only [mul_one] using power_CS l (g := fun _ => 1) (.const _) (B := 1)
    (by rw [avg, circleZ_const])

theorem avg_siz (l : Lifts m) (hu : SoftZ u) (hz : SoftZ z) (e : σ ^ 2 = 1) :
    avg (fun x => avgAbs m x * (hsiz σ u x * hsiz σ z x)) ≲ₖ
      power m * (knorm2 u * knorm2 z) := by
  have u' := hsiz_lift hu σ
  have z' := hsiz_lift hz σ
  apply power_CS l (u'.mul z')
  simp only [mul_pow]
  exact avg_CS (by zmove [u']) (by zmove [z'])
    (by simpa only [←pow_mul] using half_four hu e)
    (by simpa only [←pow_mul] using half_four hz e)

/-- Point bound with any mean-zero weight, in the half-angle parametrization. -/
theorem avg_test (l : Lifts m) (p : PeriodicAngle m) (n : avg m = 0)
    (hu : SoftZ u) (hz : SoftZ z) (e : σ ^ 2 = 1) :
    (avg (fun x => m x * qTest (half σ x) u z)).abs ≲ₖ power m * knorm2 z * knorm2 u := by
  have L := (Bundle.const univ hu).test (Bundle.const _ hz) (half_lift σ)
  rw [twice_avg e (p.mul (test_periodic hu hz e)) (l.mul L)]
  simp only [half_twice e]
  have h := Hart.Point.Kernel.mean_zero (f := fun x => m (twice σ x))
    (avg_int ((LiftsOn.mul (.const _) .id).post l)) ((twice_avg e p l).symm.trans n)
    hz hu
  have m2 : Lifts (fun x => avgAbs m x ^ 2) := by zmove [lifts_abs l]
  rw [power, twice_avg e (p.post (fun y => y.abs ^ 2)) m2]
  exact (KBound.of_le (KC.abs_nonneg _) h).trans (by kgrow [])

/-! ### Averaging soft states -/

abbrev blend (F : K → Test KC) : Test KC := fun y => avg (fun x => F x y)

namespace Bundle
section
variable {α R : Type} [Reps α R] {S : Set α} {w v u : α → Test KC}

theorem force (h : Bundle S w) (k : Bundle S v) (l : Bundle S u)
    {s t a : α → K} (ls : LiftsOn s S) (lt : LiftsOn t S) (la : LiftsOn a S)
    (ns : ∀ x ∈ S, s x ≠ 0) (nt : ∀ x ∈ S, t x ≠ 0)
    (r : ∀ x ∈ S, Price p (s x / t x)) (d) :
    Bundle S (fun x => logTrapβ d (s x) (t x) (a x) (w x) (v x) (u x)) :=
  (stable (ls.pair (lt.pair la)) (fun x e => ⟨ns x e, nt x e⟩) r).closure h k l d

theorem realScale (h : Bundle S w) {f : α → K} (l : LiftsOn f S) :
    Bundle S (fun x => f x • w x) :=
  (h.scale (c := fun x => (f x : KC)) (by zmove [l])).congr fun _ _ =>
    funext fun _ => (KC.smul_def ..).symm

theorem ann (h : Bundle S w) (i) : Bundle S (fun x => kAnnih 1 i (w x)) := by
  simp only [ann_eq]
  exact ((h.coord i).add (h.grad i)).realScale (.const _)

theorem sob_lift (h : Bundle S w) (j) : LiftsOn (fun x => sob j (w x)) S :=
  let ⟨_, b⟩ := h.band
  Wt.lifts h.lifts b j

end

variable {F : K → Test KC}

theorem set_lift (h : Bundle univ F) : Joint circleZ.set F :=
  h.lifts.mono (fun _ _ => ⟨trivial, trivial⟩)

theorem set_band (h : Bundle univ F) : ∃ p, ∀ x ∈ circleZ.set, Band p (F x) :=
  let ⟨_, b⟩ := h.band
  ⟨_, fun x _ => b x trivial⟩

theorem blend_band (h : Bundle univ F) (b : ∀ x, Band p (F x)) : Band p (blend F) :=
  integral_band h.set_lift (fun x _ => b x)

theorem blend_soft (h : Bundle univ F) : SoftZ (blend F) :=
  let ⟨_, b⟩ := h.band
  (h.blend_band (fun x => b x trivial)).softZ

theorem blend_sob (h : Bundle univ F) (j) :
    sob j (blend F) ≤ avg (fun x => sob j (F x)) :=
  let ⟨_, b⟩ := h.set_band
  Wt.integral h.set_lift b j

theorem blend_ip (h : Bundle univ F) (hu : SoftZ u) :
    kip2 u (blend F) = avg (fun x => kip2 u (F x)) :=
  let ⟨_, b⟩ := h.set_band
  ip_integral hu h.set_lift b

theorem packet (h : Bundle univ F) {op : Test KC → Test KC} (o : PacketOp op)
    (k : Bundle univ (fun x => op (F x))) :
    op (blend F) = blend (fun x => op (F x)) :=
  let ⟨_, b⟩ := h.set_band
  let ⟨_, c⟩ := k.set_band
  o.integralZ b h.set_lift (.of_compact circleZ.compact_set _ _) c k.set_lift

end Bundle

variable {F G : K → Test KC}

theorem blend_add (F G) : blend (fun x => F x + G x) = blend F + blend G :=
  funext fun _ => integralZ_add ..

theorem blend_sub (F G) : blend (fun x => F x - G x) = blend F - blend G :=
  funext fun _ => integralZ_sub ..

theorem blend_real (r : K) (F) : blend (fun x => r • F x) = r • blend F :=
  funext fun _ => integralZ_smul ..

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
  (hs : s ≠ 0) (ht : t ≠ 0) (l : Lifts m)
include hw hv hu hs ht

theorem force_family (d σ) :
    Bundle univ (fun x => logTrapβ d s t (half σ x) w v u) :=
  let ⟨_, p⟩ := exists_price (s/t)
  (Bundle.const _ hw).force (Bundle.const _ hv) (Bundle.const _ hu)
    (.const s) (.const t) (half_lift σ) (fun _ _ => hs) (fun _ _ => ht) (fun _ _ => p) _

include l

theorem mean_soft (d σ) :
    SoftZ (qMeanTrap d m σ s t w v u) :=
  ((force_family hw hv hu hs ht d σ).scale l).blend_soft

include hz

theorem mean_ip (d σ) :
    kip2 z (qMeanTrap d m σ s t w v u) =
      avg (fun x => m x * kip2 z (logTrapβ d s t (half σ x) w v u)) :=
  (((force_family hw hv hu hs ht d σ).scale l).blend_ip hz).trans
    (congrArg avg (funext fun _ => kip2_smul_right ..))

end

theorem mean_band (hw : Band p w) (hv : Band p v) (hu : Band q u)
    (a : 0 ≤ p) (b : 0 ≤ q) (hs : s ≠ 0) (ht : t ≠ 0)
    (r : Price (p-q) (s/t)) (l : Lifts m) (d σ) :
    Band q (qMeanTrap d m σ s t w v u) :=
  ((force_family hw.softZ hv.softZ hu.softZ hs ht d σ).scale l).blend_band
    (fun x => (band_logTrapβ hw hv hu a b hs ht r d _).const_smul (m x))

/-! ### Weak averaged remainder -/

abbrev resid (s t θ : K) := qError [] s t θ

abbrev action (m : K → KC) (σ s t : K) (w v u z : Test KC) :=
  avg (fun x => m x * resid s t (half σ x) w v u z)

variable {a b j : ℕ}

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
  (hs : s ≠ 0) (ht : t ≠ 0) (l : Lifts m) (e : σ ^ 2 = 1)
include hw hv hu hz hs ht

theorem resid_lift (σ) : Lifts (fun x => resid s t (half σ x) w v u z) :=
  ((Bundle.const _ hz).kip (force_family hw hv hu hs ht [] σ)).sub
    (.mul (.const _) (((Bundle.const _ hu).test (Bundle.const _ hz)
      (half_lift σ)).add (.const _)))

include e

theorem resid_periodic : PeriodicAngle (fun x => resid s t (half σ x) w v u z) := by
  refine PeriodicAngle.sub ?_ (.mul (.const _) ((test_periodic hu hz e).add (.const _)))
  intro x k h
  dsimp only
  rw [half_step, periodic_logTrapβ hw hv hu hs ht _ _ ((sign_int e).mul h)]

include l

theorem action_low (h : 1 ≤ max a b) :
    (action m σ s t w v u z).abs ≲ₖ
    qFee (t/s) * sob a w * sob b v * (power m * (knorm2 u * knorm2 z)) := by
  let B := qFee (t/s) * sob a w * sob b v
  have d := (lifts_abs l).mul ((hsiz_lift hu σ).mul (hsiz_lift hz σ))
  refine KBound.trans ?_ (.mul (ksame_abs B).bound (avg_siz l hu hz e))
  rw [action, avg, avg, ←integralZ_const_mul, ←knorm_kc]
  refine integral_cost (avg_int (l.mul (resid_lift hw hv hu hz hs ht σ)))
    (avg_int ((LiftsOn.const _).mul d))
    (fun _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (KC.abs_nonneg _)
      (mul_nonneg (qSize_nonneg ..) (qSize_nonneg ..)))) (fun x _ => ?_)
  rw [knorm_kc, KC.abs_mul, mul_left_comm, ←mul_assoc |B|]
  have k := abs_qError hw hv hu hz hs ht (d := []) (by simp) a b h (half σ x)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at k
  exact KBound.mul .rfl (k.trans (.mul (.mul (ksame_abs B).symm.bound .rfl) .rfl))

end

/-! ### Mean-zero modulation

At order zero we use the point estimate and the remainder bound. For
higher orders commute an annihilator through; on the derivative
correction no cancellation of angular mean is necessary.
-/

theorem via_ip (hu : SoftZ u) (h : ∀ z, SoftZ z → (kip2 z u).abs ≲ₖ B * knorm2 z) :
    knorm2 u ≲ₖ B := by
  have f := h u hu
  rw [hu.integrableZ.kip2_self] at f
  kgrow [f]

abbrev modulation (m : K → KC) (σ : K) := qMeanTrap [] m σ 1 1

theorem mod_norm (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (l : Lifts m) (p : PeriodicAngle m) (n : avg m = 0) (e : σ ^ 2 = 1)
    (a : ℕ) (h : 1 ≤ a) :
    knorm2 (modulation m σ w v u) ≲ₖ power m * sob a w * sob a v * knorm2 u := by
  unfold modulation
  refine via_ip (mean_soft hw hv hu one_ne_zero one_ne_zero l [] _) (fun z hz => ?_)
  have id : kip2 z (qMeanTrap [] m σ 1 1 w v u) =
      action m σ 1 1 w v u z + kip2 v w * avg (fun x => m x * qTest (half σ x) u z) := by
    rw [mean_ip hw hv hu hz one_ne_zero one_ne_zero l]
    unfold action avg
    rw [←cmul_left, ←integralZ_add]
    refine integralZ_congr fun x _ => ?_
    rw [resid, qError, ite_eq_left rfl, K.log_one, zero_smul, add_zero,
      mul_sub, mul_left_comm (kip2 v w), sub_add_cancel]
  rw [id]
  refine abs_add_cost ?_ ?_
  · refine (action_low hw hv hu hz one_ne_zero one_ne_zero l e
      (show 1 ≤ max a a by omega)).trans ?_
    kgrow [fee_sqrt (1/1)]
  · rw [KC.abs_mul]
    exact ((kip_bound hw hv a a).mul (avg_test l p n hu hz e)).trans (by kgrow [])

theorem blend_est (h : Bundle univ F) (l : Lifts m)
    (g : ∀ x, sob j (F x) ≲ₖ avgAbs m x * B) :
    sob j (blend F) ≲ₖ power m * B := by
  rw [mul_comm]
  refine (KBound.of_le (sob_nonneg ..) (h.blend_sob j)).trans ?_
  refine KBound.trans ?_ (.mul (ksame_abs B).bound (avg_abs l))
  rw [avg, ←integralZ_const_mul]
  refine avg_bound (h.sob_lift j) ((LiftsOn.const _).mul (lifts_abs l))
    (fun _ => mul_nonneg (abs_nonneg _) (KC.abs_nonneg _)) (fun x => ?_)
  kgrow [g x]

theorem unit_grad_bound (hw : SoftZ w) (hv : SoftZ v) (h : j + 1 ≤ a) (g : 4 ≤ a) (θ i) :
    QFieldBound j 0 (sob a w * sob a v) (qGrad i (qPot 1 1 θ w v)) := by
  intro n e x
  rw [pow_zero, mul_one]
  have t := jet_succ.mp (pot_jet hw hv one_ne_zero (show 1 ≤ n + 1 by omega) 1 θ x) (yAxis i)
  rw [div_one, abs_one, one_pow, one_mul, axis_one, mul_one] at t
  exact t.weak ((monoB hw (by omega)).mul (monoB hv (by omega)))

abbrev stamp (m : K → KC) (σ : K) (w v u : Test KC) (x) :=
  m x • logTrapβ [] 1 1 (half σ x) w v u

section
variable (hw : SoftZ w) (hv : SoftZ v)
include hw hv

theorem stamp_b (hu : SoftZ u) (l : Lifts m) (σ) :
    Bundle univ (stamp m σ w v u) :=
  (force_family hw hv hu one_ne_zero one_ne_zero [] σ).scale l

theorem stamp_ann (hu : SoftZ u) (h : j + 1 ≤ a) (g : 4 ≤ a) (m σ x i) :
    sob j (kAnnih 1 i (stamp m σ w v u x) - stamp m σ w v (kAnnih 1 i u) x)
    ≲ₖ avgAbs m x * (sob a w * sob a v * sob j u) := by
  have f := (pot_some hw hv one_ne_zero 1 (half σ x)).choose_spec
  unfold stamp
  simp only [logTrapβ_nil, logTrap_qAct]
  rw [(packetOp_kAnnih ..).map_smul (act_s f hu _), ←smul_sub, sob_scale]
  refine KBound.mul .rfl ?_
  rw [act_ann f hu, add_sub_cancel_left, sob_scale]
  have d := act_cost (field_qGrad f i) hu (unit_grad_bound hw hv h g _ i) (half σ x)
  rw [Nat.add_zero] at d
  rw [KC.abs_div, KC.abs_phase]
  kgrow [d]

variable (l : Lifts m) (ha : 4 ≤ a)
include l ha

theorem mod_comm (hu : SoftZ u) (h : j + 1 ≤ a) (σ i) :
    sob j (kAnnih 1 i (modulation m σ w v u) - modulation m σ w v (kAnnih 1 i u))
    ≲ₖ power m * sob a w * sob a v * sob j u := by
  have b := stamp_b hw hv hu l σ
  change sob j (kAnnih 1 i (blend (stamp m σ w v u)) - blend (stamp m σ w v _)) ≲ₖ _
  rw [b.packet (packetOp_kAnnih ..) (b.ann i), ←blend_sub, mul_assoc (power m), mul_assoc (power m)]
  exact blend_est ((b.ann i).sub (stamp_b hw hv (softZ_kAnnih 1 i hu) l σ)) l
    (fun x => stamp_ann hw hv hu h ha m σ x i)

theorem mod_cost (p : PeriodicAngle m) (n : avg m = 0) (e : σ ^ 2 = 1)
    (hu : SoftZ u) (h : j ≤ a) :
    sob j (modulation m σ w v u) ≲ₖ power m * sob a w * sob a v * sob j u := by
  have s {u} (hu : SoftZ u) : SoftZ (modulation m σ w v u) :=
    mean_soft hw hv hu one_ne_zero one_ne_zero l [] _
  induction j generalizing u with
  | zero =>
    rw [zero_order (s hu), zero_order hu]
    exact mod_norm hw hv hu l p n e a (by omega)
  | succ j ih =>
    refine stepB (s hu) j
      ((mod_norm hw hv hu l p n e a (by omega)).trans (.mul .rfl (lowB hu _))) (fun i => ?_)
    rw [←sub_add_cancel (kAnnih _ _ _) (modulation m σ w v (kAnnih 1 i u))]
    have f := softZ_kAnnih 1 i hu
    exact addB ((softZ_kAnnih 1 i (s hu)).sub (s f)) (s f)
      ((mod_comm hw hv l ha hu h σ i).trans (.mul .rfl (monoB hu (Nat.le_succ _))))
      ((ih f (by omega)).trans (.mul .rfl (annB hu j i)))

end

/-! ### Angular recurrence for the point approximation

The remainder can be expressed using *two* ordinary trap words
(after swapping roles, one of them is at multiplier r = 0).
Thus the angular recurrence for trap words gives it one as well. -/

theorem ip_gen (hu : SoftZ u) (hz : SoftZ z) :
    kip2 z (qRotGen u) = -kip2 (qRotGen z) u := by
  rw [qRotGen, qRotGen, kip2_smul_left, kip2_smul_right, hz.kip2_kNumber hu, map_neg,
    KC.conj_I, neg_neg, neg_mul]

theorem gen_soft (hu : SoftZ u) : SoftZ (qRotGen u) :=
  hu.kNumber.const_smul (-KC.I)

theorem gen_sob (u : Test KC) (j) : sob j (qRotGen u) = sob j (kNumber u) := by
  rw [qRotGen, sob_scale, KC.abs_neg, KC.abs_I, one_mul]

theorem gen_cost (hu : SoftZ u) (j) : sob j (qRotGen u) ≲ₖ sob (j + 2) u :=
  gen_sob u j ▸ numberB hu j

abbrev frame (r s t θ : K) (w v u z : Test KC) :=
  kip2 v (T r [] (t, s, θ) u z w)

section
variable (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
  (hs : s ≠ 0) (ht : t ≠ 0)
include hw hv hu hz hs ht

theorem frame_resid (θ) : resid s t θ w v u z =
    frame 1 s t θ w v u z - frame 0 s t θ w v u z := by
  rw [resid, qError, kip2_logTrapβ_swap hw hv hu hs ht hz, frame, frame, T_one,
    at_zero hu hz hw (X := (t, s, θ)) ⟨ht, hs⟩ (by simp), kip2_smul_right,
    mul_comm (kip2 v w)]
  rfl

theorem frame_dif (r θ) :
    HasDifZ (fun x => frame r s t x w v u z) θ 1
      (-frame r s t θ w (qRotGen v) u z - frame r s t θ w v (qRotGen u) z -
       frame r s t θ w v u (qRotGen z) - frame r s t θ (qRotGen w) v u z) := by
  have g : Good (t, s, θ) := ⟨ht, hs⟩
  have d := der_ip hu hz hw g hv r [] .angle
  rw [angle_rec hu hz hw g, kip2_sub_right, kip2_sub_right, kip2_sub_right,
    ip_gen (spr hu hz hw g r []).soft hv] at d
  refine d.congr_line (Eventually.of_forall fun x => ?_)
  rw [smul_eq_mul, mul_one, ←turn_eq]
  rfl

theorem resid_dif (θ) :
    HasDifZ (fun x => resid s t x w v u z) θ 1
      (-(resid s t θ (qRotGen w) v u z + resid s t θ w (qRotGen v) u z +
         resid s t θ w v (qRotGen u) z + resid s t θ w v u (qRotGen z))) := by
  rw [frame_resid (gen_soft hw) hv hu hz hs ht, frame_resid hw (gen_soft hv) hu hz hs ht,
    frame_resid hw hv (gen_soft hu) hz hs ht, frame_resid hw hv hu (gen_soft hz) hs ht]
  simp only [frame_resid hw hv hu hz hs ht]
  have d r := frame_dif hw hv hu hz hs ht r θ
  exact ((d 1).sub (d 0)).congr_value (by abel)

end

theorem dif_half {f : K → KC} {x : K} {z : KC}
    (h : HasDifZ f (half σ x) 1 z) :
    HasDifZ (fun x => f (half σ x)) x 1 ((σ/2) • z) :=
  (h.dir_smul (σ/2)).congr_line (Eventually.of_forall fun r =>
    congrArg f (by simp only [half, smul_eq_mul]; ring))

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [PriceGroup X] [PriceSMul K X]

abbrev slope (f : K → X) x := difZ f x 1

theorem periodic_slope {f : K → X} (p : PeriodicAngle f) (d : ∀ x, HasDifZ f x 1 (slope f x)) :
    PeriodicAngle (slope f) :=
  fun x _ h => (d _).uniq ((d x).congr_line
    (Eventually.of_forall fun _ => by rw [add_right_comm x (2 * K.pi * _), p _ h]))

end

theorem weight_at (p : QMeanWeight m) (x) : HolAt m x := ⟨_, p.hol x⟩

theorem weight_slope (p : QMeanWeight m) : QMeanWeight (slope m) where
  lifts :=
    (p.lifts.difZ_local (fun x _ => ⟨subset_univ _, p.hol x⟩)).comp
      (f := fun x => (x, 1)) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  periodic := periodic_slope p.periodic (fun x => (weight_at p x).hasDifZ 1)
  hol x := (p.hol x).hol_difZ_const (.disc ..) 1
  small n x := by simpa only [iterZ_succ'] using p.small (n + 1) x

theorem weight_parts (p : QMeanWeight m) {f g : K → KC}
    (l : Lifts f) (k : Lifts g) (r : PeriodicAngle f)
    (d : ∀ x, HasDifZ f x 1 ((σ/2) • -g x)) :
    avg (fun x => slope m x * f x) = (σ/2) • avg (fun x => m x * g x) := by
  rw [←sub_eq_zero, avg, ←integralZ_smul, ←integralZ_sub]
  refine circleZ_dif (p.periodic.mul r) (p.lifts.mul l)
    (((weight_slope p).lifts.mul l).sub (.smul (.const _) (p.lifts.mul k)))
    (fun x => (((weight_at p x).hasDifZ 1).mul (d x)).congr_value ?_)
  rw [smul_neg, mul_neg, mul_smul_comm, ←sub_eq_add_neg]

theorem weight_power (p : QMeanWeight m) : power m ≲ₖ 1 := by
  apply sqB
  rw [power_sq p.lifts, one_pow]
  rw [←circleZ_const (1:K)]
  exact avg_bound (by zmove [lifts_abs p.lifts]) (.const _) (fun _ => zero_le_one)
    (fun x => by simpa using (p.small 0 x).pow 2)

theorem action_parts (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
    (hs : s ≠ 0) (ht : t ≠ 0) (e : σ ^ 2 = 1) (p : QMeanWeight m) :
    action (slope m) σ s t w v u z =
    (σ/2) • (action m σ s t (qRotGen w) v u z
      + action m σ s t w (qRotGen v) u z
      + action m σ s t w v (qRotGen u) z
      + action m σ s t w v u (qRotGen z)) := by
  unfold action avg
  simp only [←integralZ_add, ←mul_add]
  exact weight_parts p (resid_lift hw hv hu hz hs ht σ)
    ((((resid_lift (gen_soft hw) hv hu hz hs ht σ).add
      (resid_lift hw (gen_soft hv) hu hz hs ht σ)).add
      (resid_lift hw hv (gen_soft hu) hz hs ht σ)).add
      (resid_lift hw hv hu (gen_soft hz) hs ht σ))
    (resid_periodic hw hv hu hz hs ht e)
    (fun x => dif_half (x := x) (σ := σ) (f := fun θ => resid s t θ w v u z) (resid_dif hw hv hu hz hs ht _))

abbrev spun (k : ℕ) := qRotGen^[k]

theorem spun_soft (hu : SoftZ u) (k) : SoftZ (spun k u) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [spun, Function.iterate_succ_apply']
    exact gen_soft ih

theorem via_spun (hu : SoftZ u) (k : ℕ)
    (h : ∀ l, l ≤ k → ∀ z, SoftZ z → (kip2 (spun l z) u).abs ≲ₖ B * knorm2 z) :
    sob (2 * k) u ≲ₖ B := by
  induction k generalizing u with
  | zero =>
    rw [Nat.mul_zero, zero_order hu]
    exact via_ip hu (h 0 le_rfl)
  | succ k ih =>
    rw [Nat.mul_succ]
    apply number_step hu _ (via_ip hu (h 0 (Nat.zero_le _)))
    rw [←gen_sob]
    apply ih (gen_soft hu)
    intro l e z hz
    rw [ip_gen hu (spun_soft hz l), KC.abs_neg]
    simpa only [spun, Function.iterate_succ_apply'] using h (l + 1) (Nat.succ_le_succ e) z hz

theorem cost_next {a b c d f : KC} (s : σ ^ 2 = 1)
    (t : f = (σ/2) • (a + b + c + d))
    (h : a.abs ≲ₖ B) (k : b.abs ≲ₖ B) (l : c.abs ≲ₖ B) (r : f.abs ≲ₖ B) :
    d.abs ≲ₖ B := by kgrow [s, t, h, k, l, r]

theorem action_cost (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (hz : SoftZ z)
    (hs : s ≠ 0) (ht : t ≠ 0) (e : σ ^ 2 = 1) (p : QMeanWeight m)
    (k : ℕ) (x : 2 * k ≤ a) (y : 2 * k ≤ b) (h : 2 * k < a + b) (g : 2 * k ≤ j) :
    (action m σ s t w v u (spun k z)).abs ≲ₖ
    qFee (t/s) * sob a w * sob b v * sob j u * knorm2 z := by
  induction k generalizing w v u m a b j with
  | zero =>
    rw [mul_assoc _ (sob j u)]
    refine (action_low hw hv hu hz hs ht p.lifts e (a := a) (b := b) (by omega)).trans (.mul .rfl ?_)
    simpa only [one_mul] using (weight_power p).mul
      ((lowB hu j).mul (KBound.rfl (x := knorm2 z)))
  | succ k ih =>
    rw [spun, Function.iterate_succ_apply']
    obtain ⟨a, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ n, b = n + 2 := ⟨b-2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ n, j = n + 2 := ⟨j-2, by omega⟩
    have x' : 2 * k ≤ a + 2 := by omega
    have y' : 2 * k ≤ b + 2 := by omega
    have h' : 2 * k < a + 2 + (b + 2) := by omega
    have g' : 2 * k ≤ j + 2 := by omega
    refine cost_next e (action_parts hw hv hu (spun_soft hz k) hs ht e p) ?_ ?_ ?_
      (ih hw hv hu (weight_slope p) x' y' h' g')
    · exact (ih (gen_soft hw) hv hu p (by omega) y' (by omega) g').trans
        (.mul (.mul (.mul (.mul .rfl (gen_cost hw a)) .rfl) .rfl) .rfl)
    · exact (ih hw (gen_soft hv) hu p x' (by omega) (by omega) g').trans
        (.mul (.mul (.mul .rfl (gen_cost hv b)) .rfl) .rfl)
    · exact (ih hw hv (gen_soft hu) p x' y' h' (by omega)).trans
        (.mul (.mul .rfl (gen_cost hu j)) .rfl)

theorem resid_sob (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0)
    {r : Test KC} (p : QMeanWeight m) (e : σ ^ 2 = 1) (hr : SoftZ r)
    (i : ∀ z, SoftZ z → kip2 z r = action m σ s t w v u z)
    (j a b : ℕ) (g : Even j) (x : j ≤ a) (y : j ≤ b) (h : j < a + b) :
    sob j r ≲ₖ qFee (t/s) * sob a w * sob b v * sob j u := by
  obtain ⟨k, rfl⟩ := g
  rw [←two_mul]
  apply via_spun hr
  intro l d z hz
  rw [i _ (spun_soft hz l)]
  exact action_cost hw hv hu hz hs ht e p l (by omega) (by omega) (by omega) (by omega)

/-! ### Example weights -/

theorem weight_sub {n} (h : QMeanWeight m) (k : QMeanWeight n) :
    QMeanWeight (fun x => m x - n x) where
  lifts := h.lifts.sub k.lifts
  periodic := h.periodic.sub k.periodic
  hol x := (h.hol x).sub (k.hol x)
  small j x := by
    rw [(weight_at h x).iterZ_sub (weight_at k x)]
    kgrow [h.small j x, k.small j x]

abbrev exponential (k : ℤ) (c : KC) (x : K) := KC.phase (k * x) * c

theorem exp_slope (k c) :
    slope (exponential k c) = exponential k (KC.I * k * c) := by
  funext x
  have d := ((HasDifZ.const (k:K)).mul (HasDifZ.id (x := x) (v := 1))).phase
  exact (d.mul (.const c)).difZ.trans (by simp [exponential, mul_assoc])

theorem exp_weight (k : ℤ) {c : KC} (h : c.abs ≲ₖ 1) :
    QMeanWeight (exponential k c) where
  lifts := by unfold exponential; zmove
  periodic := (.mul (.phase_mul (.intCast k)) (.const c))
  hol x := by
    refine ((hol_phase (k * x)).comp (.mul (.const _) .id) ?_).mul (.const c)
    intro y hy
    rw [mem_disc, ←mul_sub]
    simpa using (Price.intCast k).mul_high (mem_disc.mp hy)
  small n x := by
    induction n generalizing c with
    | zero => simpa [exponential]
    | succ n ih =>
      rw [iterZ_succ']
      change (iterZ n (slope (exponential k c)) x _).abs ≲ₖ _
      rw [exp_slope]
      apply ih
      kgrow [h]

theorem phase_weight (k : ℤ) : QMeanWeight (fun x => KC.phase (k * x)) := by
  have h := exp_weight k (c := 1) (by rw [KC.abs_one])
  unfold exponential at h
  simpa only [mul_one] using h

theorem cos_weight (k : ℤ) : QMeanWeight (fun x => (1-K.cos x) • KC.phase (k * x)) := by
  have h j := exp_weight j (c := (2:KC)⁻¹) (by kgrow [])
  refine Eq.mpr (congrArg QMeanWeight ?_) (weight_sub (weight_sub (phase_weight k) (h (k + 1))) (h (k-1)))
  funext x
  have c : KC.phase x + KC.phase (-x) = 2 * (K.cos x : KC) := by
    ext <;> simp only [KC.add_re, KC.phase_re, K.cos_neg, two_mul, KC.ofK_re, KC.add_im,
      KC.phase_im, K.sin_neg, add_neg_cancel, KC.ofK_im, add_zero]
  push_cast [exponential]
  rw [add_mul, sub_mul, one_mul, KC.phase_add, sub_eq_add_neg _ x, KC.phase_add,
    KC.smul_def, KC.ofK_sub, KC.ofK_one]
  linear_combination KC.phase (k * x)/2 * c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Qd
