module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HighData.CauchyHighJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Further consequences for linear waves

* `synthesize_complex` with jet bounds, as in `Regularity` (real version).
* `smooth_parameter`: a smooth family of hyperbolic coefficients and
  sources gives a smooth family of waves with zero Cauchy data.
  `parameter_bound`: an estimate at each parameter, uniform on compact sets.

## Parameter argument

All hypotheses global, on flat slabs with periodic spatial variables. For
a family U of waves, say U is regular if it depends continuously on the
parameter in `C^∞` spacetime. Uniform finite-slab estimates
(`HighData.zero_bound` in `HighJet`) give:

* A fixed-order jet bound on the solution, in terms of a bound three orders
  higher on the source; locally uniform in a regular coefficient family
  (hyperbolicity margins are locally uniform too).
* Regular coefficients A and source F ⇒ regular solution U. Subtract the
  equations at parameters p and p₀: we still have zero data, with new
  source `F(p)−F(p₀)+acc(A(p)−A(p₀), U(p₀))`. It is small in all the required
  norms as p approaches p₀.

Higher differences: rather than set up a mixed regularity induction or
invoke a Fréchet theorem, use the class *generated* from smooth families
via addition, spacetime derivatives, acc applied with a smooth coefficient
family, and wave solves (also with smooth hyperbolic coefficient families).
Then:

* All generated families are regular.
* They admit generated extended slopes: given U generated and v a parameter
  direction there exists another generated family on parameter space (p,h)
  which agrees with `[U(p+hv)−U(p)]/h` when h ≠ 0.
  Proof by structural induction. For the wave solve step, subtract as
  before and divide by h. The resulting source admits a generated extension
  through h = 0 (use the IH for F, and smoothness for A). Extend the solution
  family too via smooth existence at each new parameter with h = 0. This extension
  is by definition generated; the definition does *not* prejudge the continuity
  or differentiability we're after.
* Consequently the parameter derivative exists and is again generated:
  set h = 0 in the extended slope, using its continuity. So the class
  is closed under both spacetime and parameter derivatives.
  Thus iterated derivatives are continuous, as desired.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open Filter Set
open scoped Topology
open scoped Accelerate FastAdditive

noncomputable section

open HighData -- internal

variable {E ι : Type} {a b : ℝ} {n : ℕ}

/-- Complex version of `LinearEq.synthesize_real`. -/
public theorem LinearEq.synthesize_complex (ι : Type) [Fintype ι]
    (hab : a < b) (hn : 6 ≤ n) (M : ℝ) :
    ∃ C > 0, ∀ {A : LinearEq ι} {f : X 4 → ι → ℂ} {v : ℝ → State ι}
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) A x M)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice A t))
      (_ : A.Solves .raw (Icc a b) v (fun t => ofFields 0 (slice f t)))
      (_ : (Y ι).ContOn n v (Icc a b))
      {B} (_ : ∀ t ∈ Icc a b, (Y ι).norm n (v t) ≤ B)
      (_ : ∀ x ∈ slab (Icc a b), JetBound (n-1) f x B)
      (_ : ∀ t ∈ Icc a b, Torus.Per (slice f t)),
    ∃ u, LSol n (Icc a b) A f u ∧
      (∀ t ∈ Icc a b, (ydata u t).state = v t) ∧
      (∀ x ∈ slab (Icc a b), JetBound (n-3) u x (C * B)) := /-impl-/ by
  obtain ⟨K, hk, hK⟩ := ynorm_comparison ι
  obtain ⟨C, hc, hC⟩ := finish ℂ ι hab hn M K
  refine ⟨C, hc, ?_⟩
  intro A f v ha hp hs hv B hb hf hfp
  refine hC ha hf hfp (fun t d => d.state = v t)
    (fun ca cf => synth_complex hab (by omega) ca hp cf hv hs) ?_
  intro t ht d hd e
  refine (hK n (by omega) hd).2.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [e]
  exact hb _ ht

open scoped ContDiff
variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth global solution with zero data at time s. -/
public structure LinearEq.SmoothZero (A : LinearEq ι) (s : ℝ) (f u : X 4 → ι → E) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : ∀ t, Torus.Per (slice u t)
  eqn : ∀ x, pds [0, 0] u x = (A x).acc u x + f x
  data : ydata u s = 0

-- begin internal

/-! ### Regularity and locally uniform bounds -/

namespace Parametric

open Torus Function

variable {P Q F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Periodic families with continuous dependence of spacetime jets. -/
structure Regular (f : P → X 4 → F) : Prop where
  joint : ∀ p x, Joint ⊤ f p x
  per : ∀ p t, Per (slice (f p) t)

/-- Smooth periodic families. -/
structure Family (f : P → X 4 → F) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  per : ∀ p t, Per (slice (f p) t)

variable {A : P → LinearEq ι}

theorem Family.regular {f : P → X 4 → F} (h : Family f) : Regular f :=
  ⟨fun _ _ => joint_of_contDiffAt h.smooth.contDiffAt, h.per⟩

theorem Family.param {f : P → X 4 → F} (h : Family f) {g : Q → P} (hg : ContDiff ℝ ∞ g) :
    Family (fun q => f (g q)) :=
  ⟨h.smooth.comp ((hg.comp contDiff_fst).prodMk contDiff_snd), fun _ => h.per _⟩

namespace Regular

omit [NormedSpace ℝ P]

variable {f g : P → X 4 → F}

theorem add (hf : Regular f) (hg : Regular g) : Regular (f + g) :=
  ⟨fun _ _ => (hf.joint _ _).add (hg.joint _ _),
   fun _ _ _ _ => congrArg₂ (· + ·) (hf.per ..) (hg.per ..)⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (f - g) :=
  ⟨fun _ _ => (hf.joint _ _).sub (hg.joint _ _),
   fun _ _ _ _ => congrArg₂ (· - ·) (hf.per ..) (hg.per ..)⟩

theorem smoothAt (h : Regular f) (p : P) (x : X 4) {k : ℕ∞} : CAt k (f p) x :=
  ((h.joint p x).of_le le_top).contDiffAt

theorem smooth (h : Regular f) (p : P) : ContDiff ℝ ∞ (f p) :=
  contDiff_iff_contDiffAt.mpr fun x => h.smoothAt p x

theorem diff (h : Regular f) (i : Fin 4) : Regular (fun p => pd i (f p)) :=
  ⟨fun _ _ => ((h.joint _ _).fderiv le_top).clm_apply joint_const,
   fun p _ => per_slice_pd uniqueDiffOn_univ (fun _ _ => h.smoothAt p _) (fun t _ => h.per p t)
     i _ trivial⟩

theorem accel {u : P → X 4 → ι → E} (ha : Regular A) (hu : Regular u) :
    Regular (fun p x => (A p x).acc (u p) x) := by
  have reg w : Regular (fun p => pds w (u p)) := by
    induction w with
    | nil => exact hu
    | cons i _ ih => exact ih.diff i
  refine ⟨fun p x => ?_, fun _ _ => per_acc (ha.per _ _) (fun w _ => (reg w).per _ _)⟩
  simp only [Coeff.acc_slots]
  exact joint_sum fun s _ =>
    (joint_const.clm_apply (ha.joint _ _)).clm_apply ((reg s.part).joint _ _)

theorem continuous (h : Regular f) : Continuous (uncurry f) :=
  continuous_iff_continuousAt.mpr fun _ => (h.joint _ _).continuousAt

theorem iter (h : Regular f) (j : ℕ) :
    Continuous (fun z : P × X 4 => iteratedFDeriv ℝ j (f z.1) z.2) :=
  continuous_iff_continuousAt.mpr fun _ => (h.joint _ _).continuousAt_iteratedFDeriv le_top

open FIR

/-- Reduction to compact slab. -/
theorem jet (h : Regular f) (p : P) {M : ℝ}
    (H : ∀ j ∈ Iic n, ∀ x ∈ brick a b, ‖iteratedFDeriv ℝ j (f p) x‖ ≤ M)
    (x) (hx : x ∈ strip a b) : JetBound n (f p) x M := by
  obtain ⟨m, hm⟩ := hop_brick hx
  have e (z : X 4) : f p (z + X.cons 0 (step m)) = f p z := hop_eq (h.per p _) m
  have j : JetBound n (f p) (hop x m) M :=
    ⟨h.smoothAt _ _, fun i hi => H i hi _ hm⟩
  exact (funext e) ▸ j.translate

theorem small (h : Regular f) {p} (hp : f p = 0) (n : ℕ) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ slab (Icc a b), JetBound n (f q) x ε := by
  have H : ∀ᶠ q in 𝓝 p, ∀ j ∈ Iic n, ∀ x ∈ brick a b, ‖iteratedFDeriv ℝ j (f q) x‖ < ε := by
    refine (eventually_all_finite (finite_Iic _)).mpr fun j _ =>
      (compact_brick a b).eventually_forall_of_forall_eventually fun x _ =>
      (h.iter j).norm.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [hp]
  exact H.mono fun q hq => h.jet q (fun j hj y hy => (hq j hj y hy).le)

theorem coefficient (h : Regular A) (hg : ∀ p x, (A p x).p.Good)
    {K : Set P} (hk : IsCompact K) (n : ℕ) (a b : ℝ) :
    ∃ M, ∀ p ∈ K, SmoothCoeff n M (Icc a b) (A p) := by
  have hd := compact_brick a b
  obtain ⟨L, _, hL⟩ := exists_quad_bound ((hk.prod hd).image h.continuous.fst)
    (by rintro _ ⟨_, _, rfl⟩; exact hg _ _)
  have H : ∀ᶠ M in atTop, ∀ j ∈ Iic n, ∀ p ∈ K, ∀ x ∈ brick a b,
      ‖iteratedFDeriv ℝ j (A p) x‖ ≤ M := by
    refine (eventually_all_finite (finite_Iic _)).mpr fun j _ => ?_
    obtain ⟨C, hC⟩ := (hk.prod hd).bddAbove_image (h.iter j).norm.continuousOn
    exact (eventually_ge_atTop C).mono fun M hm p hp x hx =>
      (hC ⟨(p, x), ⟨hp, hx⟩, rfl⟩).trans hm
  obtain ⟨M, hM, hm⟩ := (H.and (eventually_ge_atTop L)).exists
  refine ⟨M, fun p hp => ⟨h.jet _ (fun j hj => hM j hj p hp), fun t _ => h.per p t,
    fun _ _ => hg _ _, fun x hx ξ => ?_⟩⟩
  obtain ⟨m, hmx⟩ := hop_brick hx
  rw [← hop_eq (h.per p _) m]
  exact (hL _ ⟨(p, _), ⟨hp, hmx⟩, rfl⟩ ξ).trans
    (mul_le_mul_of_nonneg_right hm ((hg p _).quad_nonneg _))

variable (E) in
theorem bound [FiniteDimensional ℝ E]
    (ha : Regular A) (hg : ∀ p x, (A p x).p.Good)
    {K : Set P} (hK : IsCompact K) (hab : a < b) (j : ℕ) :
    ∃ C > 0, ∀ p ∈ K, ∀ s ∈ Icc a b, ∀ {f u : X 4 → ι → E}
      (_ : ContDiff ℝ ∞ f) (_ : ∀ t, Torus.Per (slice f t))
      (_ : (A p).SmoothZero s f u) {M}
      (_ : ∀ x ∈ slab (Icc a b), JetBound (j+3) f x M),
    ∀ x ∈ slab (Icc a b), JetBound j u x (C * M) := by
  obtain ⟨L, hL⟩ := ha.coefficient hg hK (j+5) a b
  obtain ⟨C, hc, hC⟩ := zero_bound E ι (show 5 ≤ j+5 by omega) L
  refine ⟨C * Real.exp (C * (b-a)), by positivity, ?_⟩
  intro p hp s hs f u _ hfp hu
  have hu' (k : ℕ∞) : COn k u (slab (Icc a b)) :=
    fun _ _ => CAt.lower hu.smooth.contDiffAt le_top
  exact fun {_} => hC j (mem_Iic.mpr (by omega)) hab hs (hL p hp)
    ⟨hu' _, fun x _ => hu.eqn x, yPath_ydata hab (by omega) (hu' _) (fun t _ => hu.per t)⟩
    hu.data (hu' _) (fun t _ => hfp t)

end Regular

/-! ### Subtraction -/

section
variable {B C : LinearEq ι} {f g u v : X 4 → ι → E} {s : ℝ}

theorem difference (hu : B.SmoothZero s f u) (hv : C.SmoothZero s g v) :
    B.SmoothZero s ((f-g) + fun x => (B x - C x).acc v x) (u-v) := by
  have cu (x) : CAt 2 u x := CAt.lower hu.smooth.contDiffAt le_top
  have cv (x) : CAt 2 v x := CAt.lower hv.smooth.contDiffAt le_top
  refine ⟨hu.smooth.sub hv.smooth, fun t => (hu.per t).sub (hv.per t), fun x => ?_, ?_⟩
  · rw [Coeff.acc_sub _ (cu x) (cv x), Pi.sub_def u v, pds_sub [0, 0] (cu x) (cv x),
      hu.eqn, hv.eqn, Pi.add_apply, Pi.sub_apply, Coeff.sub_acc]
    abel
  · have e : ydata (u-v) s = ydata u s - ydata v s :=
      Prod.ext rfl (funext fun _ => pd_sub 0
        ((cu _).diff (by decide)) ((cv _).diff (by decide)))
    rw [e, hu.data, hv.data, sub_self]

theorem scale (hu : B.SmoothZero s f u) (c : ℝ) :
    B.SmoothZero s (c • f) (c • u) := by
  let L := c • ContinuousLinearMap.id ℝ (ι → E)
  have cu (x) : CAt 2 u x := CAt.lower hu.smooth.contDiffAt le_top
  refine ⟨L.contDiff.comp hu.smooth, fun _ _ _ => congrArg L (hu.per ..), fun x => ?_, ?_⟩
  · rw [Coeff.acc_smul _ _ (cu x), Pi.smul_apply, ← smul_add, ← hu.eqn]
    exact pds_clm L [0, 0] (cu x)
  · have e : ydata (c • u) s = c • ydata u s :=
      Prod.ext rfl (funext fun _ => pd_clm 0 L ((cu _).diff (by decide)))
    rw [e, hu.data, smul_zero]

end

variable {f u : P → X 4 → ι → E}

omit [NormedSpace ℝ P] in
theorem regular_const {g : X 4 → F} (h : ContDiff ℝ ∞ g) (hp : ∀ t, Per (slice g t)) :
    Regular (fun _ : P => g) :=
  ⟨fun _ _ => joint_const_param h.contDiffAt, fun _ => hp⟩

/-- Stability by subtracting at a fixed parameter. -/
theorem stability [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (ha : Regular A) (hg : ∀ p x, (A p x).p.Good)
    (hf : Regular f) {s : ℝ} (hu : ∀ p, (A p).SmoothZero s (f p) (u p)) :
    Regular u := by
  have cu p x n : ContDiffAt ℝ (n : ℕ) (u p) x :=
    CAt.lower (hu p).smooth.contDiffAt le_top
  refine ⟨fun _ _ j _ => Eventually.of_forall fun z => ⟨cu _ _ _, ?_⟩, fun _ => (hu _).per⟩
  obtain ⟨p, x⟩ := z
  let g := fun q => (f q - f p) + fun y => (A q y - A p y).acc (u p) y
  have rg : Regular g :=
    .add (hf.sub (regular_const (hf.smooth p) (hf.per p)))
      ((ha.sub (regular_const (ha.smooth p) (ha.per p))).accel
        (regular_const (hu p).smooth (hu p).per))
  have zero : g p = 0 := by ext; simp [g]
  obtain ⟨a, ha'⟩ := exists_lt (min s (x 0))
  obtain ⟨b, hb⟩ := exists_gt (max s (x 0))
  rw [lt_min_iff] at ha'
  rw [max_lt_iff] at hb
  obtain ⟨K, hk, hp⟩ := exists_compact_mem_nhds p
  obtain ⟨C, hc, hC⟩ := Regular.bound E ha hg hk (ha'.1.trans hb.1) j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₁ := rg.small zero (j+3) a b (show 0 < ε / 2 / C by positivity)
  have h₂ : ∀ᶠ y : X 4 in 𝓝 x, y ∈ slab (Icc a b) :=
    (continuous_apply 0).continuousAt (Icc_mem_nhds ha'.2 hb.2)
  have h₃ := Metric.tendsto_nhds.mp ((cu p x j).continuousAt_iteratedFDeriv le_rfl) (ε/2)
    (half_pos he)
  filter_upwards [continuousAt_fst.eventually h₁, continuousAt_snd.eventually h₂,
    continuousAt_snd.eventually h₃, continuousAt_fst hp]
    with ⟨q, y⟩ hf' hy hy' hq
  have h := (hC q hq s ⟨ha'.1.le, hb.1.le⟩ (rg.smooth q) (rg.per q)
    (difference (hu q) (hu p)) hf' y hy).2 j le_rfl
  rw [iteratedFDeriv_sub_apply (cu _ _ _) (cu _ _ _), ← dist_eq_norm, mul_div_cancel₀ _ hc.ne'] at h
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt h hy').trans_eq (add_halves ε))

/-! ### The class generated by linear wave solves -/

/--
Starting from arbitrary jointly smooth fields, we close under linear wave
solves (with smooth coefficients), and the operations which will arise
in differentiating them.
-/
inductive Generated : (P → X 4 → ι → E) → Prop where
  | base {f : _} : Family f → Generated f
  | add {f g : _} : Generated f → Generated g → Generated (f + g)
  | diff {f : _} (i : Fin 4) : Generated f → Generated (fun p => pd i (f p))
  | accel {A : P → LinearEq ι} {f : _} :
      Family A → Generated f → Generated (fun p x => (A p x).acc (f p) x)
  | solve {A : P → LinearEq ι} {f u : _} {s : ℝ} :
      Family A → (∀ p x, (A p x).p.Good) → Generated f →
      (∀ p, (A p).SmoothZero s (f p) (u p)) → Generated u

theorem Generated.param (h : Generated f) {g : Q → P} (hg : ContDiff ℝ ∞ g) :
    Generated (fun q => f (g q)) := by
  induction h with
  | base h => exact .base (h.param hg)
  | add _ _ a b => exact a.add b
  | diff i _ a => exact a.diff i
  | accel h _ a => exact a.accel (h.param hg)
  | solve h k _ e a => exact a.solve (h.param hg) (fun _ => k _) (fun _ => e _)

theorem Generated.regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    (h : Generated f) : Regular f := by
  induction h with
  | base h => exact h.regular
  | add _ _ a b => exact a.add b
  | diff i _ a => exact a.diff i
  | accel h _ a => exact h.regular.accel a
  | solve h k _ e a => exact stability h.regular k a e

/-! ### Taking an extended slope in a parameter direction -/

def move (v : P) (q : P × ℝ) : P := q.1 + q.2 • v

theorem move_smooth (v : P) : ContDiff ℝ ∞ (move v) :=
  contDiff_fst.add (contDiff_snd.smul contDiff_const)

/-- `g` computes the slope off `h=0`. -/
def Slope (v : P) (f : P → X 4 → F) (g : P × ℝ → X 4 → F) : Prop :=
  ∀ q : P × ℝ, q.2 ≠ 0 → g q = q.2⁻¹ • (f (move v q) - f q.1)

/-- For smooth input use smooth division. -/
theorem Family.slope [FiniteDimensional ℝ F] {f : P → X 4 → F} (hf : Family f) (v : P) :
    ∃ g, Family g ∧ Slope v f g := by
  let g (q : P × ℝ) (x : X 4) := slopeAt (uncurry f) (q.1, x) (v, 0) q.2
  have cg : ContDiff ℝ ∞ (uncurry g) := by
    have hf' : ContDiff ℝ (↑(⊤ + 1 : ℕ∞)) (uncurry f) := by simpa using hf.smooth
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact contDiffAt_slopeAt (contDiffAt_fst.fst.prodMk contDiffAt_snd) contDiffAt_const
      contDiffAt_fst.snd hf'.contDiffAt hf'.contDiffAt
  have H : Slope v f g := by
    intro q hq
    funext x
    simp [g, slopeAt, hq, move]
  refine ⟨g, ⟨cg, ?_⟩, H⟩
  rintro ⟨p, h⟩ t x k
  have c y : Continuous (fun r => slice (g (p, r)) t y) :=
    cg.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  refine closure_minimal (s := {(0 : ℝ)}ᶜ) ?_ (isClosed_eq (c _) (c _))
    (dense_compl_singleton _ h)
  intro r hr
  change slice (g (p, r)) t _ = _
  rw [H (p, r) hr]
  exact congrArg (fun z => r⁻¹ • z) ((hf.per _ t).sub (hf.per _ t) x k)

variable {v : P} {B : P × ℝ → LinearEq ι} {g : P × ℝ → X 4 → ι → E}

theorem Slope.accel (hf : Regular f) (ha : Slope v A B) (hg : Slope v f g) :
    Slope v (fun p x => (A p x).acc (f p) x)
      (fun q x => (A (move v q) x).acc (g q) x + (B q x).acc (f q.1) x) := by
  intro q hq
  funext x
  have cd : CAt 2 (f (move v q) - f q.1) x := (hf.smoothAt _ _).sub (hf.smoothAt _ _)
  dsimp only
  rw [hg q hq, ha q hq, Coeff.acc_smul _ _ cd,
    Coeff.acc_sub _ (hf.smoothAt _ _) (hf.smoothAt _ _)]
  simp only [Pi.smul_apply, Pi.sub_apply, Coeff.smul_acc, Coeff.sub_acc]
  rw [← smul_add, sub_add_sub_cancel]

theorem Slope.diff (i : Fin 4) (hf : Regular f) (hg : Slope v f g) :
    Slope v (fun p => pd i (f p)) (fun q => pd i (g q)) := by
  intro q hq
  funext x
  dsimp only
  rw [hg q hq, Pi.smul_apply, Pi.sub_apply,
    ← pd_sub i ((hf.smoothAt _ _).diff1) ((hf.smoothAt _ _).diff1)]
  exact pd_clm i (q.2⁻¹ • ContinuousLinearMap.id ℝ _)
    (((hf.smoothAt _ _).diff1).sub ((hf.smoothAt _ _).diff1))

/-- The quotient itself solves the expected equation whenever q.2 ≠ 0.
On the missing slice solve that equation by smooth global existence. -/
theorem solveSlope [FiniteDimensional ℝ E] (ha : Family A) (hk : ∀ p x, (A p x).p.Good)
    {s : ℝ} (hu : ∀ p, (A p).SmoothZero s (f p) (u p))
    (hb : Slope v A B) (hg : Slope v f g)
    (hr : Regular (fun q x => g q x + (B q x).acc (u q.1) x)) :
    ∀ q : P × ℝ, ∃ w, (A (move v q)).SmoothZero s
      (fun x => g q x + (B q x).acc (u q.1) x) w ∧
      (q.2 ≠ 0 → w = q.2⁻¹ • (u (move v q) - u q.1)) := by
  intro q
  by_cases hq : q.2 ≠ 0
  · refine ⟨_, ?_, fun _ => rfl⟩
    have e := scale (difference (hu (move v q)) (hu q.1)) q.2⁻¹
    refine Eq.mp (congrArg (fun t => (A (move v q)).SmoothZero s t _) ?_) e
    funext x
    rw [hb q hq, hg q hq]
    simp only [Pi.smul_apply, Pi.add_apply, Coeff.smul_acc, smul_add, Pi.sub_apply]
  · obtain ⟨w, hw, hp, he, hd, hv⟩ :=
      LinearEq.exists_smooth_global (ha.regular.smooth (move v q)) (ha.per _) (hk _)
        (hr.smooth q) (hr.per q) (d := 0) (v := 0) contDiff_const contDiff_const
        (fun _ _ => rfl) (fun _ _ => rfl) s
    exact ⟨w, ⟨hw, hp, he, Prod.ext hd hv⟩, fun h => (hq h).elim⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

/-- Closure of the generated class under extended slopes (in the enlarged
parameter space). -/
theorem Generated.slope (h : Generated f) (v : P) :
    ∃ g, Generated g ∧ Slope v f g := by
  induction h with
  | base hf =>
    obtain ⟨_, hg, eg⟩ := hf.slope v
    exact ⟨_, .base hg, eg⟩
  | add _ _ a b =>
    obtain ⟨_, hg, eg⟩ := a
    obtain ⟨_, hk, ek⟩ := b
    refine ⟨_, hg.add hk, fun q hq => ?_⟩
    rw [Pi.add_apply, eg q hq, ek q hq, ← smul_add, sub_add_sub_comm]
    rfl
  | diff i hf a =>
    obtain ⟨_, hg, eg⟩ := a
    exact ⟨_, hg.diff i, eg.diff i hf.regular⟩
  | accel ha hf a =>
    obtain ⟨_, hb, eb⟩ := ha.slope v
    obtain ⟨_, hg, eg⟩ := a
    exact ⟨_, (hg.accel (ha.param (move_smooth v))).add ((hf.param contDiff_fst).accel hb),
      eb.accel hf.regular eg⟩
  | solve ha hk hf hu a =>
    obtain ⟨_, hb, eb⟩ := ha.slope v
    obtain ⟨_, hg, eg⟩ := a
    have src := hg.add (((hf.solve ha hk hu).param contDiff_fst).accel hb)
    choose w hw ew using solveSlope ha hk hu eb eg src.regular
    exact ⟨_, src.solve (ha.param (move_smooth v)) (fun _ => hk _) hw, ew⟩

/-! ### Smoothness -/

section
variable {κ : Type} [Axes P κ]

theorem Generated.derivative (h : Generated f) (i : κ ⊕ Fin 4) :
    ∃ d : P → X 4 → ι → E, Generated d ∧
      ∀ z, HasLineDerivAt ℝ (uncurry f) (uncurry d z) z (axis _ i) := by
  cases i with
  | inl i =>
    obtain ⟨g, hg, eg⟩ := h.slope (axis P i)
    refine ⟨_, hg.param (contDiff_id.prodMk (contDiff_const (c := 0))), ?_⟩
    rintro ⟨p, x⟩
    have c : Continuous (fun t => g (p, t) x) := hg.regular.continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    refine (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [eg (p, t) ht]
    rw [zero_add, zero_smul, add_zero, axis_inl, Prod.smul_mk, smul_zero,
      Prod.mk_add_mk, add_zero]
    rfl
  | inr i =>
    refine ⟨_, h.diff i, ?_⟩
    rintro ⟨p, x⟩
    have k := (h.regular.smoothAt p x).diff1.hasFDerivAt.hasLineDerivAt (axis _ i)
    simp only [axis_inr, HasLineDerivAt, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact k

end

theorem Generated.smooth (h : Generated f) : ContDiff ℝ ∞ (uncurry f) := by
  let := Axes.ofBasis (Module.finBasis ℝ P)
  let I := Fin (Module.finrank ℝ P) ⊕ Fin 4
  let G := {g : P → X 4 → ι → E // Generated g}
  choose d hd hline using fun (i : I) (g : G) => g.prop.derivative i
  let D (w : List I) : G := w.foldr (fun i g => ⟨d i g, hd i g⟩) ⟨f, h⟩
  have H := of_line_jet (k := ⊤) isOpen_univ (fun w => uncurry (D w).val)
    (fun w _ => (D w).prop.regular.continuous.continuousOn)
    (fun i w _ x _ => hline i (D w) x)
  exact contDiff_iff_contDiffAt.mpr fun x => H.1 x trivial

end Parametric

-- end internal

variable [FiniteDimensional ℝ E]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth coefficient and source families yield smooth solution families. -/
public theorem LinearEq.smooth_parameter [FiniteDimensional ℝ P] {A : P → LinearEq ι}
    (ha : ContDiff ℝ ∞ (fun z : P × X 4 => A z.1 z.2))
    (hp : ∀ p t, Torus.Per (slice (A p) t))
    (hg : ∀ p x, (A p x).p.Good)
    {f u : P → X 4 → ι → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hfp : ∀ p t, Torus.Per (slice (f p) t))
    {s : ℝ} (hu : ∀ p, (A p).SmoothZero s (f p) (u p)) :
    ContDiff ℝ ∞ (Function.uncurry u) := /-impl-/ by
  exact Parametric.Generated.smooth (.solve ⟨ha, hp⟩ hg (.base ⟨hf, hfp⟩) hu)

variable (E)

/-- Uniform bound for a smooth family of equations. Stated in the same setting as
`smooth_parameter` (finite-dimensional parameter and smooth sources;
such hypotheses needn't all play a role for this estimate on its own). -/
public theorem LinearEq.parameter_bound [FiniteDimensional ℝ P] {A : P → LinearEq ι}
    (ha : ContDiff ℝ ∞ (fun z : P × X 4 => A z.1 z.2))
    (hp : ∀ p t, Torus.Per (slice (A p) t))
    (hg : ∀ p x, (A p x).p.Good)
    {K : Set P} (hK : IsCompact K) (hab : a < b) (j : ℕ) :
    ∃ C > 0, ∀ p ∈ K, ∀ s ∈ Icc a b, ∀ {f u : X 4 → ι → E}
      (_ : ContDiff ℝ ∞ f) (_ : ∀ t, Torus.Per (slice f t))
      (_ : (A p).SmoothZero s f u) {M}
      (_ : ∀ x ∈ slab (Icc a b), JetBound (j+3) f x M),
    ∀ x ∈ slab (Icc a b), JetBound j u x (C * M) := /-impl-/ by
  exact Parametric.Regular.bound E (Parametric.Family.regular ⟨ha, hp⟩) hg hK hab j

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
