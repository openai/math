module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Cells
import OAI.MathematicalPhysics.NewtonianGravity.VolumeQuantitative
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.FastVolume

/-!
# Flux of ambiguous inputs (§CJ)

Absolute omission estimates in `Desk`:

* on base fibers of angular momentum, avoiding observation bin boundaries;
* at each fixed clean base, avoiding digit thresholds in virtual pairs.

This proves the single-scale `LossOK`, under our usual `Good` hypotheses
and knob hierarchy (`eventually_lossOK`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk

open CJ Filter Topology Set MeasureTheory
open ENNReal (ofReal)
open scoped ENNReal FastVolume
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3

variable {D : Dim}

/-!
## Strips near grid boundaries
-/

lemma small_mul {C R : ℝ} {x : ℝ≥0∞} (hc : 0 ≤ C) (hx : x ≤ ofReal R) :
    ofReal C * x ≤ ofReal (C * R) := by
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hx _

lemma small_cover {E ι : Type*} [MeasurableSpace E] [Fintype ι] {μ : Measure E}
    {s : Set E} {t : ι → Set E} {C : ℝ} (hc : ∀ x ∈ s, ∃ i, x ∈ t i)
    (ht : ∀ i, μ (t i) ≤ ofReal C) :
    μ s ≤ ofReal (Fintype.card ι * C) := by
  calc
    _ ≤ μ (⋃ i, t i) := measure_mono (fun x hx => mem_iUnion.mpr (hc x hx))
    _ ≤ ∑ i, μ (t i) := measure_iUnion_fintype_le μ t
    _ ≤ ∑ _i : ι, ofReal C := Finset.sum_le_sum (fun i _ => ht i)
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp

def strip (n : ℕ) (δ L : ℝ) : Set ℝ :=
  {x | |x| ≤ L ∧ ¬ Away n δ x}

lemma strip_le (n : ℕ) {δ L : ℝ} (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hd : δ ≤ L) :
    volume (strip n δ L) ≤ ofReal (8 * L * 2 ^ n * (2 * δ)) := by
  let N := ⌈2 * L * 2 ^ n⌉
  have z : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  have a := one_le_mul_of_one_le_of_one_le hL z
  have lo : 2 * L * 2 ^ n ≤ N := Int.le_ceil _
  have hi : (N : ℝ) < 2 * L * 2 ^ n + 1 := Int.ceil_lt_add_one _
  have nn : 0 ≤ N := by exact_mod_cast (show (0 : ℝ) ≤ N by est [lo, a])
  have card : (Fintype.card (Icc (-N) N) : ℝ) ≤ 8 * L * 2 ^ n := by
    rw [Fintype.card_Icc, ← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
    push_cast
    est [hi, a]

  let c (i : ℤ) : ℝ := i * (1 / 2 ^ n)
  let t (i : Icc (-N) N) := Icc (c i - δ) (c i + δ)
  have ht i : volume (t i) ≤ ofReal (2 * δ) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by est)
  refine (small_cover ?_ ht).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right card (mul_nonneg zero_le_two hδ)))
  rintro x ⟨hx, h⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  have d : |x - c i| ≤ δ := not_lt.mp hi
  have s : |c i| ≤ 2 * L := by est [d, hx, hd]
  rw [show c i = (i : ℝ) / 2 ^ n from mul_one_div _ _, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_iff₀ (by positivity)] at s
  have si : |i| ≤ N := by exact_mod_cast s.trans lo
  refine ⟨⟨i, abs_le.mp si⟩, ?_⟩
  change c i - δ ≤ x ∧ x ≤ c i + δ
  constructor <;> est [d]

/-!
## Fiber control in the digital loss calculation

Package the fixed-dimensional polynomial estimates we use. Roughly,
preimages of strips on a bounded region cost at most a power of L,
given quantitative submersivity (checked below in the actual cases).
For the base, "volume" here means flux conditioned at any level of
angular momentum, up to weight factors bounded separately.
-/

section
variable (X : Desk D)

/-- Bound used for right inverse and Hessian in all applications. -/
abbrev limit := X.R 10

/-- Rate paying for dimension-dependent polynomial costs. -/
abbrev fee := X.R X.k.bin

abbrev μ (j : Biv D.d) := fiberVol X.J j

structure VolumeOK : Prop where
  weight : X.L ^ (D.d * D.p) * X.L ^ D.d ≤ X.fee
  total (j) : X.μ j {x | FiberControl X.J x X.limit} ≤ ofReal X.fee
  base (g : D.Base → ℝ) j s :
    X.μ j ({x | FiberControl (fun b => (X.J b, g b)) x X.limit} ∩ g ⁻¹' s)
      ≤ ofReal X.fee * volume s
  offset (g : D.Z → ℝ) s :
    volume ({z | FiberControl g z X.limit} ∩ g ⁻¹' s) ≤ ofReal X.fee * volume s

end

theorem eventually_volumeOK (D : Dim) : ∀ᶠ k in hierarchy,
    ∀ X : Desk D, X.k = k → X.Good → X.VolumeOK := by
  obtain ⟨n, ht⟩ := exists_fiberVol_le_pow D.Base (Biv D.d)
  obtain ⟨m, hb⟩ := exists_fiberVol_preimage_le_pow D.Base (Biv D.d) ℝ
  obtain ⟨p, ho⟩ := exists_volume_preimage_le_pow D.Z ℝ
  have ev (C : ℝ) : ∀ᶠ k in hierarchy, C ≤ k.bin :=
    (tendsto_knob_hi _).eventually (eventually_ge_atTop C)
  filter_upwards [Knobs.eventually_strong, ev (D.d * D.p + D.d : ℕ),
    ev (10 * n), ev (10 * m), ev (10 * p)] with k hk hw hn hm hp X he h
  subst k
  have hl : 2 ≤ X.limit := by pay h
  have small {i : ℕ} (hi : 10 * (i : ℝ) ≤ X.k.bin) : ofReal (X.limit ^ i) ≤ ofReal X.fee := by
    apply ENNReal.ofReal_le_ofReal
    power_bound h.pow
    exact hi
  exact {
    weight := by
      rw [← pow_add, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h.pow.one_lt.le hw
    total j := (ht _ hl _ j).trans (small hn)
    base g j s := (hb _ hl _ g j s).trans (mul_le_mul_left (small hm) _)
    offset g s := (ho _ hl g s).trans (mul_le_mul_left (small hp) _)
  }

-- Use uniform single-scale hypotheses on helper lemmas.
set_option linter.unusedSectionVars false

namespace Good

variable {X : Desk D} [X.k.Strong] (h : X.Good)
include h

/-- Uniform way to supply fiber control from the analytic estimates. -/
lemma control {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x : E} (hx : ‖x‖ ≤ X.limit)
    (ha : ABound (X.R (-1)) f x (X.R 2))
    (hr : ∃ A : F →L[ℝ] E, ‖A‖ ≤ X.limit ∧ ∀ v, fderiv ℝ f x (A v) = v) :
    FiberControl f x X.limit := by
  have near y (hy : y ∈ Metric.ball x X.limit⁻¹) : ABound (X.R (-2)) f y (X.R 2) :=
    ha.move (by pay h [(Metric.mem_ball.mp hy).le])
  refine ⟨hx, fun y hy => (near y hy).contDiffAt (by rates_pos), fun y hy => ?_, hr⟩
  refine ((near y hy).norm_iteratedFDeriv_le (by rates_pos) 2).trans ?_
  rw [Nat.cast_ofNat]
  pay h

/-!
## Avoiding bins on joints: transversality

Control of the fiber problem (angular momentum, observation). To vary spin at
fixed energy we can just scale the spinor; the observation variation reduces
by symmetry to variation of the spin argument in normalized coordinates. For
spin variation *on a joint*, correct by a small tangent vector coming from the
momentum rank estimate. This costs very little in the observation derivative.

No choice of explicit chart minor here: we obtain a controlled right inverse,
then appeal to common quantitative volume estimates.
-/

variable {e : ℝ} {b : D.Base} {a : ℕ}

lemma J_control (hb : b ∈ X.wide e) : FiberControl X.J b X.limit := by
  obtain ⟨A, hA, hR⟩ := (h.angular hb).right
  exact h.control (by pay h [(h.ord hb).size]) ((h.angular hb).bound.shrink (by pay h))
    ⟨A, by pay h [hA], hR⟩

lemma O_bound (hb : b ∈ X.wide e) (ha : a < X.count) :
    ABound (X.R (-0.1)) (X.O e a) b 1 := by
  apply ((h.regular hb).obs_est ha).comp (f := X.P e) _ (by rates_pos)
  exact ((h.ord hb).pack.variation (by pay h)).mono (by pay h)

/-! ### Observation derivative under radial variation -/

def ray (b : D.Base) (r : ℝ) : D.Base := (b.1, r • b.2)

def line (X : Desk D) (e : ℝ) (b : D.Base) (r : ℝ) : D.NB :=
  X.P e b + ((r ^ 2 - 1) * X.spin e b / X.nb.ell) • spinDirection D

omit h in
lemma ray_eq (X : Desk D) (e b) {r : ℝ} (hr : 0 < r) :
    ∃ g : D.Symmetry, g.Diag ∧ X.P e (ray b r) = g.nb (line X e b r) := by
  let g := D.diagonal r hr _ (Spinor.dot_one D.hd)
  have gs (w) : g.spinor w = r • w := by
    change r • Spinor.mul (Spinor.one D.d) w = _
    rw [Spinor.one_mul D.hd]
  have ej : (X.inp e).j X.nb.idx (ray b r) = r ^ 2 * X.spin e b := by
    rw [ray, Dim.Inputs.j, Spinor.I_smul, mul_div_assoc]
    rfl
  refine ⟨g, rfl, ?_⟩
  have gn (p) : g.nb p = (p.1, r • p.2) := Prod.ext rfl (gs p.2)
  unfold ray at ej
  simp only [line, gn, spinDirection, P, NBScale.pack,
    X.phys_par, Dim.Inputs.cf, Dim.Inputs.α, ej, ray, Spinor.frame_smul D.hd hr.ne',
    NBScale.offsetCF, NBScale.offset, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    mul_zero, add_zero, smul_eq_mul, mul_one, Prod.mk.injEq, true_and, and_true]
  rw [← add_div]
  congr 1
  change _ = X.spin e b - _ + _
  ring

lemma radial_eq (hb : b ∈ X.wide e) (ha : a < X.count) :
    fderiv ℝ (X.O e a) b (X.radial b) =
      (2 * X.spin e b / X.nb.ell) *
        fderiv ℝ (X.m.obs a) (X.P e b) (spinDirection D) := by
  have ry : ray b 1 = b := by simp [ray]
  have ly : line X e b 1 = X.P e b := by simp [line]
  have rd : HasDerivAt (ray b) (X.radial b) 1 := by
    have d := (hasDerivAt_id' (1 : ℝ)).smul_const b.2
    rw [one_smul] at d
    exact (hasDerivAt_const _ b.1).prodMk d
  have ld : HasDerivAt (line X e b)
      ((2 * X.spin e b / X.nb.ell) • spinDirection D) 1 := by
    have d := hasDerivAt_pow 2 (1 : ℝ)
    rw [one_pow, mul_one, Nat.cast_ofNat] at d
    exact (((((d.sub_const _).mul_const _).div_const _).smul_const _).const_add _)
  have ev : X.O e a ∘ ray b =ᶠ[𝓝 1] X.m.obs a ∘ line X e b := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ),
      rd.continuousAt.eventually ((X.wide_open e).mem_nhds (ry.symm ▸ hb)),
      ld.continuousAt.eventually
        (Metric.closedBall_mem_nhds _ (show 0 < X.H⁻¹ by rates_pos))]
      with r hr rmem lmem
    rw [ly] at lmem
    obtain ⟨g, hg, eq⟩ := ray_eq X e b hr
    exact (h.twin ⟨_, _, hb, lmem⟩ (X.seed rmem)).obs g hg eq a ha
  have h₁ := ((h.O_bound hb ha).analyticAt (by rates_pos)).differentiableAt.hasFDerivAt
  have h₂ := (((h.regular hb).obs_est ha).analyticAt
    (by rates_pos)).differentiableAt.hasFDerivAt
  have eq := (h₁.comp_hasDerivAt_of_eq _ rd ry.symm).unique
    ((h₂.comp_hasDerivAt_of_eq _ ld ly.symm).congr_of_eventuallyEq ev)
  rwa [map_smul, smul_eq_mul] at eq

lemma radial_slope (hb : b ∈ X.wide e) (ha : a < X.count) :
    2 * X.R (-0.01) ≤ |fderiv ℝ (X.O e a) b (X.radial b)| := by
  have hp := mul_le_mul_of_nonneg_left (h.angular hb).spin zero_le_two
  have hs : 0 < 2 * X.spin e b := lt_of_lt_of_le (by rates_pos) hp
  have he := X.nb_pos.ell
  rw [h.radial_eq hb ha, abs_mul, abs_of_pos (div_pos hs he)]
  exact hp.trans ((div_mul_cancel₀ _ he.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left ((h.center hb).slope a ha) (div_pos hs he).le))

/-! ### Right inverse -/

lemma joint_right {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : E →L[ℝ] F) (g : E →L[ℝ] ℝ) (hg : ‖g‖ ≤ X.R 0.2)
    (v : E) (hv : ‖v‖ ≤ X.R 0.2)
    (hjv : ‖j v‖ ≤ X.R 0.01) (hgv : 2 * X.R (-0.01) ≤ |g v|)
    (right : ∃ A : F →L[ℝ] E, ‖A‖ ≤ X.R (-0.9) ∧ ∀ t, j (A t) = t) :
    ∃ B : (F × ℝ) →L[ℝ] E, ‖B‖ ≤ X.limit ∧ ∀ y, j.prod g (B y) = y := by
  obtain ⟨A, hA, Aj⟩ := right
  -- Correct v for angular variation.
  let u := v - A (j v)
  have hu : ‖u‖ ≤ X.R 0.3 := by pay h [hv, hA, hjv]
  have ju : j u = 0 := by rw [map_sub, Aj, sub_self]
  have gu : X.R (-0.01) ≤ |g u| := by
    have err : |g (A (j v))| ≤ X.R (-0.01) := by pay h [hg, hA, hjv]
    rw [map_sub]
    est [hgv, err]

  let Fst := A.comp (ContinuousLinearMap.fst ℝ F ℝ)
  let B := Fst + ((ContinuousLinearMap.snd ℝ F ℝ) - g.comp Fst).smulRight ((g u)⁻¹ • u)
  have eq (y) : B y = A y.1 + (y.2 - g (A y.1)) • ((g u)⁻¹ • u) := rfl
  have nz := abs_pos.mp ((X.R_pos _).trans_le gu)
  refine ⟨B, ContinuousLinearMap.opNorm_le_of_unit_norm (by rates_pos) ?_, fun y => ?_⟩
  · intro y hy
    have inv : |(g u)⁻¹| ≤ X.R 0.1 := by rw [abs_inv]; pay h [] [gu]
    rw [eq]
    pay h [hg, hA, hu, inv, hy.le]
  · rw [eq, ContinuousLinearMap.prod_apply]
    simp only [map_add, map_smul, ju, Aj, smul_zero, add_zero, smul_eq_mul,
      inv_mul_cancel₀ nz, mul_one, add_sub_cancel, Prod.mk.eta]

lemma O_control (hb : b ∈ X.wide e) (ha : a < X.count) :
    FiberControl (fun x => (X.J x, X.O e a x)) b X.limit := by
  have ja := h.angular hb
  have j := ja.bound
  have o := h.O_bound hb ha
  refine h.control (h.J_control hb).norm_le ?_ ?_
  · exact ((j.shrink (s := X.R (-1)) (by pay h)).prodMk
      (o.shrink (by pay h))).mono (by pay h)
  · have dj := (j.analyticAt (by rates_pos)).differentiableAt.hasFDerivAt
    have dO := (o.analyticAt (by rates_pos)).differentiableAt.hasFDerivAt
    rw [(dj.prodMk dO).fderiv]
    exact h.joint_right _ _ ((o.norm_fderiv_le (by rates_pos)).trans (by pay h)) (X.radial b)
      (by unfold radial; pay h [(h.ord hb).size]) ja.radial (h.radial_slope hb ha) ja.right

end Good

/-!
## Offset probes for the digital loss estimate

To avoid boundaries at the tests *after* applying a sensor, probe **all**
placements on the padded grid at the given cell base and offset.
Each probe is a small perturbation of axis projection plus a constant,
so is quantitatively submersive.
-/

section
variable (X : Desk D)

/-- Test index; `none` for checking the face margin instead of a sensor. -/
abbrev ProbeIndex := Option (Fin X.count × X.B.padded.Idx) × Axis D.d

def probe (e : ℝ) (b : D.Base) (i : X.ProbeIndex) (z : D.Z) : ℝ :=
  match i.1 with
  | none => X.g.mesh / 2 + z i.2
  | some (a, j) => X.post a (X.B.padded.center j) (X.P e b, z) i.2

abbrev probeRadius := (X.H ^ 2)⁻¹
abbrev probeError := (X.H ^ 10)⁻¹

end

namespace Good

variable {X : Desk D} [X.k.Strong] (h : X.Good)
include h

variable {e : ℝ} {b : D.Base} {z : D.Z}

/-- Smallness of the lift increments relative to (packed base, placement). -/
lemma lift_small (hb : b ∈ X.wide e) {v : D.Z} (hv : ‖v‖ ≤ X.cap)
    (hz : ‖z‖ ≤ X.g.mesh) :
    ABound X.probeRadius (fun y => X.m.lift v (X.P e b, y) - (X.P e b, v)) z (X.H⁻¹ / 2) := by
  let p := X.P e b
  have iz := ABound.id (r := X.probeRadius) (x := z)
  have kt : ABound X.probeRadius (fun y => (κ v y, p) - ((0 : ℝ), p)) z (X.H⁻¹ / 2) := by
    rw [show (fun y => (κ v y, p) - (0, p)) = (fun y => (pairsForm D.d v y * 2⁻¹, (0 : D.NB))) by
      funext y; rw [Prod.mk_sub_mk, sub_self, sub_zero, κ, div_eq_mul_inv]]
    have u := (iz.clm (pairsForm D.d v)).mul (ABound.const 2⁻¹)
    refine (u.prodMk (ABound.zero.mono (show 0 ≤ X.H⁻¹ / 2 by rates_pos))).mono ?_
    exact max_le (by pay h [hz, h.mesh, hv, h.cap_le, h.pairs_le]) le_rfl
  have c := (h.regular hb).C_est (b := p) (by rw [dist_self]; rates_pos)
    (t := 0) (by rw [abs_zero]; rates_pos)
  have cb := c.comp_lt (f := fun y => (κ v y, p)) kt (half_lt_self (by rates_pos))
  refine ((cb.prodMk iz).mono (by pay h [hz, h.mesh])).congr ?_
  intro y _
  exact Prod.ext rfl (add_sub_cancel_left v y)

lemma probe_shape (hb : b ∈ X.wide e) (i : X.ProbeIndex) (hz : z ∈ X.g.offsets) :
    ∃ c : ℝ, |c| ≤ X.H ∧
      ABound X.probeRadius (fun y => X.probe e b i y - (c + y i.2)) z X.probeError := by
  rcases i with ⟨_ | ⟨a, j⟩, ax⟩
  · refine ⟨X.g.mesh / 2, by pay h [h.mesh], ?_⟩
    simp only [probe, sub_self]
    exact ABound.zero.mono (by rates_pos)
  let v := X.B.padded.center j
  have hv := (h.padded_cap j).trans h.cap_lt.le
  refine ⟨v ax, (norm_le_pi_norm v ax).trans hv, ?_⟩
  have s := (h.regular hb).sensor_est a.isLt (x := (X.P e b, v))
    ⟨by rw [dist_self]; rates_pos, hv⟩
  exact (s.comp_lt (f := fun y => X.m.lift v (X.P e b, y))
    (h.lift_small hb (h.padded_cap j) (h.norm_offset hz))
    (half_lt_self (by rates_pos))).snd.apply ax

lemma probe_bound (hb : b ∈ X.wide e) (i : X.ProbeIndex) (hz : z ∈ X.g.offsets) :
    ABound X.probeRadius (X.probe e b i) z X.L := by
  obtain ⟨c, hc, hs⟩ := h.probe_shape hb i hz
  have d := hs.add ((ABound.const c).add (ABound.id.apply i.2))
  simp only [sub_add_cancel] at d
  exact d.mono (by pay h [hc, h.norm_offset hz, h.mesh])

lemma probe_control (hb : b ∈ X.wide e) (i : X.ProbeIndex) (hz : z ∈ X.g.offsets) :
    FiberControl (X.probe e b i) z X.limit := by
  have bound := h.probe_bound hb i hz
  refine h.control (by pay h [h.norm_offset hz, h.mesh])
    ((bound.shrink (by pay h)).mono (by pay h)) ?_
  let G := fderiv ℝ (X.probe e b i) z
  let A : D.Z →L[ℝ] ℝ := ContinuousLinearMap.proj i.2
  have small : ‖G - A‖ ≤ 1 / 2 := by
    obtain ⟨c, _, hs⟩ := h.probe_shape hb i hz
    have d := (bound.analyticAt (by rates_pos)).differentiableAt.hasFDerivAt
    have derr := d.fun_sub ((hasFDerivAt_apply i.2 z).const_add c)
    rw [← derr.fderiv]
    exact (hs.norm_fderiv_le (by rates_pos)).trans (by pay h)
  let v : D.Z := Pi.single i.2 1
  have Av : A v = 1 := Pi.single_eq_same _ _
  have hv : ‖v‖ = 1 := (Pi.norm_single _).trans (norm_one)
  have slope : 1 / 2 ≤ G v := by
    have d := (G - A).le_opNorm v
    rw [sub_apply, Av, Real.norm_eq_abs, hv, mul_one] at d
    est [d, small]
  have gp : 0 < G v := one_half_pos.trans_le slope
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ ((G v)⁻¹ • v), ?_, fun r => ?_⟩
  · rw [ContinuousLinearMap.norm_toSpanSingleton]
    pay h [hv.le] [slope]
  · change G (r • (G v)⁻¹ • v) = _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ gp.ne', mul_one]

omit h [X.k.Strong] in
lemma margins_of_probe (hz : z ∈ X.g.offsets)
    (ho : ∀ a : Fin X.count, Away X.B.binDepth X.bin (X.O e a b))
    (hp : ∀ i, Away X.g.depth X.digit (X.probe e b i z)) :
    Margins X.B X.m X.bin X.digit (X.P e b) z := by
  refine ⟨fun a ha => ho ⟨a, ha⟩, ?_, fun a ha j ax _ => hp (some (⟨a, ha⟩, j), ax)⟩
  have ax (i) : ‖z i‖ < X.g.mesh / 2 - X.digit := by
    obtain ⟨lo, hi⟩ := hz i
    have l := hp (none, i) 0
    have r := hp (none, i) 1
    rw [Int.cast_zero, zero_mul, sub_zero] at l
    rw [Int.cast_one, one_mul] at r
    change X.digit < |X.g.mesh / 2 + z i| at l
    change X.digit < |X.g.mesh / 2 + z i - X.g.mesh| at r
    rw [Real.norm_eq_abs]
    est [lo, hi, l, r]
  exact (pi_norm_lt_iff ((norm_nonneg _).trans_lt (ax (.inl 0)))).mpr ax

/-!
## Grid size bounds for digital losses
-/

omit h in
lemma axes (D : Dim) : Fintype.card (Axis D.d) ≤ 6 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have := D.hd
  omega

lemma box_volume : volume X.g.box ≤ ofReal X.L := by
  have sub : X.g.box ⊆ Metric.closedBall 0 X.H := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h.box hz).trans h.cap_lt.le
  refine (measure_mono sub).trans ?_
  rw [Real.volume_pi_closedBall _ (by rates_pos)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by pay h) (axes D)).trans (by pay h))

lemma binDepth : (2 : ℝ) ^ X.B.binDepth ≤ 2 * X.fee :=
  (pow_ceil_le (X.k.hi_pos _).le X.n).trans (mul_comm _ _).le

lemma gridDepth : (2 : ℝ) ^ X.g.depth ≤ 2 * X.R X.k.grid :=
  (pow_ceil_le (X.k.hi_pos _).le X.n).trans (mul_comm _ _).le

omit h in
lemma bit_card (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n :=
  (Fintype.card_congr (show BitVec n ≃ Fin (2 ^ n) from
    ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩)).trans (Fintype.card_fin _)

lemma cell_count (g : Grid D.d) (dep : g.depth = X.g.depth)
    (hs : ∀ i, g.side i ≤ X.cap) :
    (Fintype.card g.Idx : ℝ) ≤ X.R (20 * X.k.grid) := by
  have pt (i) : (2 : ℝ) ^ g.width i ≤ X.R (2 * X.k.grid) := by
    have s := hs i
    rw [Grid.side, Grid.mesh, dep, mul_one_div, div_le_iff₀ (by positivity)] at s
    exact s.trans (by pay h [h.cap_le, h.gridDepth])
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [bit_card, Nat.cast_pow, Nat.cast_ofNat]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => pt i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ]
  exact (pow_le_pow_right₀ (by pay h) (axes D)).trans (by pay h)

lemma public_cells : (Fintype.card X.g.Idx : ℝ) ≤ X.R (20 * X.k.grid) :=
  h.cell_count X.g rfl (CJ.side_le h.valid)

lemma probes : (Fintype.card X.ProbeIndex : ℝ) ≤ X.R (30 * X.k.grid) := by
  have pad := h.cell_count X.B.padded rfl (fun i => (X.B.padded_side i).le)
  have ax : (Fintype.card (Axis D.d) : ℝ) ≤ 6 := by exact_mod_cast axes D
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  push_cast
  pay h [ax, pad, h.count_le]

end Good

/-! ## Integration -/

section
variable (X : Desk D)

/-- Base measure in chart flux. -/
abbrev ν (e : ℝ) (j : Biv D.d) :=
  (D.baseFlux X.lam (some j)).withDensity (fun b => ofReal (X.S e b ^ D.d))

def clean (e : ℝ) : Set D.Base :=
  {b | b ∈ X.core e ∧
    ∀ a : Fin X.count, Away X.B.binDepth X.bin (X.O e a b)}

def omitted (e : ℝ) := X.cylinder e \ X.success e

lemma core_wide {e} : X.core e ⊆ X.wide e :=
  X.core_pad.trans X.pad_wide

lemma measurable_core (e) : MeasurableSet (X.core e) :=
  Metric.isOpen_thickening.measurableSet

abbrev obsLoss := X.R (-0.5 * X.k.hi 6500)
abbrev offsetLoss := X.R (-0.5 * X.k.hi 7500)

end

namespace Good

variable {X : Desk D} [X.k.Strong] (h : X.Good)
include h

lemma omitted_measurable (e) : MeasurableSet (X.omitted e) :=
  ((X.measurable_core e).prod X.g.measurableSet_box).diff (h.success_open e).measurableSet

lemma clean_open (e) : IsOpen (X.clean e) := by
  refine isOpen_iff_mem_nhds.mpr fun b hb => ?_
  have ev : ∀ᶠ y in 𝓝 b, ∀ a : Fin X.count, Away X.B.binDepth X.bin (X.O e a y) :=
    eventually_all.mpr fun a =>
      (h.O_cont (X.core_wide hb.1) a.isLt).eventually
        ((Away.isOpen _ _).mem_nhds (hb.2 a))
  exact (X.at_core hb.1).and ev

variable (v : X.VolumeOK)
include v

lemma ν_le {e} (j) {t} (ht : MeasurableSet t) (sub : t ⊆ X.core e) :
    X.ν e j t ≤ ofReal X.fee * X.μ j t := by
  rw [ν, withDensity_apply _ ht]
  have pt b (hb : b ∈ t) : ofReal (X.S e b ^ D.d) ≤ ofReal (X.L ^ D.d) := by
    have w := X.core_wide (sub hb)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (h.S_pos w).le
      (le_trans (le_abs_self _) (h.ord w).weight) _)
  refine (setLIntegral_mono measurable_const pt).trans ?_
  rw [setLIntegral_const, Dim.baseFlux, Measure.smul_apply, smul_eq_mul,
    ← mul_assoc, lam, inv_inv, ← ENNReal.ofReal_mul (by rates_pos), mul_comm (X.L ^ D.d)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal v.weight) _

lemma ν_core (e j) :
    X.ν e j (X.core e) ≤ ofReal (X.fee * X.fee) :=
  (h.ν_le v j (X.measurable_core e) Subset.rfl).trans (small_mul (by rates_pos)
    ((measure_mono (fun _ hb => h.J_control (X.core_wide hb))).trans (v.total j)))

/-! ### Loss to observation bins -/

lemma obs_loss (e j) :
    X.μ j (X.core e \ X.clean e) ≤ ofReal X.obsLoss := by
  let s := strip X.B.binDepth X.bin X.L
  let t (a : Fin X.count) :=
    {x | FiberControl (fun b => (X.J b, X.O e a b)) x X.limit} ∩ (X.O e a) ⁻¹' s
  have cover b (hb : b ∈ X.core e \ X.clean e) : ∃ a, b ∈ t a := by
    have w := X.core_wide hb.1
    have bad : ¬ ∀ a : Fin X.count, Away X.B.binDepth X.bin (X.O e a b) :=
      fun ha => hb.2 ⟨hb.1, ha⟩
    obtain ⟨a, ha⟩ := not_forall.mp bad
    exact ⟨a, h.O_control w a.isLt,
      ((h.O_bound w a.isLt).norm_le (by rates_pos)).trans h.pow.one_lt.le, ha⟩
  have piece (a) :=
    (v.base (X.O e (a : Fin X.count)) j s).trans (small_mul (by rates_pos)
      (strip_le _ h.pow.one_lt.le (by rates_pos) (by pay h)))
  refine (small_cover cover piece).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_fin]
  pay h [h.binDepth, h.count_le]

/-! ### Remaining loss in offsets at each fixed clean base -/

lemma offset_loss {e b} (hb : b ∈ X.clean e) :
    volume (Prod.mk b ⁻¹' X.omitted e) ≤ ofReal X.offsetLoss := by
  have w := X.core_wide hb.1
  let s := strip X.g.depth X.digit X.L
  let g := X.probe e b
  let t (i) := {y | FiberControl (g i) y X.limit} ∩ (g i) ⁻¹' s
  let u (p : X.g.Idx × X.ProbeIndex) :=
    (fun z => z - X.g.center p.1) ⁻¹' t p.2

  have cover : ∀ z ∈ Prod.mk b ⁻¹' X.omitted e, ∃ p, z ∈ u p := by
    intro z hz
    have o := X.g.offset_mem h.valid hz.1.2
    have bad : ¬ ∀ i, Away X.g.depth X.digit (g i (X.g.offset z)) :=
      fun hp => hz.2 ⟨hz.1, margins_of_probe o hb.2 hp⟩
    obtain ⟨i, hi⟩ := not_forall.mp bad
    exact ⟨(X.g.index z, i), h.probe_control w i o,
      (h.probe_bound w i o).norm_le (by rates_pos), hi⟩

  have translate p : volume (u p) ≤ volume (t p.2) := by
    simp only [u, sub_eq_add_neg, measure_preimage_add_right, le_refl]
  have piece p := ((translate p).trans (v.offset (g p.2) s)).trans (small_mul (by rates_pos)
    (strip_le _ h.pow.one_lt.le (by rates_pos) (by pay h)))
  refine (small_cover cover piece).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Fintype.card_prod, Nat.cast_mul]
  pay h [h.public_cells, h.probes, h.gridDepth]

/-! ### Assembly -/

lemma lossOK : X.LossOK := by
  intro e j
  change ((X.ν e j).prod volume) (X.omitted e) ≤ _
  rw [Measure.prod_apply (h.omitted_measurable e)]
  let bad := X.core e \ X.clean e
  have m := X.measurable_core e
  have m' : MeasurableSet bad := m.diff (h.clean_open e).measurableSet
  have pt (b : D.Base) : volume (Prod.mk b ⁻¹' X.omitted e) ≤
      (X.core e).indicator (fun _ => ofReal X.offsetLoss) b +
      bad.indicator (fun _ => ofReal X.L) b := by
    by_cases hb : b ∈ X.core e
    · by_cases hc : b ∈ X.clean e
      · rw [indicator_of_mem hb]
        exact (h.offset_loss v hc).trans le_self_add
      · rw [indicator_of_mem (show b ∈ bad from ⟨hb, hc⟩)]
        exact (measure_mono (fun _ hz => hz.1.2)).trans (h.box_volume.trans le_add_self)
    · have : Prod.mk b ⁻¹' X.omitted e ⊆ ∅ := fun _ hz => (hb hz.1.1).elim
      exact (measure_mono this).trans (by rw [measure_empty]; exact zero_le)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator m), lintegral_indicator m,
    lintegral_indicator m', setLIntegral_const, setLIntegral_const]

  have cleanTerm := small_mul (show 0 ≤ X.offsetLoss by rates_pos) (h.ν_core v e j)
  have badTerm := small_mul X.L_pos.le ((h.ν_le v j m' sdiff_subset).trans
    (small_mul (by rates_pos) (h.obs_loss v e j)))
  refine (add_le_add cleanTerm badTerm).trans ?_
  rw [← ENNReal.ofReal_add (by rates_pos) (by rates_pos)]
  exact ENNReal.ofReal_le_ofReal (by pay h)

end Good

public theorem eventually_lossOK (D : Dim) : ∀ᶠ k in hierarchy,
    ∀ X : Desk D, X.k = k → X.Good → X.LossOK := by
  filter_upwards [Knobs.eventually_strong, eventually_volumeOK D] with k hk hv X he h
  subst k
  exact h.lossOK (hv X rfl h)

end OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk
