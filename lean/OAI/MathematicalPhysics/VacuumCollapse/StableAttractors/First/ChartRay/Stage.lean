module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay.ChartPhase

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.RaySizes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Weight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Ray estimate transfer via time change

Moving along a cylinder ray, integrate `pace` (from `ChartPhase`) to
measure time in the punctured chart. We prove that outgoing punctured
segments are realized this way and relate derivatives of the flow maps
using covariance on open sets about the segment.

Results used in `ChartRay`: `pays_frequency`, `pays_width`. Exponential
growth bounds for frequency and differential transfer (with the same
rate!) to corresponding bounds by powers of radial growth in the
punctured chart. For the differential we assume a positive
rate; this allows us to absorb a correction from the change of clocks
(`turn_step`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay.Stage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open Red Cyl Ray Real
open Set _root_.Filter Topology
open scoped Accelerate FastAdditive

variable (A : Stage) {z : Port}

/-! ### Completeness

In the punctured chart the metric has echo symmetry inherited
from the cylinders. Hence it is `Wild` (get uniform bounds on
a single annulus), so we can use ray completeness and the flow API
from `Reduction.Scales`. -/

private theorem pull_scale (a : ℝ) (g M : Mat 4) :
    g.pull (a • M) = (a * a) • g.pull M := by
  simp only [Mat.pull, Mat.tp_smul, Mat.smul_mm, Mat.mm_smul, smul_smul]

private theorem echoed (n : ℤ) (y : X 4) : A.g (exp (n * A.L) • y) = A.g y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  obtain ⟨s, x, hx, rfl⟩ := pun_cover hy
  have e := (ell_good 1 _).phys_echo ((A.per s).int_mul n).neg x
  rw [phys_toPair, pullMetric, pullMetric, jac_pun_echo, pun_echo, neg_neg,
    pull_scale, ← exp_add,
    show -2 * 1 * (-(n * A.L)) = n * A.L + n * A.L by ring] at e
  exact Mat.pull_injective (pun_det s (tube_subset_chart hx))
    (smul_right_injective _ (exp_pos _).ne' e)

private theorem wild : Wild A.g := by
  have ht : ∀ x, x ≠ 0 → TemporalAt 2 A.g x := fun _ => temporal_of_good A.good
  let b (x : X 4) := max (temporalSize (A.g x)) (len x * ‖fderiv ℝ A.g x‖)
  have echo (n : ℤ) (x : X 4) : b (exp (n * A.L) • x) = b x := by
    have d := fderiv_comp_smul (f := A.g) (x := x) (exp (n * A.L))
    rw [funext (A.echoed n)] at d
    unfold b; rw [A.echoed, len_smul, d, norm_smul, Real.norm_eq_abs]
    congr 1; ring
  let S := Metric.closedBall (0 : X 4) (exp A.L) ∩ {x : X 4 | 1 ≤ ‖x‖}
  have hs : IsCompact S := (isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const continuous_norm)
  have c : ContinuousOn b S := by
    intro x hx
    have t := ht x (norm_pos_iff.mp (zero_lt_one.trans_le hx.2))
    apply ContinuousAt.continuousWithinAt
    exact (t.temporal.temporalSize_cont.comp t.smooth.continuousAt).max
      (continuous_len.continuousAt.mul (t.smooth.continuousAt_fderiv (by decide)).norm)
  obtain ⟨K, hK⟩ := (hs.image_of_continuousOn c).bddAbove
  refine ⟨ht, K, fun x hx => max_le_iff.mp (show b x ≤ K from ?_)⟩
  obtain ⟨n, ⟨hl, hu⟩, _⟩ := existsUnique_add_zsmul_mem_Ico A.pos (log ‖x‖) 0
  rw [zero_add] at hu
  rw [zsmul_eq_mul] at hl hu
  have r : ‖exp (n * A.L) • x‖ = exp (log ‖x‖ + n * A.L) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_add,
      exp_log (norm_pos_iff.mpr hx), mul_comm]
  rw [← echo n]
  apply hK
  apply mem_image_of_mem
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right, r]
    exact exp_le_exp.mpr hu.le
  · rw [mem_ofPred, r]
    exact one_le_exp_iff.mpr hl

open _root_.Function
variable {y : RayPt} {s t : ℝ}

/-! ### Machinery in the punctured chart -/

private theorem full_diff (hy : y ∈ rays) (t : ℝ) :
    DifferentiableAt ℝ (uncurry (rayFlow A.g)) (t, y) :=
  (A.wild.flow_cAt_one hy t).diff1

theorem flow_reg (hy : y ∈ rays) (t : ℝ) :
    DifferentiableAt ℝ (rayFlow A.g t) y :=
  (A.full_diff hy t).comp y ((differentiableAt_const t).prodMk differentiableAt_id)

-- Following a ray to a fixed target, we get an invariant.

private theorem null_der (hy : y ∈ rays) (t c : ℝ) :
    fderiv ℝ (uncurry (rayFlow A.g)) (t, y) (-c, c • rayField A.g y) = 0 := by
  have dy := A.wild.deriv hy 0
  rw [A.wild.zero hy] at dy
  let p := fun u => (t - u, rayFlow A.g u y)
  have zp : p 0 = (t, y) := Prod.ext (sub_zero _) (A.wild.zero hy)
  have dp : HasDerivAt p (-1, rayField A.g y) 0 :=
    ((hasDerivAt_id' _).const_sub t).prodMk dy
  have e : HasDerivAt (uncurry (rayFlow A.g) ∘ p) 0 0 := by
    refine (hasDerivAt_const _ (rayFlow A.g t y)).congr_of_eventuallyEq (.of_forall ?_)
    intro u
    exact (A.wild.add hy u (t - u)).symm.trans (by rw [add_sub_cancel])
  rw [show (-c, c • rayField A.g y) = c • ((-1 : ℝ), rayField A.g y)
      from Prod.ext (mul_neg_one _).symm rfl, map_smul,
    ((A.full_diff hy t).along_path dp zp).unique e, smul_zero]

private theorem deriv_full (hy : y ∈ rays) (t c : ℝ) (v : RayPt) :
    fderiv ℝ (uncurry (rayFlow A.g)) (t, y) (c, v) =
      c • rayField A.g (rayFlow A.g t y) + fderiv ℝ (rayFlow A.g t) y v := by
  have d := A.full_diff hy t
  have e := d.along_left.unique (A.wild.deriv hy t)
  have q := (hasDerivAt_const 0 t).prodMk (hasDerivAt_affine y v _)
  rw [show (c, v) = c • ((1 : ℝ), (0 : RayPt)) + (0, v) by simp,
    map_add, map_smul, e]
  congr 1
  exact (d.along_path q (by simp)).unique ((A.flow_reg hy t).along_line v)

theorem flow_rev (hy : y ∈ rays) (t : ℝ) :
    rayFlow A.g (-t) (rayFlow A.g t y) = y := by
  rw [← A.wild.add hy, add_neg_cancel, A.wild.zero hy]

theorem flow_d_rev (hy : y ∈ rays) (t : ℝ) (v : RayPt) :
    fderiv ℝ (rayFlow A.g (-t)) (rayFlow A.g t y) (fderiv ℝ (rayFlow A.g t) y v) = v := by
  have e : rayFlow A.g (-t) ∘ rayFlow A.g t =ᶠ[𝓝 y] id := by
    filter_upwards [continuousAt_fst.eventually_ne hy.1, continuousAt_snd.eventually_ne hy.2]
      with z a b
    exact A.flow_rev ⟨a, b⟩ t
  exact tangent_left (A.flow_reg hy t) (A.flow_reg (A.wild.flows hy t).2 _) e v

private theorem flow_inj (hy : y ∈ rays) :
    Injective (fun t => rayFlow A.g t y) := by
  have h : StrictMono (fun t => (rayFlow A.g t y).1 0) := by
    apply strictMono_of_deriv_pos
    intro t
    let p : RayPt →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (.fst ..)
    have d := p.hasFDerivAt.comp_hasDerivAt _ (A.wild.deriv hy t)
    change 0 < deriv (p ∘ fun t => rayFlow A.g t y) t
    rw [d.deriv]
    change 0 < len _ * 1
    exact mul_pos (len_pos.mpr (A.wild.flows hy t).2.1) zero_lt_one
  exact fun _ _ e => h.injective (congrArg (fun z : RayPt => z.1 0) e)

/-! ### Cylinder segments -/

/-- Cylinder phase evolution, with duration as parameter. -/
def run (t : ℝ) (z : Port) : Port :=
  (z.1 + t, flow A.G 0 z.1 (z.1 + t) z.2)

def Path (U : Set (X 4)) (t : ℝ) (z : Port) :=
  Segment A.G z.1 (z.1 + t) z.2 U

/-- Cylinder segment in the closed tube. -/
abbrev Clip := A.Path (tube 1)

variable {U : Set (X 4)}

theorem run_zero (z : Port) : A.run 0 z = z := by rw [run, add_zero, flow_self]

theorem run_der (h : A.Path U t z) :
    HasDerivAt (fun u => A.run u z) (A.field (A.run t z)) t := by
  have d := (hasDerivAt_id' t).const_add z.1
  have d' := h.flows.hasDerivAt.scomp t d
  rw [one_smul] at d'
  exact d.prodMk d'

/-- Reparametrize to both times: start and end. -/
def times (t : ℝ) (z : Port) := (z.1, z.1 + t, z.2)

private theorem times_reg (t : ℝ) (z : Port) : CAt 1 (uncurry times) (t, z) :=
  contDiffAt_id.snd.fst.prodMk
    ((contDiffAt_id.snd.fst.add contDiffAt_id.fst).prodMk contDiffAt_id.snd.snd)

theorem run_reg (h : A.Path U t z) : CAt 1 (uncurry A.run) (t, z) := by
  have d := times_reg t z
  exact d.snd.fst.prodMk (h.flows.reg.chain (f := uncurry times) d)

theorem run_diff (h : A.Path U t z) : DifferentiableAt ℝ (A.run t) z :=
  (A.run_reg h).diff1.comp z ((differentiableAt_const t).prodMk differentiableAt_id)

namespace Path

variable {A}

theorem short (h : A.Path U t z) (hs : s ∈ uIcc 0 t) : A.Path U s z := by
  apply Segment.mono h
  change s ∈ (z.1 + ·) ⁻¹' (uIcc z.1 (z.1 + t))
  rwa [preimage_const_add_uIcc, sub_self, add_sub_cancel_left]

theorem valid0 (h : A.Path A.region t z) : A.valid z :=
  ⟨Segment.start h, h.flows.start.snd_ne⟩

theorem valid1 (h : A.Path A.region t z) : A.valid (A.run t z) :=
  ⟨Segment.mem h, h.flows.good.snd_ne⟩

theorem nearby (h : A.Path A.region t z) (v : Port) :
    ∀ᶠ s in 𝓝 (0 : ℝ), A.Path A.region t (z + s • v) := by
  have c : ContinuousAt (times t) z :=
    (times_reg t z).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have l := (hasDerivAt_affine z v 0).continuousAt
  rw [ContinuousAt, zero_smul, add_zero] at l
  exact l.eventually (c.eventually (Segment.eventually h A.open_region))

theorem wider (h : A.Clip t z) : A.Path A.region t z :=
  Segment.subset h A.tube_in

theorem start_band (h : A.Clip t z) : z ∈ band := ⟨Segment.start h, h.wider.valid0.2⟩

theorem end_band (h : A.Clip t z) : A.run t z ∈ band :=
  ⟨Segment.mem h, h.wider.valid1.2⟩

theorem reverse (h : A.Path U t z) : A.Path U (-t) (A.run t z) := by
  unfold Path run
  simp only [add_neg_cancel_right]
  exact Segment.symm h

end Path

theorem run_rev (h : A.Path U t z) : A.run (-t) (A.run t z) = z := by
  unfold run
  simp only [add_neg_cancel_right, h.flows.flow_symm]

/-! ### Time change -/

/-- Speed in punctured-space clock after cylinder duration `t`.
(Not to be confused with `Ray.tick` for the affine ray parameter.) -/
def tick (t : ℝ) (z : Port) := A.pace (A.run t z)

/-- Duration in punctured-space clock. -/
def elapsed (t : ℝ) (z : Port) := ∫ u in (0 : ℝ)..t, A.tick u z

theorem elapsed_zero (z : Port) : A.elapsed 0 z = 0 :=
  intervalIntegral.integral_same

private theorem tick_reg (h : A.Path A.region t z) : CAt 1 (uncurry A.tick) (t, z) :=
  (A.pace_reg h.valid1).chain (f := uncurry A.run) (A.run_reg h)

private theorem tick_joint (h : A.Path A.region t z) :
    ∀ s ∈ uIcc 0 t, Joint 1 A.tick s z :=
  fun _ hs => joint_of_contDiffAt (A.tick_reg (h.short hs))

theorem elapsed_der (h : A.Path A.region t z) :
    HasDerivAt (fun s => A.elapsed s z) (A.tick t z) t :=
  integral_hasDerivAt (f := fun s => A.tick s z) fun _ hs =>
    (A.tick_reg (h.short hs)).chain (f := fun s => (s, z))
      (contDiffAt_id.prodMk contDiffAt_const)

/-- Flows agree modulo time change. -/
theorem orbit (h : A.Path A.region t z) :
    rayFlow A.g (A.elapsed t z) (A.shift z) = A.shift (A.run t z) := by
  -- Flow to the common final time; the result is constant.
  let p (s : ℝ) := (A.elapsed t z - A.elapsed s z, A.shift (A.run s z))
  let f := uncurry (rayFlow A.g) ∘ p
  have df : ∀ s ∈ uIcc 0 t, HasDerivAt f 0 s := by
    intro s hs
    have g := h.short hs
    have dy := (A.shift_reg g.valid1).diff1.along_path (A.run_der g) rfl
    rw [A.d_shift g.valid1] at dy
    have dp : HasDerivAt p (-A.tick s z, A.tick s z • rayField A.g (p s).2) s :=
      ((A.elapsed_der g).const_sub _).prodMk dy
    have hz : (p s).2 ∈ rays := A.shift_rays g.valid1
    have d := (A.full_diff hz (p s).1).along_path dp rfl
    rw [A.null_der hz] at d
    exact d
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ => 0)
    df intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, f, Function.comp_apply, p,
    sub_self, elapsed_zero, sub_zero, run_zero, uncurry_apply_pair,
    A.wild.zero (A.shift_rays h.valid1)] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem elapsed_rev (h : A.Path A.region t z) :
    A.elapsed (-t) (A.run t z) = -A.elapsed t z := by
  apply A.flow_inj (A.shift_rays h.valid1)
  dsimp only
  rw [A.orbit h.reverse, A.run_rev h, ← A.orbit h, A.flow_rev (A.shift_rays h.valid0)]

/-- Differentiate the time change. Sole correction to
the conjugated derivative: variation of elapsed time. -/
theorem orbit_der (h : A.Path A.region t z) (v : Port) :
    fderiv ℝ (rayFlow A.g (A.elapsed t z)) (A.shift z) (fderiv ℝ A.shift z v) =
      fderiv ℝ A.shift (A.run t z) (fderiv ℝ (A.run t) z v) -
        fderiv ℝ (A.elapsed t) z v • rayField A.g (A.shift (A.run t z)) := by
  have ct : CAt 1 (A.elapsed t) z := contDiffAt_intervalIntegral (A.tick_joint h)
  have hz := A.shift_rays h.valid0
  have dl := (A.full_diff hz (A.elapsed t z)).along_path
    ((ct.diff1.along_line v).prodMk ((A.shift_reg h.valid0).diff1.along_line v)) (by simp)
  have dr := (A.shift_reg h.valid1).diff1.along_path ((A.run_diff h).along_line v) (by simp)
  rw [A.deriv_full hz, A.orbit h] at dl
  rw [eq_sub_iff_add_eq']
  refine dl.unique (dr.congr_of_eventuallyEq ?_)
  exact (h.nearby v).mono fun _ hw => A.orbit hw

/-! ### Realizing outgoing steps -/

private theorem one_price : ∃ K > (0 : ℝ), ∀ z ∈ band, A.Prices K z :=
  ((eventually_gt_atTop (0 : ℝ)).and A.prices).exists

theorem outgoing (hz : z ∈ band) (ht : 0 ≤ A.s.sign * t) : A.Clip t z :=
  (A.good.side A.s).segment le_rfl hz.2 hz.1 (by rw [add_sub_cancel_left]; exact ht)

/-- An outgoing step in the punctured chart is realized by an
outgoing step in the cylinder. Indeed, on this half-line we can go
forever, and the pace has a uniform positive lower bound. -/
theorem realize (hy : y ∈ rays) (he : y.1 ∈ pun A.s '' tube 1) (hs : 0 ≤ A.s.sign * s) :
    ∃ z t, A.Clip t z ∧ 0 ≤ A.s.sign * t ∧ A.shift z = y ∧ A.elapsed t z = s := by
  obtain ⟨z, hz, rfl⟩ := A.onto hy he
  obtain ⟨K, k, hk⟩ := A.one_price
  let f u := A.s.sign * A.elapsed (A.s.sign * u) z
  have f0 : f 0 = 0 := by simp [f, elapsed_zero]
  have p {u : ℝ} (hu : 0 ≤ u) : 0 ≤ A.s.sign * (A.s.sign * u) := by rwa [A.s.sign_cancel]
  have d {u : ℝ} (hu : 0 ≤ u) : HasDerivAt f (A.tick (A.s.sign * u) z) u := by
    have d := ((A.elapsed_der (A.outgoing hz (p hu)).wider).comp u
      ((hasDerivAt_id' u).const_mul A.s.sign)).const_mul A.s.sign
    rw [mul_one, mul_comm (A.tick _ _), A.s.sign_cancel] at d
    exact d
  have d' : DifferentiableOn ℝ f (Ici 0) :=
    fun _ hu => (d hu).differentiableAt.differentiableWithinAt
  have c := d'.continuousOn
  have m (u : ℝ) (hu : u ∈ Ici 0) : K⁻¹ ≤ deriv f u := by
    rw [(d hu).deriv, inv_eq_one_div, div_le_iff₀' k]
    exact (hk _ (A.outgoing hz (p hu)).end_band).pace
  have hb := mul_nonneg k.le hs
  have h := (convex_Ici _).mul_sub_le_image_sub_of_le_deriv c (d'.mono interior_subset)
    (fun u hu => m u (interior_subset hu)) _ (mem_Ici.mpr le_rfl) _ hb hb
  rw [sub_zero, inv_mul_cancel_left₀ k.ne', f0, sub_zero] at h
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hb (c.mono (fun _ h => h.1))
    (show A.s.sign * s ∈ _ from ⟨f0.trans_le hs, h⟩)
  exact ⟨z, _, A.outgoing hz (p hu.1), p hu.1, rfl, mul_left_cancel₀ A.s.sign_ne e⟩

/-! ### Transferring growth estimates -/

/-- Differential of the punctured-space flow for the step corresponding
to a cylinder step. (Differentiated at fixed punctured-space time.) -/
def turn (t : ℝ) (z : Port) := fderiv ℝ (rayFlow A.g (A.elapsed t z)) (A.shift z)

private theorem turn_rev (h : A.Clip t z) (v : RayPt) :
    A.turn (-t) (A.run t z) (A.turn t z v) = v := by
  rw [turn, A.elapsed_rev h.wider, ← A.orbit h.wider]
  exact A.flow_d_rev (A.shift_rays h.wider.valid0) _ _

variable {K r : ℝ}

-- The exponential can be paid out of radial growth on outgoing steps.

private theorem via_radius {C : ℝ} (c : 0 < C) (hr : 0 ≤ r) :
    ∀ᶠ K : ℝ in atTop, ∀ {t z}, A.Clip t z → 0 ≤ A.s.sign * t →
      C * exp (r * |t|) ≤
        K * (len (A.shift (A.run t z)).1 / len (A.shift z).1) ^ r := by
  obtain ⟨L, hl, p⟩ := A.one_price
  refine (eventually_ge_atTop (C * (L * L) ^ r)).mono fun K k {t z} h ht => ?_
  let a := len (A.shift z).1
  let b := len (A.shift (A.run t z)).1
  have ha : 0 < a := len_pos.mpr (A.shift_rays h.wider.valid0).1
  have hb : 0 < b := len_pos.mpr (A.shift_rays h.wider.valid1).1
  have h0 : exp |t| ≤ L * L * (b / a) := by
    rw [← mul_div_assoc, le_div_iff₀ ha]
    calc
      _ ≤ exp |t| * (L * A.unitScale z) :=
        mul_le_mul_of_nonneg_left (p _ h.start_band).size₁ (exp_pos _).le
      _ = L * A.unitScale (A.run t z) := by
        change _ = L * exp (A.s.sign * (z.1 + t))
        rw [mul_add, Side.sign_mul_of_nonneg ht, exp_add, unitScale]; ring
      _ ≤ _ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (p _ h.end_band).size₂ hl.le
  rw [mul_comm r, exp_mul]
  have n := div_nonneg hb.le ha.le
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (exp_pos _).le h0 hr) c.le).trans ?_
  rw [mul_rpow (mul_nonneg hl.le hl.le) n, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (rpow_nonneg n _)

/-- Punctured-space outgoing growth bound on this patch. Compare
the `fee` (frequency, width) both ways, according to a power of
the radius growth. -/
def Pays (r K : ℝ) (fee : RayPt → RayPt → ℝ) :=
  ∀ y ∈ rays, y.1 ∈ pun A.s '' tube 1 → ∀ t, 0 ≤ A.s.sign * t → ∀ v,
    let Y := rayFlow A.g t y
    let V := fderiv ℝ (rayFlow A.g t) y v
    let M := K * (len Y.1 / len y.1) ^ r
    fee Y V ≤ M * fee y v ∧ fee y v ≤ M * fee Y V

-- Make one-sided comparisons for all clips; use reversal
-- to get both. Only apply the radial bound in the outgoing direction.

private theorem transfer {fee : RayPt → RayPt → ℝ}
    (nn : ∀ y v, 0 ≤ fee y v)
    (hr : 0 ≤ r)
    (g : ∃ C > (0 : ℝ), ∀ {t z}, A.Clip t z → ∀ v,
      fee (A.shift (A.run t z)) (A.turn t z v) ≤
        C * exp (r * |t|) * fee (A.shift z) v) :
    ∀ᶠ K : ℝ in atTop, A.Pays r K fee := by
  obtain ⟨C, c, g⟩ := g
  refine (A.via_radius c hr).mono fun K k y hy he s hs v => ?_
  obtain ⟨z, t, h, ht, rfl, rfl⟩ := A.realize hy he hs
  dsimp only
  rw [A.orbit h.wider]
  constructor
  · exact (g h v).trans (mul_le_mul_of_nonneg_right (k h ht) (nn ..))
  · have q := g h.reverse (A.turn t z v)
    rw [A.run_rev h, A.turn_rev h, abs_neg] at q
    exact q.trans (mul_le_mul_of_nonneg_right (k h ht) (nn ..))

/-! ### Frequency -/

def factor (t : ℝ) (z : Port) := Ray.factor A.G z.1 (z.1 + t) z.2

/-- Exponential bound on cylinder frequency growth (all segments,
both directions). -/
def Gain (r : ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ {t z}, A.Clip t z → A.factor t z ≤ C * exp (r * |t|)

open Red.RaySizes

/-- Transfer a bound on frequency growth. -/
theorem pays_frequency (hr : 0 ≤ r) (g : A.Gain r) :
    ∀ᶠ K : ℝ in atTop, A.Pays r K (fun y _ => rayFreq y) := by
  apply A.transfer (fun _ _ => rayFreq_nonneg _) hr
  obtain ⟨L, hl, hp⟩ := A.one_price
  obtain ⟨B, hb, g⟩ := g
  refine ⟨L * B * L, by positivity, fun {t z} h _ => ?_⟩
  have q := (div_le_iff₀ (len_pos.mpr h.start_band.2)).mp (g h)
  have q' := q.trans (mul_le_mul_of_nonneg_left (hp _ h.start_band).freq₂ (by positivity))
  refine (hp _ h.end_band).freq₁.trans ((mul_le_mul_of_nonneg_left q' hl.le).trans_eq ?_)
  ring

/-! ### Differential -/

/-- Exponential bound on cylinder tangent growth. -/
def Stretch (r : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ {t z}, A.Clip t z → ∀ v,
    breadth (A.run t z) (fderiv ℝ (A.run t) z v) ≤ C * exp (r * |t|) * breadth z v

private theorem field_width (hz : z ∈ band) (p : A.Prices K z) :
    width (A.shift z) (rayField A.g (A.shift z)) ≤ K := by
  have pos := A.pace_pos (A.ok hz)
  have h := p.field
  rwa [shiftWidth, A.d_shift (A.ok hz), width_smul, abs_of_pos pos,
    mul_comm K, mul_le_mul_iff_right₀ pos] at h

open MeasureTheory in
private theorem integral_bound {f : ℝ → ℝ} {d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (h : ∀ s ∈ uIcc 0 t, ‖f s‖ ≤ d * exp (r * |s|)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ d * (r⁻¹ * exp (r * |t|)) := by
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc, uIoc,
    ← integral_Icc_eq_integral_Ioc]
  have c : Continuous (fun s => d * exp (r * |s|)) := by fun_prop
  refine (norm_integral_le_of_norm_le (c.continuousOn.integrableOn_compact isCompact_uIcc)
    ((ae_restrict_mem measurableSet_uIcc).mono h)).trans ?_
  have e := Wave.Weight.integral_exp_abs r 0 t
  simp only [sub_zero] at e
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [le_inv_mul_iff₀ hr, e]
  exact sub_le_self _ zero_le_one

-- Cost of transferring a single tangent, given a growth envelope.

private theorem turn_step (hr : 0 < r) (k : 0 < K) (p : ∀ z ∈ band, A.Prices K z)
    (h : A.Clip t z) (v : Port) {B : ℝ} (b : 0 ≤ B)
    (g : ∀ s ∈ uIcc 0 t, breadth (A.run s z) (fderiv ℝ (A.run s) z v) ≤ B * exp (r * |s|)) :
    width (A.shift (A.run t z)) (A.turn t z (fderiv ℝ A.shift z v)) ≤
      (K * B) * (1 + K * r⁻¹) * exp (r * |t|) := by
  -- First, bound variation of elapsed time. Differentiating the
  -- integral and estimating the integrand using the same envelope.
  have clock : |fderiv ℝ (A.elapsed t) z v| ≤ (K * B) * (r⁻¹ * exp (r * |t|)) := by
    unfold elapsed
    rw [fderiv_intervalIntegral_apply (A.tick_joint h.wider), ← Real.norm_eq_abs]
    apply integral_bound hr (mul_nonneg k.le b)
    intro s u
    rw [mul_assoc]
    have h' := h.short u
    change ‖fderiv ℝ (A.pace ∘ A.run s) z v‖ ≤ _
    rw [fderiv_comp _ (A.pace_reg h'.wider.valid1).diff1 (A.run_diff h'),
      ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
    exact ((p _ h'.end_band).paceDer _).trans (mul_le_mul_of_nonneg_left (g s u) k.le)
  -- Correct for the change of clocks.
  have endPrice := p _ h.end_band
  rw [turn, A.orbit_der h.wider]
  refine (width_sub ..).trans ?_
  rw [width_smul]
  have small := mul_le_mul clock (A.field_width h.end_band endPrice)
    (width_nonneg ..) ((abs_nonneg _).trans clock)
  refine (add_le_add ((endPrice.width₁ _).trans
    (mul_le_mul_of_nonneg_left (g t right_mem_uIcc) k.le)) small).trans_eq ?_
  ring

/-- Transfer a bound on tangent growth (no loss if the rate is positive). -/
theorem pays_width (hr : 0 < r) (g : A.Stretch r) :
    ∀ᶠ K : ℝ in atTop, A.Pays r K width := by
  apply A.transfer width_nonneg hr.le
  obtain ⟨K, k, p⟩ := A.one_price
  obtain ⟨L, hl, g⟩ := g
  refine ⟨K * (L * K) * (1 + K * r⁻¹), by positivity, fun {t z} h v => ?_⟩
  obtain ⟨w, rfl⟩ := (A.shift_bij h.wider.valid0).surjective v
  have c := (p _ h.start_band).width₂ w
  have b : 0 ≤ L * (K * A.shiftWidth z w) :=
    mul_nonneg hl.le ((norm_nonneg _).trans c)
  refine (A.turn_step hr k p h w b (fun s hs => (g (h.short hs) w).trans ?_)).trans_eq ?_
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c hl.le) (exp_pos _).le
  · rw [shiftWidth]
    ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay.Stage
