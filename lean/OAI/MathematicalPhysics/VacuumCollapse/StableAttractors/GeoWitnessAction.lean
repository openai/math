module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ChartPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

-- internal

/-!
# Scalar witness under changes of chart and scale

Chart and scale weights and their infinitesimal action. In particular:
`linWit_lie`, the readings respond to the Lie derivative by the Jacobian
times the vector field. Crucial when the Jacobian has full rank
(e.g. `HasWit.killing`). Also flat conformal calculation `linWit_flat`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Extensions
open scoped Est
variable {g : X 4 → Mat 4} {x : X 4} {F : X 4 → X 4} {c : ℝ}
open _root_.Filter Topology
open scoped Accelerate FastAdditive

/-! ## Homogeneity -/

-- begin internal

/-- Individual reading, allowing arbitrary iterate index (for inductions). -/
def readout (b : Bool) (k : ℕ) (g : X 4 → Mat 4) :=
  (box g)^[k] (if b then kretsch g else scal g)

theorem readout_succ (b : Bool) (k : ℕ) (g : X 4 → Mat 4) :
    readout b (k+1) g = box g (readout b k g) :=
  Function.iterate_succ_apply' ..

-- end internal

public theorem witScalars_smul (b : Bool) (hc : c ≠ 0) (g : X 4 → Mat 4)
    (x : X 4) (a : Fin 5) :
    witScalars b (c • g) x a = c⁻¹ ^ witPower b a * witScalars b g x a := /-impl-/ by
  have h (k : ℕ) : readout b k (c • g) =
      c⁻¹ ^ ((if b then 2 else 1) + k) • readout b k g := by
    induction k with
    | zero => cases b <;> simp [readout, kretsch_smul hc, scal_smul hc]
    | succ k ih =>
      rw [readout_succ, ih, box_smul hc, box_const_smul, readout_succ, smul_smul, ← pow_succ']
      rfl
  exact congrFun (h a.val) x

public theorem HasWitness.smul (hw : HasWitness g x) (hg : MetricAt 11 g x) (hc : c ≠ 0) :
    HasWitness (c • g) x := /-impl-/ by
  constructor
  · rw [kretsch_smul hc, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (by positivity) hw.1
  -- Constant factor on each row.
  have h0 : CAt 1 (witScalars true g) x := witScalars_cAt _ hg.reg hg.det
  have h1 : CAt 1 (witScalars true (c • g)) x :=
    witScalars_cAt _ (hg.smul hc).reg (hg.smul hc).det
  have e (a j : Fin 5) : witMat (c • g) x a j =
      c⁻¹ ^ witPower true a * witMat g x a j := by
    cases j using Fin.cases with
    | zero => simp [witMat, witWeight, witScalars_smul _ hc, mul_left_comm]
    | succ j =>
      change pd j (witScalars true (c • g)) x a =
        c⁻¹ ^ witPower true a * pd j (witScalars true g) x a
      rw [← pd_apply _ h0.diff1, ← pd_apply _ h1.diff1]
      simp only [witScalars_smul _ hc]
      exact congrFun (pd_const_real_smul j (c⁻¹ ^ witPower true a)
        (fun y => witScalars true g y a)) x
  apply Mat.det_ne_of_ker
  intro v hv
  apply (Mat.det_ne_iff.mp hw.2)
  rw [Mat.mv_zero]
  funext a
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (witPower true a) (inv_ne_zero hc))
  simpa only [Pi.zero_apply, Mat.mv, e, mul_assoc, ← Finset.mul_sum] using congrFun hv a

/-- Response to infinitesimal scaling. -/
public theorem linWit_self (b : Bool) (g : X 4 → Mat 4) (x : X 4) :
    linWit b g g x = witWeight b g x := /-impl-/ by
  rw [linWit, pd_real]
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro a
  have h := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have d : HasDerivAt (fun t : ℝ => (1+t)⁻¹ ^ witPower b a) (-(witPower b a : ℝ)) 0 := by
    simpa using (h.fun_inv (by simp)).fun_pow (witPower b a)
  refine (d.mul_const _).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually_ne (show (1 : ℝ) + 0 ≠ 0 by simp)] with t ht
  rw [show g + t • g = (1+t) • g by rw [add_smul, one_smul]]
  exact witScalars_smul b ht g x a

/-! ## Naturality -/

-- begin internal

theorem readout_jet (b : Bool) (k : ℕ) :
    IsJetOp (2 + 2*k) {m | Mat.det m ≠ 0} (readout b k) := by
  apply box_iterate_jet
  cases b
  · exact scal_jet
  · exact kretsch_jet

theorem readout_pull (b : Bool) (hg : MetricAt 10 g (F x))
    (hF : CAt 11 F x) (hx : (jac F x).det ≠ 0) {k : ℕ} (hk : k ≤ 4) :
    readout b k (pullMetric F g) x = readout b k g (F x) := by
  induction k generalizing x with
  | zero =>
    cases b
    · exact scal_pull (hg.lower (by decide)) (hF.lower (by decide)) hx
    · exact kretsch_pull (hg.lower (by decide)) (hF.lower (by decide)) hx
  | succ k ih =>
    rw [readout_succ, readout_succ]
    have hr : CAt 2 (readout b k g) (F x) :=
      (readout_jet b k).cAt (hg.reg.lower (by exact_mod_cast show 2+(2+2*k) ≤ 10 by omega)) hg.det
    rw [← box_pull (hg.lower (by decide)) hr (hF.lower (by decide)) hx]
    apply box_congr .rfl
    filter_upwards [hF.continuousAt.eventually (hg.ev (by decide)), hF.ev (by decide),
      ev_jac_det (hF.lower (by decide)) hx]
    exact fun y hy hF hx => ih hy hF hx (by omega)

-- end internal

public theorem witScalars_pull (b : Bool) (hg : MetricAt 10 g (F x))
    (hF : CAt 11 F x) (hx : (jac F x).det ≠ 0) :
    witScalars b (pullMetric F g) x = witScalars b g (F x) := /-impl-/ by
  funext a
  exact readout_pull b hg hF hx (show a.val ≤ 4 by omega)

public theorem witJac_pull (b : Bool) (hg : MetricAt 11 g (F x))
    (hF : CAt 12 F x) (hx : (jac F x).det ≠ 0) :
    witJac b (pullMetric F g) x = (witJac b g (F x)).mm (jac F x) := /-impl-/ by
  unfold witJac
  have hw : CAt 1 (witScalars b g) (F x) := witScalars_cAt b hg.reg hg.det
  rw [← jac_comp hw.diff1 (hF.diff (by decide))]
  apply jac_congr
  filter_upwards [hF.continuousAt.eventually (hg.ev (by decide)), hF.ev (by decide),
    ev_jac_det (hF.lower (by decide)) hx]
  exact fun y hy hF hx => witScalars_pull b (hy.lower (by decide)) (hF.lower (by decide)) hx

public theorem HasWitness.pull (hw : HasWitness g (F x)) (hg : MetricAt 11 g (F x))
    (hF : CAt 12 F x) (hx : (jac F x).det ≠ 0) :
    HasWitness (pullMetric F g) x := /-impl-/ by
  constructor
  · rw [kretsch_pull (hg.lower (by decide)) (hF.lower (by decide)) hx]
    exact hw.1
  apply Mat.det_ne_of_ker
  intro v hv
  rw [← X.cons_tail v, witMat_mv_cons, witJac_pull _ hg hF hx, Mat.mm_mv] at hv
  unfold witWeight at hv
  rw [witScalars_pull _ (hg.lower (by decide)) (hF.lower (by decide)) hx] at hv
  have hz : X.cons (v 0) ((jac F x).mv (X.tail v)) = 0 := by
    apply Mat.det_ne_iff.mp hw.2
    rw [witMat_mv_cons, Mat.mv_zero]
    exact hv
  have h0 : v 0 = 0 := congrFun hz 0
  have ht : X.tail v = 0 := by
    apply Mat.det_ne_iff.mp hx
    rw [Mat.mv_zero]
    exact congrArg X.tail hz
  rw [← X.cons_tail v, h0, ht]
  simp

-- begin internal

theorem jac_tr (a : X 4) : jac (· + a) x = Mat.one 4 := by
  change jac (fun x => id x + a) x = _
  rw [jac_eq, fderiv_add_const a (f := id), ← jac_eq, jac_id]

theorem pullMetric_tr (a : X 4) : pullMetric (· + a) g = fun y => g (y+a) := by
  funext y
  rw [pullMetric, jac_tr, Mat.pull_one]

-- end internal

public theorem HasWitness.smul_translate (a : X 4) (hw : HasWitness g (x+a))
    (hg : MetricAt 11 g (x+a)) (hc : c ≠ 0) :
    HasWitness (fun y => c • g (y+a)) x := /-impl-/ by
  have hr : CAt 12 (· + a) x := by est
  have hj : (jac (· + a) x).det ≠ 0 := by simp [jac_tr]
  change HasWitness (c • fun y => g (y+a)) x
  rw [← pullMetric_tr]
  exact (hw.pull (F := (· + a)) hg hr hj).smul (hg.pull (F := (· + a)) hr hj) hc

/-! ## Lie derivative -/

-- begin internal

theorem linWit_congr (b : Bool) (hg : MetricAt 10 g x) {h k : X 4 → Mat 4}
    (hh : CAt 10 h x) (e : h =ᶠ[𝓝 x] k) :
    linWit b g h x = linWit b g k x := by
  rw [linWit_coeff b hg.reg hg.det hh,
    linWit_coeff b hg.reg hg.det (hh.congr e.symm), tape_congr e]

open ChartPath

-- end internal

/-- Infinitesimal naturality. -/
public theorem linWit_lie (b : Bool) (hg : MetricAt 11 g x)
    {v : X 4 → X 4} (hv : CAt 12 v x) :
    linWit b g (lie v g) x = (witJac b g x).mv (v x) := /-impl-/ by
  -- Compute the variation along the pullback path, with tangent Lie.
  let u (t : ℝ) := pullMetric (step v t) g
  have e : u 0 = g := by simp [u, step_zero]
  have d := pd_witScalars (u := u) b (path_reg hv hg.reg) (by rw [e]; exact hg.det)
  rw [e] at d
  have vel : lie v g =ᶠ[𝓝 x] fun y => pd () (fun t => u t y) 0 := by
    filter_upwards [hv.ev (by decide), hg.reg.ev (by decide)] with y hv hg
    exact (path_vel (hv.diff (by decide)) (hg.diff (by decide))).deriv.symm
  rw [linWit_congr b (hg.lower (by decide)) (lie_reg (hv.lower (by decide)) hg.reg) vel, ← d]
  -- Natural: derivative is that of the readings along the line in direction v.
  have hw : CAt 1 (witScalars b g) x := witScalars_cAt _ hg.reg hg.det
  rw [pd_real, witJac, jac_mv]
  apply HasDerivAt.deriv
  refine (hw.diff1.along_line (v x)).congr_of_eventuallyEq ?_
  have hs : Tendsto (fun t => step v t x) (𝓝 0) (𝓝 x) := by
    simpa [Function.uncurry, step_zero] using (step_reg hv).left.continuousAt.tendsto
  have hj : ContinuousAt (fun t => jac (step v t) x) 0 :=
    (jac_step_reg (k := 11) hv).left.continuousAt
  filter_upwards [hj (Mat.isOpen_det.mem_nhds (by simp [step_zero])),
    hs.eventually (hg.ev (by decide))] with t hj ht
  apply witScalars_pull b (ht.lower (by decide)) _ hj
  unfold step
  est

/-! ## Flat conformal linearization -/

-- begin internal

theorem d_mul {p q : ℝ → ℝ} {r : ℝ} (hp : CAt 1 p 0)
    (hq : HasDerivAt q r 0) (hz : q 0 = 0) :
    HasDerivAt (fun t => p t * q t) (p 0 * r) 0 := by
  simpa [hz] using hp.diff1.hasDerivAt.fun_mul hq

/-- When scalar input of the box vanishes there is no contribution from
the variation of the metric. -/
theorem box_variation {G : ℝ → X 4 → Mat 4} {f : ℝ → X 4 → ℝ}
    (hg : CAt 2 (Function.uncurry G) (0, x))
    (hx : (G 0 x).det ≠ 0) (hf : CAt 3 (Function.uncurry f) (0, x))
    (h0 : f 0 = fun _ => 0) :
    HasDerivAt (fun t => box (G t) (f t) x)
      (box (G 0) (fun y => pd () (fun t => f t y) 0) x) 0 := by
  have hΓ : CAt 1 (fun t => christ (G t) x) 0 :=
    (christ_jet.cAt_family (k := 1) hg hx).left
  have hI : CAt 1 (fun t => (G t x).inv) 0 :=
    (hg.left.matInv hx).lower (by decide)
  have hd (w : List (Fin 4)) (hw : 1 + (w.length : ℕ∞) ≤ 3) :
      HasDerivAt (fun t => pds w (f t) x)
        (pds w (fun y => pd () (fun t => f t y) 0) x) 0 := by
    rw [← pd_pds_family w () (hf.lower (by simpa [add_comm] using hw))]
    exact (hf.pds_joint w hw).left.diff1.hasDerivAt
  unfold box Mat.trace
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  refine d_mul (p := fun t => (G t x).inv i j) (by est) ?_ (by simp [h0, hess_const])
  unfold hess
  refine HasDerivAt.fun_sub ?_ (HasDerivAt.fun_sum fun k _ => ?_)
  · exact hd [i, j] le_rfl
  · exact d_mul (p := fun t => christ (G t) x k i j)
      (by est) (hd [k] (show (2 : ℕ∞) ≤ 3 by decide)) (by simp [h0])

theorem scal_flat (m : Mat 4) : scal (fun _ => m) = fun _ => 0 := by
  have e : christ (fun _ => m) = fun _ _ _ _ => 0 := by
    funext; simp [christ]
  funext
  simp [scal, Mat.trace, ric, curvature, e]

theorem readout_flat (m : Mat 4) (k : ℕ) :
    readout false k (fun _ => m) = fun _ => 0 := by
  induction k with
  | zero => exact scal_flat m
  | succ k ih =>
    rw [readout_succ, ih]
    exact box_const ..

theorem readout_d {m : Mat 4} (hm : m.IsMetric) {f : X 4 → ℝ}
    (hf : CAt 20 f x) {k : ℕ} (hk : k ≤ 4) :
    HasDerivAt (fun t : ℝ =>
      readout false k ((fun _ => m) + t • (fun y => f y • m)) x)
      (-3 * (box (fun _ => m))^[k+1] f x) 0 := by
  induction k generalizing x with
  | zero =>
    have hg : MetricAt 2 (fun _ => m) x := .const hm
    have h := scal_variation hg (show CAt 2 (fun y => f y • m) x by est)
    rw [dScal_conformal hg (hf.lower (by decide)), scal_flat] at h
    simpa only [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, mul_zero, sub_zero, neg_mul] using! h
  | succ k ih =>
    let G := fun t : ℝ => (fun _ => m) + t • (fun y => f y • m)
    have hG : CAt 20 (Function.uncurry G) (0, x) := by
      change CAt 20 (fun p => m + p.1 • f p.2 • m) ((0 : ℝ), x)
      est
    have e : G 0 = fun _ => m := by simp [G]
    have hx : (G 0 x).det ≠ 0 := by rw [e]; exact hm.det
    have hr := (readout_jet false k).cAt_family (k := 3) (hG.lower
      (by exact_mod_cast show 3+(2+2*k) ≤ 20 by omega)) hx
    -- Vary the outermost box, then identify the input variation locally by induction.
    have hv := box_variation (f := fun t => readout false k (G t))
      (hG.lower (by decide)) hx hr (by rw [e]; exact readout_flat ..)
    have he : (fun y => pd () (fun t => readout false k (G t) y) 0) =ᶠ[𝓝 x]
        (-3 : ℝ) • (box (fun _ => m))^[k+1] f := by
      filter_upwards [hf.ev (by decide)] with y hy
      exact (ih hy (by omega)).deriv
    rw [e, box_congr .rfl he, box_const_smul] at hv
    simp only [readout_succ]
    rw [Function.iterate_succ_apply']
    exact hv

-- end internal

/-- First variation in a conformal direction at a constant metric. -/
public theorem linWit_flat {m : Mat 4} (hm : m.IsMetric)
    {f : X 4 → ℝ} (hf : CAt 20 f x) (a : Fin 5) :
    linWit false (fun _ => m) (fun y => f y • m) x a =
      -3 * ((box (fun _ => m))^[a.val+1] f) x := /-impl-/ by
  have hd : HasDerivAt (fun t : ℝ =>
      witScalars false ((fun _ => m) + t • (fun y => f y • m)) x)
      (fun a => -3 * (box (fun _ => m))^[a.val+1] f x) 0 :=
    hasDerivAt_pi.mpr (fun a => readout_d hm hf (show a.val ≤ 4 by omega))
  exact congrFun hd.deriv a

/-! ## Killing fields -/

variable {b : Bool} {U : Set (X 4)}

/-- No nontrivial Killing fields if there is a witness point. -/
public theorem HasWit.killing (hw : HasWit b g x) (hx : x ∈ U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ y ∈ U, MetricAt ⊤ g y)
    {v : X 4 → X 4} (hv : COn ⊤ v U) (h : ∀ y ∈ U, lie v g y = 0) :
    ∀ y ∈ U, v y = 0 := /-impl-/ by
  -- Local vanishing from rank.
  have hv0 : v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx,
      hw.eventually ((hg x hx).reg.lower le_top) (hg x hx).det] with y hy hw
    have e : lie v g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hy] with z hz using h z hz
    apply hw.mv_injective
    rw [Mat.mv_zero, ← linWit_lie _ ((hg y hy).lower le_top) ((hv y hy).lower le_top),
      ← linWit_congr b ((hg y hy).lower le_top) (.const _) e.symm]
    change linWit b g 0 y = 0
    simp [linWit]
  -- Continue the dual 1-form.
  let Y (y : X 4) := (g y).mv (v y)
  have hy0 : Y =ᶠ[𝓝 x] fun _ => 0 := hv0.mono fun y hy => by simp [Y, hy]
  have hY : COn 2 Y U := fun y hy =>
    ((hg y hy).reg.mv (hv y hy)).lower le_top
  have hA : COn 1 (christ g) U := fun y hy =>
    christ_reg ((hg y hy).reg.lower le_top) (hg y hy).det
  intro y hy
  apply Mat.det_ne_iff.mp (hg y hy).det
  rw [Mat.mv_zero]
  have hdz (i : Fin 4) : pd i Y x = 0 := by rw [pd_congr i hy0]; simp
  refine Killing.zero ho hc hY hA ?_ hx hy0.self_of_nhds hdz y hy
  -- Put the hypothesis in Killing equation form.
  intro z hz i j
  unfold Y
  rw [Killing.strain_lie ((hg z hz).lower le_top) ((hv z hz).lower le_top), h z hz]
  simp

/-- No nonconstant scalars with zero Hessian either: their gradient is Killing. -/
public theorem HasWit.const (hw : HasWit b g x) (hx : x ∈ U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : ∀ y ∈ U, MetricAt ⊤ g y)
    {f : X 4 → ℝ} (hf : COn ⊤ f U) (h : ∀ y ∈ U, hess g f y = 0) :
    ∀ y ∈ U, f y = f x := /-impl-/ by
  have hv : COn ⊤ (gradVec g f) U := fun y hy =>
    gradVec_reg (hg y hy).reg (hg y hy).det ((hf y hy).lower le_top)
  have hl (y) (hy : y ∈ U) : lie (gradVec g f) g y = 0 := by
    rw [lie_gradVec ((hg y hy).lower le_top) ((hf y hy).lower le_top), h y hy, smul_zero]
  have hz := hw.killing hx ho hc hg hv hl
  have hd : DifferentiableOn ℝ f U :=
    fun y hy => ((hf y hy).diff le_top).differentiableWithinAt
  intro y hy
  refine ho.is_const_of_fderiv_eq_zero hc hd ?_ hy hx
  intro z hz'
  have e := congrArg (g z).mv (hz z hz')
  rw [gradVec, Mat.mv_zero, ← Mat.mm_mv, Mat.mm_inv (hg z hz').det, Mat.one_mv] at e
  have hp (i : Fin 4) : pd i f z = 0 := congrFun e i
  apply ContinuousLinearMap.ext
  intro v
  simp [fderiv_eq_sum, hp]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
