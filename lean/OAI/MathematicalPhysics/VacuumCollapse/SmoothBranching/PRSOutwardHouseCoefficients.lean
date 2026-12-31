module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityEstimates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CovFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreWorks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Outward coefficient estimates

Proofs of `WeatherAPI` and `MaterialAPI`, the estimates on the
coefficients of our normalized equations for the outgoing chambers.
Part of preparing and estimating wave operators through concentration;
compare PRS III.G1 and III.I.

* Price: jet costs in algebraic fiber expressions.
* Jets: Hessian comparison and helpers.
* Shadow: comparison to level-one raw data, with weighted first jets.
* Aperture: pricing coefficients in chamber coordinates. Reduction of
  weather estimates to Fade.
* Fade: cylinder estimates; production of fading pairs.
* Textile: material for rough metrics (even one finite regularity order).

Our estimates through rough and oscillating metrics are done intrinsically
via broader-than-standard budgets in ultrafilter calculus. In particular,
pointwise budget estimates on hyperpoints can yield `sup` estimates on
the same budget. And we can estimate negligible differences after
smooth operations on chamber plates near their standard parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra EAlg WJ
open scoped ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "T" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "lv" => Budget.level 1

/-!
## 1. Price of the gauge fibers

We need costs through vertical derivatives, at possibly large jets.
Only the metric determinant has to be appreciable.
-/

section Price

open PRS PRS.House EAlg.Reduced

variable {b : Budget}

namespace Render.Gravity.OK

open PDE.Ein

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Hy D}

/-- Price partial differentiation by pricing total differentiation. -/
theorem dLast {p : Hy (D × E)} {f : D × E → F} (h : OK b p f) :
    OK b p (fun y => fderiv ℝ (fun z => f (y.1, z)) y.2) := by
  refine (h.jets.fderiv.map ((ContinuousLinearMap.compL ℝ E (D × E) F).flip
    (ContinuousLinearMap.inr ℝ D E))).congr ?_
  refine (h.jets 1).cd.mono fun hp => ?_
  refine (hp.eventually (by decide)).mono fun y hy => ?_
  exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp y.2
    (hasFDerivAt_prodMk_right y.1 y.2)).fderiv

variable {s : D → Settings} {g : D → M} {dg : D → Ix → M}

theorem root_inv_cost {p : D → ℝ} (h : OK b x p) (hn : 1 ≲[b] p x) :
    1 ≲[b] Real.sqrt |p x| := by
  let r : Hy ℝ := Real.sqrt |p x|
  have hr : |r| ≲[b] 1 := (h.root hn).jets.val
  calc
    1 ≲[b] p x := hn
    _ ≲[b] |r| * r := .of_abs_le (.of_forall (by simp [r, Real.mul_self_sqrt]))
    _ ≲[b] 1 * r := hr.mul .rfl
    _ ≲[b] r := .of_ev_eq (.of_forall (one_mul _))

theorem damp (hg : OK b x g) (hs : OK b x s) (hd : 1 ≲[b] (g x).det) :
    OK b x (fun y => damping (s y) (g y)) := by
  have h := hg.det.root hd
  have hn := hg.det.root_inv_cost hd
  have i := (h.root hn).inv (h.root_inv_cost hn)
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)] at i
  exact i.smul hs.snd.fst

theorem back (hs : OK b x s) (k : Ix) : OK b x (fun y => background (s y) k) :=
  (hs.snd.snd.app k).map symmMat

theorem contract (hg : OK b x g) (hj : OK b x dg) (hd : 1 ≲[b] (g x).det) :
    OK b x (fun y => contractGamma (g y) (dg y)) := by
  unfold contractGamma
  exact pi fun k => sum fun i => sum fun j =>
    ((hg.inverse hd).entry i j).mul ((hj.app k).entry i j)

theorem base (hg : OK b x g) (hs : OK b x s) (hd : 1 ≲[b] (g x).det) :
    OK b x (fun y => gaugeBase (s y) (g y)) := by
  unfold gaugeBase
  exact hs.fst.sub (hg.mv ((hg.contract (pi hs.back) hd).add (hg.damp hs hd)))

theorem prin (hg : OK b x g) (hj : OK b x dg) (hd : 1 ≲[b] (g x).det) :
    OK b x (fun y => gaugePrincipal (g y) (dg y)) := by
  unfold gaugePrincipal
  exact pi fun i => sum fun k => sum fun l => ((hg.inverse hd).entry k l).mul
    (((hj.app k).entry l i).sub ((hj.app i).entry k l).half)

theorem gaugeFull (hg : OK b x g) (hs : OK b x s) (hj : OK b x dg) (hd : 1 ≲[b] (g x).det) :
    OK b x (fun y => gauge (s y) (g y) (dg y)) := (hg.prin hj hd).add (hg.base hs hd)

theorem col (hg : OK b x g) (hs : OK b x s) (hd : 1 ≲[b] (g x).det) (k : Ix) :
    OK b x (fun y => feedCol (s y) (g y) k) := by
  have t := hg.damp hs hd
  unfold feedCol
  exact (hs.back k).add <| map symmMat (entries fun i j =>
    (((hg.mv t).app i).mul const).sub ((hg.entry i j).mul (t.app k)).half)

theorem fed (hg : OK b x g) (hs : OK b x s) {c : D → X4} (hc : OK b x c)
    (hd : 1 ≲[b] (g x).det) : OK b x (fun y => feed (s y) (g y) (c y)) := by
  unfold feed
  exact sum fun k => (hc.app k).smul (hg.col hs hd k)

theorem symGradOK {c : D → Ix → X4} (h : OK b x c) :
    OK b x (fun y => symGrad (c y)) := by
  unfold symGrad
  exact map symmMat h

theorem BfunOK {u : D → T} {c : D → Jet1 X4} (hs : OK b x s) (hu : OK b x u)
    (hc : OK b x c) (hd : Nondeg b (u x)) :
    OK b x (fun y => Bfun (s y) (u y) (c y)) := by
  unfold Bfun
  exact const.smul ((hu.deWitt hd).mv (map ten
    (hc.snd.symGradOK.sub ((hu.map mat).fed hs hc.fst hd))))

theorem fiber {x : Hy (X4 × Jet1 T)} (hx : ‖x‖ ≲[b] 1) (hd : Nondeg b x.2.1) :
    OK b x (fun y => gaugeFiber y.1 y.2) := by
  have h := arg hx
  unfold gaugeFiber
  exact (h.snd.fst.map mat).gaugeFull (const.prod (h.fst.prod const))
    (pi fun i => (h.snd.snd.app i).map mat) hd

end Render.Gravity.OK

namespace PRS.House.Weather

open Render.Gravity (OK Nondeg)
open Render.Gravity.OK

theorem gaugeFiber_all {x : Hy (X4 × Jet1 T)} (hx : ‖x‖ ≲[b] 1) (hd : Nondeg b x.2.1) :
    AllJetAt b 1 (fun y => gaugeFiber y.1 y.2) x := fiber hx hd

theorem gaugeFiber_fderiv_all {x : Hy (X4 × Jet1 T)} (hx : ‖x‖ ≲[b] 1)
    (hd : Nondeg b x.2.1) :
    AllJetAt b 1 (fun y => fderiv ℝ (gaugeFiber y.1) y.2) x := (fiber hx hd).dLast

theorem cutFiber_all {x : Hy (X4 × X4 × T × Jet1 X4)}
    (hx : ‖x‖ ≲[b] 1) (hd : Nondeg b x.2.2.1) :
    AllJetAt b 1 (fun y => cutFiber y.1 y.2.1 y.2.2.1 y.2.2.2) x := by
  have h := OK.arg hx
  have c := h.snd.snd.snd
  unfold cutFiber
  exact BfunOK (.prod .const (h.snd.fst.prod .const)) h.snd.snd.fst
    (c.fst.prod (.pi fun i => (c.snd.app i).sub ((h.fst.app i).smul c.fst))) hd

end PRS.House.Weather

end Price

namespace PRS.House.Weather
open SmoothBranching.Extensions
open scoped Ultra.Grow

open Cyl _root_.Filter Function _root_.Set
open Render (VField rj1 grav)
open Render.Gravity (Nondeg)
open Desk

/-!
## 2. Chamber jets

Elementary calculus for pricing the coefficients of the cylinder
equations. In particular two prolongation formulas:

Use the Cartesian jets in radius normalization, at a punctured-spacetime
point `φ y`. Convert derivatives to the camera at `y`. Jacobian and Hessian
for this conversion are divided by Cartesian radius. To evaluate
the codec itself also use the Jacobian divided by chart scale.

* `weightOut`: for first jets of the camera equation's unknown, a smooth
  formula with the weight already placed on the Cartesian jet.
* `hess_coat`: for the knit argument. Hessian of a metric variation in
  camera coordinates. Split off all terms with a second derivative on the
  metric variation; the rest is pointwise linear in its Cartesian first jet,
  with an explicit coefficient.

Also, tools for estimating jets at individual points in chambers:
`Glimpse` for halo comparison via periodicity, and basic wrappers for
negligible differences.
-/

section Jets

open _root_.Matrix Topology

/-- Directional evaluation in the gradient slot of a first jet. -/
def slope : X4 →L[ℝ] Jet1 T →L[ℝ] T :=
  bundle₂ (fun v t => ∑ k, v k • t.2 k)
    (by simp [add_smul, Finset.sum_add_distrib])
    (by simp [mul_smul, Finset.smul_sum])
    (by simp [smul_add, Finset.sum_add_distrib])
    (fun _ r _ => by simp [smul_comm _ r, Finset.smul_sum])

section

variable {g : Fabric} {φ : VField} {x y : X4}

theorem via_slope (hx : x ≠ 0) (v : X4) :
    fderiv ℝ g x v = slope ((rad x)⁻¹ • v) (rj1 g x) := by
  rw [fderiv_apply_eq_sum_pd]
  change _ = ∑ k, ((rad x)⁻¹ * v k) • rad x • pd k g x
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm _ (v k), mul_smul, inv_smul_smul₀ (rad_pos_iff.mpr hx).ne']

def column (i : Fin 4) : M →L[ℝ] X4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X.col i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem pd_cart (hg : DifferentiableAt ℝ g (φ y)) (hφ : DifferentiableAt ℝ φ y)
    (hy : φ y ≠ 0) (i : Fin 4) :
    pd i (g ∘ φ) y = slope (column i (lensX φ y)) (rj1 g (φ y)) := by
  rw [pd_comp hg hφ, via_slope hy]; rfl

theorem hess_cart (hg : ContDiffAt ℝ 2 g (φ y)) (hφ : ContDiffAt ℝ 2 φ y)
    (hy : φ y ≠ 0) (i j : Fin 4) :
    hess (g ∘ φ) y i j =
      fderiv ℝ (fderiv ℝ g) (φ y) (pd i φ y) (pd j φ y) +
      slope (lensH φ y i j) (rj1 g (φ y)) := by
  have e : pd j (g ∘ φ) =ᶠ[𝓝 y] fun z => (fderiv ℝ g ∘ φ) z (pd j φ z) := by
    filter_upwards [hφ.eventually (by decide),
      hφ.continuousAt.eventually (hg.eventually (by decide))] with z hz hg'
    exact pd_comp (hg'.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  have d := hφ.differentiableAt (by decide)
  have dp := (hφ.pd j (m := 1) le_rfl).differentiableAt (by decide)
  have df := (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  rw [hess, e.pd_eq, pd_clm_apply (df.comp y d) dp, pd_comp df d]
  exact congrArg (_ + ·) (via_slope hy _)

end

/-! ### Weighted first jet -/

abbrev Ray := (Jet1 M × M × T) × (ℝ × Jet1 T)

/-- Arguments: first jet of the chart-scaled Jacobian, Cartesian-normalized
Jacobian, metric value; then the weight and the weighted Cartesian jet. -/
def weightOut : Ray → Jet1 T :=
  fun ((J, X, g), (r, t)) =>
    (r • codeFiber J.1 g, fun i =>
      fderiv ℝ (Function.uncurry codeFiber) (J.1, g)
        (r • J.2 i, slope (column i X) t))

theorem weightOut_cd {p : Ray}
    (h : ContDiffAt ℝ ∞ (Function.uncurry codeFiber) (p.1.1.1, p.1.2.2)) :
    ContDiffAt ℝ ∞ weightOut p := by
  have i : ContDiffAt ℝ ∞ (fun z => z) p := contDiffAt_id
  have m := i.fst.fst.fst.prodMk i.fst.snd.snd
  have dh := (h.fderiv_right (m := ∞) (by decide)).fun_comp p m
  suffices d : ContDiffAt ℝ ∞ (fun p => (weightOut p).2) p from
    (i.snd.fst.smul (h.fun_comp p m)).prodMk d
  refine contDiffAt_pi.mpr fun j => ?_
  have x := (column j).contDiff.contDiffAt.fun_comp p i.fst.snd.fst
  have s := (slope.contDiff.contDiffAt.fun_comp p x).clm_apply i.snd.snd
  exact dh.clm_apply ((i.snd.fst.smul (contDiffAt_pi.mp i.fst.fst.snd j)).prodMk s)

theorem smul_j1_outU {b : Bool} {y : X4} {g : Fabric}
    (hg : DifferentiableAt ℝ g (putAt b y)) (hφ : DifferentiableAt ℝ (putAt b) y)
    (hJ : DifferentiableAt ℝ (putJac b) y)
    (h : DifferentiableAt ℝ (Function.uncurry codeFiber) (putJac b y, g (putAt b y)))
    (hy : putAt b y ≠ 0) (r : ℝ) :
    r • j1 (outU b g) y = weightOut
      ((j1 (putJac b) y, lensX (putAt b) y, g (putAt b y)), (r, r • rj1 g (putAt b y))) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change r • pd i (Function.uncurry codeFiber ∘
      fun z => (putJac b z, (g ∘ putAt b) z)) y =
    fderiv ℝ (Function.uncurry codeFiber) (putJac b y, g (putAt b y))
      (r • pd i (putJac b) y, slope (column i (lensX (putAt b) y)) (r • rj1 g (putAt b y)))
  rw [pd_comp (f := fun z => (putJac b z, (g ∘ putAt b) z)) h
    (hJ.prodMk (hg.comp y hφ)), pd_prodMk hJ (hg.comp y hφ),
    pd_cart hg hφ hy, ← map_smul, map_smul (slope _)]
  rfl

/-! ### Lower-order action of variation of metric -/

/-- Jet of the composition, leaving out the leading term.
Arguments: `(1, X, H)` of the chart; normalized first jet of
the variation. -/
def minor : (ℝ × M × Hess X4) →L[ℝ] Jet1 T →L[ℝ] Jet2 T :=
  bundle₂ (fun p t =>
      ((p.1 • t.1, fun i => slope (column i p.2.1) t), fun i j => slope (p.2.2 i j) t))
    (by intros; simp [add_smul]; exact ⟨rfl, rfl⟩)
    (by intros; simp [mul_smul]; exact ⟨rfl, rfl⟩)
    (by intros; simp [smul_add]; exact ⟨rfl, rfl⟩)
    (fun _ r _ => by simp [smul_comm _ r]; exact ⟨rfl, rfl⟩)

/-- Hessian of matrix action from jets of matrix and vector. -/
def action : Jet2 N →L[ℝ] Jet2 T →L[ℝ] Hess T :=
  bundle₂ (fun n t i j =>
      (n.2 i j *ᵥ t.1.1 + n.1.2 j *ᵥ t.1.2 i) +
      (n.1.2 i *ᵥ t.1.2 j + n.1.1 *ᵥ t.2 i j))
    (by intros; funext i j; simp [add_mulVec]; abel)
    (by intros; funext i j; simp [smul_mulVec, smul_add])
    (by intros; funext i j; simp [mulVec_add]; abel)
    (by intros; funext i j; simp [mulVec_smul, smul_add])

section

variable {L : X4 → N} {h : Fabric} {φ : VField} {y : X4}

theorem hess_action (hl : ContDiffAt ℝ 2 L y) (hh : ContDiffAt ℝ 2 h y) :
    hess (fun z => L z *ᵥ h z) y = action (j2 L y) (j2 h y) := by
  funext i j
  have e : pd j (fun z => L z *ᵥ h z) =ᶠ[𝓝 y]
      fun z => pd j L z *ᵥ h z + L z *ᵥ pd j h z := by
    filter_upwards [hl.eventually (by decide), hh.eventually (by decide)] with z m v
    exact pd_matrix_mulVec (m.differentiableAt (by decide)) (v.differentiableAt (by decide))
  have l := hl.differentiableAt (by decide)
  have v := hh.differentiableAt (by decide)
  have dl := (hl.pd j (m := 1) le_rfl).differentiableAt (by decide)
  have dv := (hh.pd j (m := 1) le_rfl).differentiableAt (by decide)
  rw [hess, e.pd_eq, pd_fun_add (dl.matrix_mulVec v) (l.matrix_mulVec dv),
    pd_matrix_mulVec dl v, pd_matrix_mulVec l dv]
  rfl

/-- Coefficient of lower-order terms in Hessian of camera variation. -/
def lower (L : X4 → N) (φ : VField) (y : X4) :
    Jet1 T →L[ℝ] Hess T :=
  (action (j2 L y)).comp (minor (1, lensX φ y, lensH φ y))

theorem hess_coat (hl : ContDiffAt ℝ 2 L y) (hh : ContDiffAt ℝ 2 h (φ y))
    (hφ : ContDiffAt ℝ 2 φ y) (hy : φ y ≠ 0) :
    (j2 (fun z => L z *ᵥ h (φ z)) y).2 - lower L φ y (rj1 h (φ y)) =
      fun i j => L y *ᵥ (fderiv ℝ (fderiv ℝ h) (φ y) (pd i φ y) (pd j φ y)) := by
  let a := fun i j => fderiv ℝ (fderiv ℝ h) (φ y) (pd i φ y) (pd j φ y)
  have e : j2 (h ∘ φ) y =
      (0, a) + minor (1, lensX φ y, lensH φ y) (rj1 h (φ y)) := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_))
      (funext fun i => funext fun j => hess_cart hh hφ hy i j)
    · change h (φ y) = 0 + (1 : ℝ) • h (φ y)
      rw [zero_add, one_smul]
    · change pd i (h ∘ φ) y = 0 + _
      rw [zero_add]
      exact pd_cart (hh.differentiableAt (by decide))
        (hφ.differentiableAt (by decide)) hy i
  change hess (fun z => L z *ᵥ (h ∘ φ) z) y - action (j2 L y)
    (minor (1, lensX φ y, lensH φ y) (rj1 h (φ y))) = _
  rw [hess_action hl (hh.comp y hφ), e, map_add, add_sub_cancel_right]
  funext i j
  change (hess L y i j *ᵥ 0 + pd j L y *ᵥ 0) +
    (pd i L y *ᵥ 0 + L y *ᵥ a i j) = L y *ᵥ a i j
  simp only [mulVec_zero, zero_add]

end

section

/-! ### Glimpses

Modulo a standard period, every chamber point of interest has a standard
part. Periodic, standard and regular fields can be priced using such a
glimpse.
-/

def Glimpse (P : Hy ℝ) (y z : Hy X4) : Prop :=
  ∃ j : Hy ℤ, NearStd 1 z (y + tx ((j : ℝ) * P) 0)

namespace Glimpse

variable {P : Hy ℝ} {y z : Hy X4}

theorem of_near (h : NearStd 1 z y) : Glimpse P y z := by
  refine ⟨0, h.congr (.of_forall ?_)⟩
  intro
  rw [Int.cast_zero, zero_mul, tx_zero_zero, add_zero]

theorem find (hs : Std 1 P) (hp : Ev (0 < P)) (hy : fieldOfView y) :
    ∃ z : Hy X4, fieldOfView z ∧ Glimpse P y z := by
  have ht : Ev (∃ j : ℤ, y 0 + (j : ℝ) * P ∈ Icc 0 P) := by
    filter_upwards [hp] with i hi
    obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico hi (y 0) 0).exists
    rw [zero_add, zsmul_eq_mul] at hj
    exact ⟨j, hj.1, hj.2.le⟩
  obtain ⟨j, hj⟩ := ev_exists.mp ht
  obtain ⟨t, -, nt⟩ := NearStd.of_compact (hs.map (Icc 0))
    (.of_forall fun [_i : UIdx] => isCompact_Icc) hj
  let S := {x : V 3 | rad x ≤ 0.139}
  obtain ⟨x, hx, nx⟩ := NearStd.of_compact (k := 1) (x := sp y)
    (.const S) (.of_forall fun [_i : UIdx] => isCompact_rad_le _) hy
  refine ⟨tx t x, hx.mono ?_, j, ?_⟩
  · intro _ h
    rw [sp_tx]
    exact h
  refine ((nt.prod nx).map_const (txCLE 3).continuous).congr (.of_forall ?_)
  intro
  change tx (y 0 + _) (sp y) = y + tx _ 0
  conv_rhs => lhs; rw [← tx_sp y]
  rw [← tx_add, add_zero]

theorem std (h : Glimpse P y z) : Std 1 z :=
  let ⟨_, n⟩ := h
  n.std

variable {E : Type}

theorem repeat_period {p : ℝ} {f : X4 → E} (h : Periodic f (tx p 0)) (j : ℤ) :
    Periodic f (tx ((j : ℝ) * p) 0) := by
  have e := h.zsmul j
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at e
  exact e

theorem map [TopologicalSpace E] {f : Hy (X4 → E)}
    (h : Glimpse P y z) (hf : Std 1 f)
    (hp : Ev (Periodic f (tx P 0))) (hc : Ev (ContinuousAt f z)) :
    NearStd 1 (f z) (f y) := by
  obtain ⟨j, n⟩ := h
  exact (n.map hf hc).congr (hp.mono fun hp => repeat_period hp j y)

end Glimpse

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cast_inf (j : ℕ) : (j : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (j : ℕ∞) ≤ ⊤ from le_top)

theorem via_halo {f : E → F} {x z : Hy E}
    (h : NearStd 1 z x) (hc : Ev (ContDiffAt ℝ ∞ f z)) :
    AllJetAt lv 1 f x :=
  fun j => (h.nearJet (.const j) (.const f) (hc.mono fun h => h.of_le (cast_inf j))).jet

theorem via_periodic {f : X4 → E} {p : ℝ} {y : Hy X4} (hy : fieldOfView y)
    (hp : 0 < p) (h : Periodic f (tx p 0)) (hc : ContDiff ℝ ∞ f) :
    AllJetAt lv 1 f y := by
  obtain ⟨z, -, j, n⟩ := Glimpse.find (.const p) (.of_forall hp) hy
  let a : Hy X4 := tx ((j : ℝ) * p) 0
  have n' : NearStd 1 z (a + y) := n.congr (.of_forall (add_comm ..))
  have cost := via_halo n' (.of_forall hc.contDiffAt)
  refine (cost.comp_add_left a).congr (.of_forall (.of_forall ?_))
  intro x
  change f x = f (a + x)
  rw [add_comm]
  exact (Glimpse.repeat_period h j x).symm

/-! ### Jet wrappers -/

variable {B : Budget}

section

variable {f : Hy (X4 → E)} {a : Hy ℝ} {y : Hy X4}

theorem cost_j1 {k : Hy ℕ} (h : JetAt B (k + 1) a f y) : JetAt B k a (j1 f) y := by
  have d : JetAt B k a (grad f) y := .pi (fun i => h.pd i)
  exact (h.of_le (.of_forall (Nat.le_succ _))).prodMk d

theorem cost_j2 (h : AllJetAt B a f y) : AllJetAt B a (j2 f) y := by
  have d : AllJetAt B a (hess f) y := .pi fun i => .pi fun j => (h.pd j).pd i
  exact AllJetAt.prodMk (f := j1 f) (fun k => cost_j1 (h (k + 1))) d

end

/-! ### Pointwise tiny differences -/

theorem strict_trans {x y : Hy ℝ} (xy : x ≲[B] y) (hy : y ≺[B] 1) : x ≺[B] 1 :=
  fun h => hy (h.trans xy)

theorem strict_mono {x : Hy ℝ} {C : Budget} (h : x ≺[B] 1) (l : C ≤ B) : x ≺[C] 1 :=
  fun hx => h (hx.mono l)

theorem strict_one {x : Hy ℝ} (h : x ≺₀[B] 1) : x ≺[B] 1 := by
  ugrow [h]

theorem strict_max {x y : Hy ℝ} (hx : x ≺[B] 1) (hy : y ≺[B] 1) :
    max x y ≺[B] 1 := by
  have e : Ev (max x y = x ∨ max x y = y) := .of_forall (max_choice ..)
  ugrow [hx, hy, e]

section

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

abbrev Close (B : Budget) (x y : Hy E) : Prop := ‖x - y‖ ≺[B] 1

namespace Close

variable {x y z : Hy E}

theorem of_eq (h : Ev (x = y)) : Close B x y := by
  unfold Close
  have e : Ev (‖x - y‖ = 0) := h.mono fun h => by rw [h, sub_self, norm_zero]
  ugrow [e]

theorem refl (x : Hy E) : Close B x x := of_eq (.of_forall rfl)

theorem symm (h : Close B x y) : Close B y x :=
  strict_trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_rev y x).le)) h

theorem trans (h : Close B x y) (g : Close B y z) : Close B x z := by
  unfold Close at *
  have e : Ev (0 ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖) :=
    .of_forall ⟨norm_nonneg _, by simpa only [dist_eq_norm] using dist_triangle x y z⟩
  ugrow [h, g, e]

theorem prod {u v : Hy F} (h : Close B x y) (g : Close B u v) :
    Close B (x, u) (y, v) :=
  strict_max h g

theorem near (hx : Close lv x y) (h : NearStd 1 z y) : NearStd 1 z x :=
  h.of_close (by simpa only [Close, dist_eq_norm] using hx)

end Close

end

/-- Chord estimate in a halo. Use both for values and for full jets.
Both the jet difference tolerance and the costs are measured with
respect to the same budget, which should cover level one. Thus all
standard-part costs along the chord are affordable. -/
theorem halo_chord (l : lv ≤ B) {q : E → F} {x y z : Hy E}
    (ny : NearStd 1 z y) (hc : Ev (ContDiffAt ℝ ∞ q z))
    {a : Hy ℝ} (s : a ≺[B] 1) (d : ‖x - y‖ ≲[B] a) (k : ℕ) :
    PairAt B k a q q x y := by
  refine .of_segment (fun v hv => ?_) d
  have m : ‖v - y‖ ≲[B] ‖x - y‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hv] with i hv
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (convex_closedBall _ _).segment_subset (Metric.mem_closedBall.mpr le_rfl)
      (Metric.mem_closedBall_self dist_nonneg) hv
  have n := Close.near (strict_mono (strict_trans (m.trans d) s) l) ny
  exact (via_halo n hc).mono_budget l _

theorem Close.map {f : E → F} {x y z : Hy E}
    (h : Close B x y) (l : lv ≤ B) (ny : NearStd 1 z y)
    (hc : Ev (ContDiffAt ℝ ∞ f z)) : Close B (f x) (f y) :=
  strict_trans (halo_chord l ny hc h (.refl _) 0).val h

theorem tiny_cost {f : Hy (E → F)} {y : Hy E} (h : JetTinyAt B f y) (k : ℕ) :
    ∃ a : Hy ℝ, a ≺[B] 1 ∧ JetAt B k a f y :=
  ⟨_, (h k).2, (h k).1, .refl _⟩

theorem close_of_tiny {f g : Hy (E → F)} {y : Hy E} (h : JetTinyAt B (f - g) y) :
    Close B (f y) (g y) :=
  let ⟨_, ha, c⟩ := tiny_cost h 0
  strict_trans c.val ha

theorem close_j1_of_tiny {f g : Hy (X4 → E)} {y : Hy X4}
    (h : JetTinyAt B (f - g) y)
    (cf : AllJetAt B 1 f y) (cg : AllJetAt B 1 g y) :
    Close B (j1 f y) (j1 g y) := by
  obtain ⟨a, ha, c⟩ := tiny_cost h 1
  have d := (cost_j1 (k := 0) c).val
  refine strict_trans ?_ ha
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans d
  filter_upwards [(cf 1).cd, (cg 1).cd] with i hf hg
  have e : j1 (f - g) y = j1 f y - j1 g y :=
    Prod.ext rfl (funext fun _ =>
      pd_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)))
  rw [e]

end

end Jets

/-!
## 3. The shadow of the raw configuration

At a given hyperpoint in an outward chamber, periodic fields
computed from raw data are near raw-data values at an actual level-one
standard point. A single point works simultaneously across all coefficients,
since we align points modulo the period and can refer to continuity
after period shifts. Based on `Glimpse`.

This lets us ensure openness conditions and control costs without tracking
compact-set lower bounds in formulas. In particular the metric at any
Cartesian point in the punctured spacetime is near-standard. The argument
works even for very rough metrics: just require them pointwise close to
the raw one.

We also isolate here the transfers of first jets when gusts (small only
after weighting) are allowed. Key trick: if the difference has power
saving for values and weighted first jets, express the weighted output
by `weightOut`. Its input vector still has power-saving difference.
So as soon as we have level-one halo control for this vector, ordinary
smooth calculus there gives the result.
-/

section Shadow

/-! ### Smooth plates

Cartesian metric value and two frames are all the arguments needed to
compute the chamber coefficients of order zero. In particular these
coefficients are smooth in these arguments on the admissible set.
-/

section

abbrev Plate := (M × M) × T

/-- Plate of chamber parameters, in order: chart and Cartesian normalized
Jacobians, metric value. -/
def plate (b : Bool) (g : Fabric) (y : X4) : Plate :=
  ((putJac b y, lensX (putAt b) y), g (putAt b y))

namespace Plate

def ok (p : Plate) : Prop :=
  p.1.1.det ≠ 0 ∧ p.1.2.det ≠ 0 ∧ Sliced (pull (mat p.2) p.1.1)

def Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plate → E) : Prop :=
  ∀ p : Plate, ok p → ContDiffAt ℝ ∞ f p

def code (p : Plate) : T := codeFiber p.1.1 p.2

def coat (p : Plate) : N := coatMat p.1.1 p.2

def feed (p : Plate) : N := feedMat p.1.2 (code p)

def symb (p : Plate) : M := Reduced.psym (code p)

theorem good {p : Plate} (h : ok p) : Reduced.Good (code p) :=
  Reduced.good_encode h.2.2

theorem reg_code : Regular code :=
  fun _ h => codeFiber_cd contDiffAt_fst.fst contDiffAt_snd h.2.2

theorem reg_coat : Regular coat :=
  fun _ h => coatMat_cd contDiffAt_fst.fst contDiffAt_snd h.2.2

theorem reg_feed : Regular feed :=
  fun _ h => feedMat_cd contDiffAt_fst.snd (reg_code _ h) h.2.1 (good h)

theorem reg_coatInv : Regular (fun p => (coat p)⁻¹) :=
  fun _ h => (reg_coat _ h).matrix_inv (coatMat_det h.2.2)

theorem reg_feedInv : Regular (fun p => (feed p)⁻¹) :=
  fun _ h => (reg_feed _ h).matrix_inv (feedMat_det h.2.1 (good h))

theorem reg_symb : Regular symb :=
  fun _ h => Reduced.psym_cd (reg_code _ h) (good h)

end Plate

theorem ok_raw {D : Desk} (h : D.RawOK) (b : Bool) {z : Hy X4} (hz : fieldOfView z) :
    Ev (Plate.ok (plate b D.raw z)) := by
  filter_upwards [h.slice_raw, hz] with i g hz
  exact ⟨putJac_det b z, outX_det b z, g b z hz⟩

theorem near_plate {D : Desk} {g : Hy Fabric}
    (c : ∀ x : Hy X4, Close lv (g x) (D.raw x))
    {y z : Hy X4} (v : D.View y z) (b : Bool) :
    NearStd 1 (plate b D.raw z) (plate b g y) :=
  ((v.J b).prod (v.X b)).prod ((c _).near (v.rj1 b).fst)

theorem near_regular {D : Desk} (h : D.RawOK) {g : Hy Fabric}
    (c : ∀ x : Hy X4, Close lv (g x) (D.raw x))
    {y z : Hy X4} (v : D.View y z) (b : Bool)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plate → E} (reg : Plate.Regular f) :
    NearStd 1 (f (plate b D.raw z)) (f (plate b g y)) :=
  (near_plate c v b).map (.const f) ((ok_raw h b v.hz).mono fun r => (reg _ r).continuousAt)

end

variable {D : Desk} {y z : Hy X4} {g : Hy Fabric}

/-! ### Raw view -/

theorem echo_rj1 {p : ℕ} {g : Fabric} (h : Echo p g) : Echo p (rj1 g) := by
  have e : Render.dilate ((2 : ℝ) ^ (p : ℤ)) g = g := funext h
  have e' := Render.rj1_dilate (a := (2 : ℝ) ^ (p : ℤ)) (by positivity) g
  rw [e] at e'
  exact congrFun e'.symm

theorem view (h : D.RawOK) (hy : fieldOfView y) (hz : fieldOfView z)
    (n : Glimpse D.P y z) : D.View y z where
  hy := hy
  hz := hz
  std := n.std
  phase := n
  J b := n.map (.const (putJac b)) (.of_forall (fun t => putJac_shift b t D.P))
    (.of_forall fun [_i : UIdx] => (contDiff_putJac b).continuous.continuousAt)
  X b := n.map (.const (lensX (putAt b))) (.of_forall (fun t => outX_shift b t D.P))
    (.of_forall fun [_i : UIdx] => (contDiff_outX b).continuous.continuousAt)
  H b := n.map (.const (lensH (putAt b))) (.of_forall (fun t => outH_shift b t D.P))
    (.of_forall fun [_i : UIdx] => (contDiff_outH b).continuous.continuousAt)
  rj1 b := by
    refine n.map (h.raw_std.map (fun g => rj1 g ∘ putAt b)) (h.echo_raw.mono ?_)
      ((h.cd_raw 1).mono ?_)
    · intro i e t
      rw [comp_apply, comp_apply, show D.P = shift D.p by rfl, putAt_dy]
      exact echo_rj1 e _
    · intro i c
      exact ((Render.rj1_isCd c (l := 0) le_rfl).contDiffAt (putAt_ne b z)).continuousAt.comp
        (contDiff_putAt b).continuous.continuousAt
  j1_outU b := by
    refine n.map (h.raw_std.map (fun g => j1 (outU b g)))
      (h.echo_raw.mono (fun e => j1_translate (outU_echo b e))) ?_
    filter_upwards [h.cd_raw 1, h.slice_raw, hz] with i c s hz
    have d := contDiffAt_outU (k := 1) (by decide) (s b z hz) (c.contDiffAt (putAt_ne b z))
    exact (j1_cd d (m := 0) le_rfl).continuousAt
  param b := by
    refine n.map (h.raw_std.map₂ h.dRaw_std
      (fun g d => outParam b d (-gau d g) (grav g))) ?_ ?_
    · filter_upwards [h.echo_raw, h.echo_dRaw, h.vac_raw] with i eg ed v
      have ea : Echo D.p (-gau D.dRaw D.raw) :=
        fun x => congrArg (-·) (gau_echo ed eg x)
      have ew : Echo D.p (grav D.raw) := v.symm ▸ (fun _ => rfl)
      exact outParam_echo b ed ea ew
    filter_upwards [h.cd_raw 2, h.cd_dRaw 1, h.good_raw] with i cg cd good
    have ca := (gau_isCd (k := 1) good cd cg).neg
    have cw := Render.grav_isCd (k := 0) good cg
    have nz := putAt_ne b z
    exact (contDiffAt_outParam (k := 0) (by decide) (cd.contDiffAt nz) (ca.contDiffAt nz)
      (cw.contDiffAt nz)).continuousAt

theorem find_view (h : D.RawOK) (hy : fieldOfView y) : ∃ z : Hy X4, D.View y z := by
  have hp : Ev (0 < D.P) := h.two_le_p.mono fun hp => shift_pos (by omega)
  obtain ⟨z, hz, n⟩ := Glimpse.find (h.p_std.map (fun p => shift p)) hp hy
  exact ⟨z, view h hy hz n⟩

/-! ### Warmth -/

theorem near_sliced {m u : Hy M} (hm : Ev (Sliced m))
    (n : NearStd 1 m u) (hs : Ev (u.IsSymm)) : Ev (Sliced u) := by
  have a := n.ev (.const (fun u => u.IsSymm → Sliced u)) (hm.mono fun h => h.eventually_symm)
  filter_upwards [a, hs] with i h hu using h hu

theorem sound {m u : Hy T} (hm : Ev (Sliced (mat m)))
    (n : NearStd 1 m u) :
    ‖u‖ ≲[lv] 1 ∧ Ev (Sliced (mat u)) ∧ Nondeg lv u := by
  have nm := n.map_const mat.continuous
  have nd := n.map_const mat.continuous.matrix_det
  exact ⟨n.bound_norm,
    near_sliced hm nm (.of_forall (isSymm_mat _)),
    (nd.order_one (hm.mono fun h => h.det_ne)).2⟩

theorem warm (h : D.RawOK) (c : ∀ x : Hy X4, Close lv (g x) (D.raw x)) :
    D.Warm g := by
  have cart {x : Hy X4} (hx : Ev (x ≠ 0)) :
      ∃ z : Hy T, NearStd 1 z (g x) ∧ Ev (Sliced (mat z)) := by
    obtain ⟨b, hb⟩ : ∃ b : Bool, Ev (x ∈ zone b 0.125) :=
      Bool.exists_bool.mpr (ev_or.mp (hx.mono fun h => Bool.exists_bool.mp (zone_cover h)))
    obtain ⟨y, hy⟩ := ev_exists.mp hb
    have a : fieldOfView y := hy.left.mono fun hy =>
      le_trans (show rad (sp y) ≤ 0.125 from hy) (by norm_num)
    obtain ⟨z, v⟩ := find_view h a
    exact ⟨_, ((near_plate c v b).snd).congr (hy.right.mono fun e => congrArg g e),
      h.good_raw.mono (fun good => good _ (putAt_ne b z))⟩
  have chart {y z : Hy X4} (v : D.View y z) (b : Bool) :
      NearStd 1 (gout b D.raw z) (gout b g y) :=
    (near_plate c v b).map_const
      ((mat.continuous.comp continuous_snd).pull continuous_fst.fst)
  have cut (b : Bool) : Ev (∀ y, rad (sp y) ≤ 0.139 → Sliced (gout b g y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨z, v⟩ := find_view h hy
    exact near_sliced ((ok_raw h b v.hz).mono fun s => s.2.2) (chart v b)
      (.of_forall (gout_symm ..))
  exact {
    near := c
    cart := cart
    good := ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      let ⟨_, n, s⟩ := cart hx
      (sound s n).2.1
    nondeg hx :=
      let ⟨_, n, s⟩ := cart hx
      (sound s n).2.2
    sound x hx _ q :=
      let ⟨_, n, s⟩ := cart hx
      sound s (Close.near (strict_one q) n)
    slice := ((cut false).and (cut true)).mono fun d => Bool.forall_bool.mpr d
    put v b := (near_plate c v b).snd
    gout := chart
    U v b := near_regular h c v b Plate.reg_code
    boundedM b _ hy :=
      let ⟨_, v⟩ := find_view h hy
      (near_regular h c v b Plate.reg_feed).bound_norm
    boundedLinv b _ hy :=
      let ⟨_, v⟩ := find_view h hy
      (near_regular h c v b Plate.reg_coatInv).bound_norm
  }

theorem shadow (h : D.RawOK) : D.ShadowReport where
  rawOK := h
  view := find_view h
  view_of_near hy hz n := view h hy hz (.of_near n)
  warm := warm h

/-! ### Gust lemma -/

def ray (b : Bool) (g : Fabric) (y : X4) (r : ℝ) : Ray :=
  ((j1 (putJac b) y, lensX (putAt b) y, g (putAt b y)), (r, r • rj1 g (putAt b y)))

section

variable {g₀ : Fabric} {b : Bool} {y₀ : X4}

theorem cd_code (hg : Sliced (gout b g₀ y₀)) :
    ContDiffAt ℝ ∞ (uncurry codeFiber) (putJac b y₀, g₀ (putAt b y₀)) :=
  codeFiber_cd contDiffAt_fst contDiffAt_snd hg

theorem via_ray (r : ℝ) (hg : Sliced (gout b g₀ y₀)) (cg : IsCd 1 g₀) :
    r • j1 (outU b g₀) y₀ = weightOut (ray b g₀ y₀ r) :=
  smul_j1_outU ((cg.contDiffAt (putAt_ne b y₀)).differentiableAt (by decide))
    ((contDiff_putAt b).differentiable (by decide) _)
    ((contDiff_putJac b).differentiable (by decide) _)
    ((cd_code hg).differentiableAt (by decide)) (putAt_ne b y₀) r

end

variable {B : Budget} {u : Hy Fabric} {r : Hy ℝ}

theorem close_weight_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : Hy E} :
    Close B (r • x) (r • y) ↔ r * ‖x - y‖ ≺[B] 1 := by
  simp only [Close, ← smul_sub, norm_smul, Real.norm_eq_abs]
  constructor <;> intro h <;> ugrow [h]

/-- Value transfer with no derivative information. -/
theorem close_code (h : D.RawOK) (l : lv ≤ B) (b : Bool) (hy : fieldOfView y)
    (wg : D.Warm g) (c : Close B (u (putAt b y)) (g (putAt b y))) :
    Close B (outU b u y) (outU b g y) := by
  obtain ⟨z, v⟩ := find_view h hy
  have n := near_plate wg.near v b
  have m : Close B (plate b u y) (plate b g y) := (Close.refl _).prod c
  exact m.map (f := Plate.code) l n ((ok_raw h b v.hz).mono fun s => Plate.reg_code _ s)

theorem near_ray (v : D.View y z) (b : Bool) {s : Hy ℝ} (ns : NearStd 1 s r)
    (n : NearStd 1 (rj1 D.raw (putAt b z)) (rj1 g (putAt b y))) :
    NearStd 1 (ray b D.raw z s) (ray b g y r) := by
  have j := Glimpse.map v.phase (.const (j1 (putJac b)))
    (.of_forall (j1_translate (fun t => putJac_shift b t D.P)))
    (.of_forall fun [_i : UIdx] =>
      (j1_cd (contDiff_putJac b).contDiffAt (m := ∞) (by decide)).continuousAt)
  exact (j.prod ((v.X b).prod n.fst)).prod
    (ns.prod ((ns.prod n).map_const (continuous_fst.smul continuous_snd)))

theorem ray_id (b : Bool) (hy : fieldOfView y) (wg : D.Warm g)
    (cg : Ev (IsCd 1 g)) :
    Ev (r • j1 (outU b g) y = weightOut (ray b g y r)) := by
  filter_upwards [wg.slice, cg, hy] with i s c hy using via_ray r (s b y hy) c

/-- Transfer of a gust condition, even at a higher budget than level one.
Assume the reference first jet itself is near its raw counterpart;
both metrics being compared may be rough. -/
theorem close_weight_code (h : D.RawOK) (l : lv ≤ B) (b : Bool) (v : D.View y z)
    (wg : D.Warm g) (wu : D.Warm u) (cg : Ev (IsCd 1 g)) (cu : Ev (IsCd 1 u))
    (n : NearStd 1 (rj1 D.raw (putAt b z)) (rj1 g (putAt b y))) (br : r ≲[lv] 1)
    (c : Close B (u (putAt b y)) (g (putAt b y)))
    (d : r * ‖rj1 u (putAt b y) - rj1 g (putAt b y)‖ ≺[B] 1) :
    r * ‖j1 (outU b u) y - j1 (outU b g) y‖ ≺[B] 1 := by
  have br' : ‖r‖ ≲[lv] 1 := by
    simp only [Real.norm_eq_abs]
    ugrow [br]
  obtain ⟨s, ns⟩ := NearStd.of_bounded br'
  have m : Close B (ray b u y r) (ray b g y r) :=
    ((Close.refl _).prod ((Close.refl _).prod c)).prod
      ((Close.refl _).prod (close_weight_iff.mpr d))
  have hc : Ev (ContDiffAt ℝ ∞ weightOut (ray b D.raw z s)) := by
    filter_upwards [h.slice_raw, v.hz] with i g hz using weightOut_cd (cd_code (g b z hz))
  have a := m.map l (near_ray v b ns n) hc
  exact close_weight_iff.mp ((Close.of_eq (ray_id b v.hy wu cu)).trans
    (a.trans (Close.of_eq (ray_id b v.hy wg cg)).symm))

end Shadow

/-!
## 4. Pricing chamber coefficients

First, with no metric at all, all chart frames are smooth and affordable
in ordinary chamber jets. These coefficients also suffice to control
the chamber parameters: note they are affine in Cartesian data, and
the derivative of the settings costs just one order. Use
`GBound.put`, which converts radius-scaled cylindrical costs to
ordinary chamber costs.

Now we reduce all the weather reports to pricing fading pairs:
* `raw_param`, `close`: a level-one fade comparison to raw
  implies near-standard comparison too.
* `weight_gust`, `gust`: use the shadow argument to place
  weights on chamber jets when gusts occur. If a weight is
  appreciable we also conclude the raw jet comparison. These
  conditions persist under fading.
* `of_fade`: it remains for the given desk to show `Fade`
  holds for any pair at negligible distance where one metric is
  warm and affordable. Such a pair generates comparison data
  for each of the chamber coefficients (`chamber`).
-/

section Aperture

variable {B : Budget} {η : Hy ℝ} {y : Hy X4}

def wicken (X : M) : M :=
  Real.sqrt |X.det| • X⁻¹

theorem via_X {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Bool) (hy : fieldOfView y) (f : M → E)
    (hf : ∀ X : M, X.det ≠ 0 → ContDiffAt ℝ ∞ f X) :
    AllJetAt lv 1 (fun z => f (lensX (putAt b) z)) y := by
  refine via_periodic hy zero_lt_one ?_ (contDiff_iff_contDiffAt.mpr ?_)
  · exact fun z => congrArg f (outX_shift b z 1)
  · exact fun z => (hf _ (outX_det b z)).fun_comp z (contDiff_outX b).contDiffAt

theorem wick_cost (b : Bool) (hy : fieldOfView y) :
    AllJetAt lv 1 (fun z => wicken (lensX (putAt b) z)) y :=
  via_X b hy wicken fun _ h =>
    (sqrt_abs_cd contDiffAt_id.matrix_det h).smul (contDiffAt_id.matrix_inv h)

theorem stress_cost (b : Bool) (hy : fieldOfView y) :
    AllJetAt lv 1 (fun z => stressMat (lensX (putAt b) z)) y :=
  via_X b hy stressMat fun _ h => stressMat_cd contDiffAt_id h

/-! ### Chamber parameters -/

section

variable {d' d a' a : VField}

theorem outS_sub (b : Bool) :
    outS b d' a' - outS b d a = fun z =>
      ((lensX (putAt b) z)ᵀ *ᵥ ((a' - a) ∘ putAt b) z,
        wicken (lensX (putAt b) z) *ᵥ ((d' - d) ∘ putAt b) z, 0) := by
  funext z
  simp [outS, lensS, pullS, wicken, Matrix.mulVec_sub, Matrix.smul_mulVec]

theorem outS_diff (b : Bool) (hd : IsCd 1 d) (ha : IsCd 1 a) (z : X4) :
    DifferentiableAt ℝ (outS b d a) z :=
  (contDiffAt_outS (by decide) (hd.contDiffAt (putAt_ne b z))
    (ha.contDiffAt (putAt_ne b z))).differentiableAt (by decide)

theorem param_affine (b : Bool) (w' w : Fabric)
    (hd' : IsCd 1 d') (ha' : IsCd 1 a')
    (hd : IsCd 1 d) (ha : IsCd 1 a) :
    outParam b d' a' w' - outParam b d a w = fun z =>
      (j1 (outS b d' a' - outS b d a) z, 0,
        stressMat (lensX (putAt b) z) *ᵥ ((w' - w) ∘ putAt b) z, 0) := by
  funext z
  refine Prod.ext ?_ (Prod.ext (sub_self _) (Prod.ext ?_ (sub_self _)))
  · exact Prod.ext rfl (funext fun _ => (pd_sub (outS_diff b hd' ha' z)
      (outS_diff b hd ha z)).symm)
  · exact (Matrix.mulVec_sub (stressMat (lensX (putAt b) z)) (w' (putAt b z)) _).symm

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cd_one {k : ℕ} {f : Hy (X4 → E)}
    (h : f ≲g[B, cdGauge (k + 1)] η) : Ev (IsCd 1 f) :=
  h.mem.mono fun m =>
    let ⟨_, c⟩ := m
    CdBall.isCd c |>.of_le (by simp)

theorem cd_one_of_sub {k : ℕ} {f' f : Hy (X4 → E)}
    (hd : f' - f ≲g[B, cdGauge (k + 1)] η) (h : Ev (IsCd 1 f)) :
    Ev (IsCd 1 f') := by
  filter_upwards [cd_one hd, h] with i d h
  exact sub_add_cancel f' f ▸ d.add h

theorem mv_cost {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (l : lv ≤ B) {k : ℕ} {f : Hy (X4 → E)} {g : Hy (X4 → F)}
    (hf : AllJetAt lv 1 f y) (hg : JetAt B k η g y) :
    JetAt B k η (fun z => L (f z) (g z)) y :=
  (JetAt.bilinear L ((hf k).mono_budget l) hg (.const k)).mono
    (.of_ev_eq (.of_forall (one_mul _)))

end

theorem within (hy : fieldOfView y) : Ev (rad (sp y) ≤ 0.16) :=
  hy.mono fun h => h.trans (by norm_num)

section

variable {k : ℕ} {d' d a' a : Hy VField} {w' w : Hy Fabric}

theorem param_sub (l : lv ≤ B) (cd : Ev (IsCd 1 d)) (ca : Ev (IsCd 1 a))
    (hd : d' - d ≲g[B, cdGauge (k + 1)] η)
    (ha : a' - a ≲g[B, cdGauge (k + 1)] η)
    (hw : w' - w ≲g[B, cdGauge k] η)
    (b : Bool) (hy : fieldOfView y) :
    JetAt B k η (outParam b d' a' w' - outParam b d a w) y := by
  have m := within hy
  have xt := via_X b hy Matrix.transpose (fun _ _ => contDiffAt_id.matrix_transpose)
  have xa := mv_cost mulVecB l xt (ha.put b m)
  have xd := mv_cost mulVecB l (wick_cost b hy) (hd.put b m)
  have s : JetAt B (k + 1) η (outS b d' a' - outS b d a) y := by
    simp only [outS_sub]
    exact xa.prodMk (xd.prodMk .zero)
  have xw := mv_cost mulVecB l (stress_cost b hy) (hw.put b m)
  refine ((cost_j1 (k := k) s).prodMk (.prodMk .zero (xw.prodMk .zero))).congr ?_
  filter_upwards [cd, ca, cd_one_of_sub hd cd, cd_one_of_sub ha ca]
    with i cd ca cd' ca'
  exact .of_forall (congrFun (param_affine b w' w cd' ca' cd ca))

theorem param (l : lv ≤ B) (hd : CdAll B d) (ha : CdAll B a) (hw : CdAll B w)
    (b : Bool) (hy : fieldOfView y) :
    AllJetAt B 1 (outParam b d a w) y := by
  have z : AllJetAt lv 1 (outParam b 0 0 0) y := by
    refine via_periodic hy (p := shift (↑(1 : ℕ))) (shift_pos (by decide)) ?_ ?_
    · exact outParam_echo b (p := 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact contDiff_iff_contDiffAt.mpr fun _ =>
        contDiffAt_outParam le_rfl contDiffAt_const contDiffAt_const contDiffAt_const
  intro k
  have dz : JetAt B k 1 (outParam b d a w - outParam b 0 0 0) y :=
    param_sub l (.of_forall .zero) (.of_forall .zero)
      ((hd _).congr (.of_forall (sub_zero _).symm))
      ((ha _).congr (.of_forall (sub_zero _).symm))
      ((hw _).congr (.of_forall (sub_zero _).symm)) b hy
  exact (dz.add ((z k).mono_budget l)).congr
    (.of_forall (.of_forall (fun _ => (sub_add_cancel _ _).symm)))

theorem later {a b : Hy ℝ} (ha : a ≺[B] 1) (hb : b ≺[B] 1) :
    ∃ c : Hy ℝ, c ≺[B] 1 ∧ a ≲[B] c ∧ b ≲[B] c :=
  (B.total a b).elim (fun h => ⟨b, hb, h, .refl _⟩) (fun h => ⟨a, ha, .refl _, h⟩)

theorem negligible_param (l : lv ≤ B) (cd : Ev (IsCd 1 d)) (ca : Ev (IsCd 1 a))
    (hd : d' - d ≺₀g[B, cdGauge (k + 1)] 1)
    (ha : a' - a ≺₀g[B, cdGauge (k + 1)] 1)
    (hw : w' - w ≺₀g[B, cdGauge k] 1)
    (b : Bool) (hy : fieldOfView y) :
    ∃ t : Hy ℝ, t ≺[B] 1 ∧ JetAt B k t (outParam b d' a' w' - outParam b d a w) y := by
  obtain ⟨_, D, d⟩ := hd
  obtain ⟨_, A, a⟩ := ha
  obtain ⟨_, W, w⟩ := hw
  obtain ⟨_, h, i, j⟩ := later (strict_one d) (strict_one a)
  obtain ⟨t, t₀, k₁, k₂⟩ := later h (strict_one w)
  exact ⟨t, t₀, param_sub l cd ca ⟨_, D, i.trans k₁⟩ ⟨_, A, j.trans k₁⟩ ⟨_, W, k₂⟩ b hy⟩

end

theorem frame : FrameReport where
  J b _ hy := via_periodic hy zero_lt_one (fun z => putJac_shift b z 1) (contDiff_putJac b)
  X b _ hy := via_X b hy id (fun _ _ => contDiffAt_id)
  H b _ hy := via_periodic hy zero_lt_one (fun z => outH_shift b z 1) (contDiff_outH b)
  Xinv b _ hy := via_X b hy (·⁻¹) (fun _ h => contDiffAt_id.matrix_inv h)
  stress b _ hy := stress_cost b hy
  stressInv b _ hy := via_X b hy (fun X => (stressMat X)⁻¹) fun _ h =>
    (stressMat_cd contDiffAt_id h).matrix_inv (stressMat_det h)
  param l hd ha hw b _ hy := param l hd ha hw b hy
  param_sub l _ cd ca hd ha hw b _ hy := param_sub l cd ca hd ha hw b hy
  param_tiny l cd hd ca ha hw b _ hy k :=
    let ⟨_, h, j⟩ := negligible_param l (cd_one (k := 0) (cd 1))
      (cd_one (k := 0) (ca 1)) (hd _) (ha _) (hw k) b hy
    ⟨j.cd, strict_trans j.bound h⟩
  param_close {B} {_ _ _ _} {w} l cd ca hd ha b _ hy := by
    have hw : w - w ≺₀g[B, cdGauge 0] 1 :=
      (cdGauge_valid 0).evValid.zero.congr (.of_forall (sub_self _).symm)
    obtain ⟨_, h, j⟩ := negligible_param l cd ca hd ha hw b hy
    exact strict_trans j.val h

/-! ### Low jets and gusts -/

variable {D : Desk} {G H : Hy Fabric} {R : Bool → Hy (X4 → ℝ)}

theorem sub_level (h : D.RawOK) : lv ≤ Budget.subpow 0 D.K := by
  refine le_trans ?_ (h.huge.subpow_anti (Nat.zero_le _))
  rintro x ⟨_, s, b⟩
  exact (Budget.subpow 1 D.K).down (b.mono fun b => b.trans (le_abs_self _))
    (s.subpow_ok _)

theorem poly_level (h : D.RawOK) : lv ≤ Budget.poly 0 D.K :=
  (sub_level h).trans (Budget.subpow_le_poly ..)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rj1_norm {f g : X4 → E} {r : ℝ}
    (hf : IsCd 1 f) (hg : IsCd 1 g) (c : CdBall 1 (f - g) r) (x : X4) :
    ‖rj1 f x - rj1 g x‖ ≤ r := by
  refine max_le (c.eval x) ((pi_norm_le_iff_of_nonneg c.nonneg).mpr fun i => ?_)
  change ‖(rpd i f - rpd i g) x‖ ≤ _
  rw [← rpd_sub i hf hg]
  by_cases hx : x = 0
  · rw [hx, rpd_at_zero, norm_zero]
    exact c.nonneg
  have d := cnorm_rpd i (k := 0) c.isCd hx
  rw [cnorm_zero, pow_zero, jnorm_zero, rad_dir hx, norm_one, one_mul, one_mul] at d
  exact d.trans (c.bound hx)

variable {f g u : Hy (X4 → E)} {j : ℕ}

theorem at_close (h : f - g ≺₀g[B, cdGauge j] 1) (x : Hy X4) :
    Close B (f x) (g x) :=
  let ⟨_, c, s⟩ := h
  strict_trans (.of_le (.of_forall (norm_nonneg _)) (c.mono fun c => CdBall.eval c x))
    (strict_one s)

theorem cdAll_one (h : CdAll B f) : Ev (IsCd 1 f) :=
  cd_one (k := 0) (h 1)

theorem rj1_close (hf : Ev (IsCd 1 f)) (hg : Ev (IsCd 1 g))
    (h : f - g ≺₀g[B, cdGauge 1] 1) (x : Hy X4) :
    Close B (rj1 f x) (rj1 g x) := by
  obtain ⟨_, c, s⟩ := h
  refine strict_trans (.of_le (.of_forall (norm_nonneg _)) ?_) (strict_one s)
  filter_upwards [hf, hg, c] with i hf hg c using rj1_norm hf hg c x

theorem tiny_trans (h : u - f ≺₀g[B, cdGauge j] 1) (k : f - g ≺₀g[B, cdGauge j] 1) :
    u - g ≺₀g[B, cdGauge j] 1 :=
  ((cdGauge_valid j).evValid.add h k).congr (.of_forall (sub_add_sub_cancel ..))

theorem cost_of_tiny (h : CdAll B f) (d : CdTiny B (u - f)) :
    CdAll B u :=
  fun j => ((cdGauge_valid j).evValid.add (d j).bound (h j)).congr
    (.of_forall (sub_add_cancel ..))

theorem cdNeg (h : CdAll B f) : CdAll B (-f) :=
  fun j => (cdGauge_valid j).evValid.neg (h j)

theorem tinyNeg (h : CdTiny B (f - g)) : CdTiny B (-f - -g) :=
  fun j => ((cdGauge_valid j).evValid.neg (h j)).congr
    (.of_forall (neg_sub' ..))

end

theorem raw_rj1 (f : D.Fade lv G D.raw) (x : Hy X4) :
    Close lv (rj1 G x) (rj1 D.raw x) :=
  rj1_close (cdAll_one f.left.cost) (cdAll_one f.right.cost) (f.cost 1) x

theorem raw_j1 (f : D.Fade lv G D.raw) (b : Bool) (hy : fieldOfView y) :
    Close lv (j1 (outU b G) y) (j1 (outU b D.raw) y) :=
  close_j1_of_tiny (f.outU b hy) (f.left.outU b hy) (f.right.outU b hy)

theorem raw_param (r : D.FilmReport) (f : D.Fade lv G D.raw)
    (b : Bool) (hy : fieldOfView y) :
    Close lv (outParam b D.d (-gau D.d G) (grav G) y)
      (outParam b D.dRaw (-gau D.dRaw D.raw) (grav D.raw) y) :=
  close_of_tiny (frame.param_tiny le_rfl r.dRaw r.d_near
    (cdNeg (r.raw.gau r.dRaw)) (tinyNeg (f.gau r.dRaw r.d_near)) f.grav b hy)

theorem close (r : D.FilmReport) : D.CloseReport where
  rj1_base v b := (raw_rj1 r.fade_base _).near (v.rj1 b)
  j1_outU_base v b := (raw_j1 r.fade_base b v.hy).near (v.j1_outU b)
  param_base v b := (raw_param r r.fade_base b v.hy).near (v.param b)
  rj1_exact v b := (raw_rj1 r.fade_exact _).near (v.rj1 b)
  j1_outU_exact v b := (raw_j1 r.fade_exact b v.hy).near (v.j1_outU b)
  param_exact v b := (raw_param r r.fade_exact b v.hy).near (v.param b)

theorem warm_gust (h : D.RawOK) (r : D.FilmReport) (g : D.GustLow G R) :
    D.Warm G :=
  (shadow h).warm fun x =>
    Close.trans (strict_mono (at_close g.close x) (sub_level h)) (r.base.near x)

/-- Weight estimate. We allow reducing the weight at this point; thus
lower estimates can be used even without upper estimates. -/
theorem weight_gust (h : D.RawOK) (r : D.FilmReport) (g : D.GustLow G R)
    (b : Bool) (hy : fieldOfView y) {a : Hy ℝ} (ha : a ≲[lv] 1) (hr : a ≲[lv] R b y) :
    a * ‖j1 (outU b G) y - j1 (outU b D.base) y‖ ≺[Budget.subpow 0 D.K] 1 := by
  obtain ⟨z, v⟩ := (shadow h).view hy
  have l := sub_level h
  exact close_weight_code h l b v r.base.toWarm (warm_gust h r g)
    (cdAll_one r.base.cost) g.cd ((close r).rj1_base v b) ha (at_close g.close _)
    (strict_trans ((hr.mono l).mul .rfl) (g.weight b y hy))

theorem remove_weight {x r : Hy ℝ} (hx : r * x ≺[B] 1) (hr : 1 ≲[B] r) :
    x ≺[B] 1 := by
  have := strict_trans (hr.mul .rfl) hx
  simpa only [one_mul] using this

theorem add_weight {x r : Hy ℝ} (hx : x ≺[B] 1) (hr : r ≲[B] 1) :
    r * x ≺[B] 1 :=
  strict_trans ((hr.mul .rfl).trans (.of_ev_eq (.of_forall (one_mul _)))) hx

theorem gust_transfer (h : D.RawOK) (c : Cover R) (g : D.GustLow G R)
    (e : Ev (Echo D.p H)) (t : H - G ≺₀g[Budget.subpow 0 D.K, cdGauge 1] 1) :
    D.GustLow H R := by
  have cd := cd_one_of_sub (k := 0) t.bound g.cd
  refine ⟨e, cd, tiny_trans (t.map ?_) g.close, fun b y hy => ?_⟩
  · exact .of_forall fun _ m => CdBall.lower m (Nat.zero_le _)
  have w := add_weight (rj1_close cd g.cd t (putAt b y)) ((c b y).mono (sub_level h))
  exact close_weight_iff.mp ((close_weight_iff.mpr w).trans
    (close_weight_iff.mpr (g.weight b y hy)))

theorem gust (h : D.RawOK) (r : D.FilmReport) : D.GustReport where
  warm_gust := warm_gust h r
  gust g := r.film (warm_gust h r g.toGustLow) (poly_level h) g.poly
  close g b _ hy := close_code h (sub_level h) b hy r.base.toWarm (at_close g.close _)
  weight c g b _ hy := weight_gust h r g b hy (c b _) .rfl
  rj1_raw g b y hy hr :=
    Close.trans (remove_weight (strict_mono (g.weight b y hy) (sub_level h)) hr)
      (raw_rj1 r.fade_base _)
  j1_outU_raw g b _ hy hr :=
    Close.trans (remove_weight (strict_mono (weight_gust h r g b hy .rfl hr)
      (sub_level h)) .rfl) (raw_j1 r.fade_base b hy)
  gustLow_transfer := gust_transfer h
  gust_transfer c g e n :=
    ⟨gust_transfer h c g.toGustLow e ((n 1).little_mono (Budget.subpow_le_poly ..)),
     cost_of_tiny g.poly n⟩
  dew_transfer g d n :=
    tiny_trans (((r.fade g n).gau_same g.d 1).little_mono (Budget.subpow_le_poly ..)) d

theorem report (h : D.RawOK) (r : D.FilmReport) : D.Report where
  toFrameReport := frame
  toShadowReport := shadow h
  toFilmReport := r
  toCloseReport := close r
  toGustReport := gust h r

/-! ### Generating the films -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (X4 → E)}

theorem price_std (h : D.RawOK)
    (s : Std 1 f) (e : Ev (Echo D.p f)) (c : ∀ j : ℕ, Ev (IsCd j f)) :
    CdAll lv f := by
  intro j
  obtain ⟨r, sr, m⟩ := (s.map (fun f r => cdGauge j f r)).ev_exists.mp (by
    filter_upwards [e, h.two_le_p, c j] with i e p d using e.cd_mem (by omega) d)
  exact ⟨_, m, sr.level_bound⟩

/-- Cylinder-side pair: the two fields are affordable with
negligible difference (all ordinary orders). -/
structure Pair (B : Budget) (f g : Hy (X4 → E)) : Prop where
  right : CdAll B g
  diff : CdTiny B (f - g)

theorem Pair.refl (hf : CdAll B f) : Pair B f f :=
  ⟨hf, fun j => (cdGauge_valid j).evValid.zero.congr (.of_forall (sub_self _).symm)⟩

theorem Pair.left (h : Pair B f g) : CdAll B f :=
  cost_of_tiny h.right h.diff

end

theorem cost_dRaw (h : D.RawOK) : CdAll lv D.dRaw :=
  price_std h h.dRaw_std h.echo_dRaw h.cd_dRaw

theorem cost_d (h : D.RawOK) : CdAll lv D.d :=
  cost_of_tiny (cost_dRaw h) h.d_near

theorem pair_warm (h : D.RawOK) (w : D.Warm G) (l : lv ≤ B) (p : Pair B H G) :
    D.Warm H :=
  (shadow h).warm fun x => Close.trans (strict_mono (at_close (p.diff 0) x) l) (w.near x)

theorem of_fade (h : D.RawOK)
    (mk : ∀ {B} {H G : Hy Fabric}, D.Warm G → lv ≤ B → Pair B H G → D.Fade B H G) :
    D.Report := by
  have w : D.Warm D.raw := (shadow h).warm fun _ => Close.refl _
  have c := price_std h h.raw_std h.echo_raw h.cd_raw
  have e := mk w le_rfl ⟨c, h.exact_near⟩
  have l := poly_level h
  have t : CdTiny lv (D.base - D.raw) :=
    fun j => tiny_trans ((h.base_negl j).little_mono l) (e.cost j)
  have b := mk w le_rfl ⟨c, t⟩
  exact report h {
    dRaw := cost_dRaw h
    d := cost_d h
    d_near := h.d_near
    film w l c := (mk w l (.refl c)).right
    enlarge f m := (mk f.toWarm (f.level.trans m) (.refl fun j => (f.cost j).mono m)).right
    fade f t := mk f.toWarm f.level ⟨f.cost, t⟩
    raw := e.right
    exact := e.left
    base := b.left
    fade_base := b
    fade_exact := e
    fade_negl := mk e.left.toWarm l ⟨fun j => (e.left.cost j).mono l, h.base_negl⟩
  }

/-! ### Chamber shots -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jets at a chamber point, within budget, negligibly different. -/
structure Shot (B : Budget) (f g : Hy (X4 → E)) (y : Hy X4) : Prop where
  right : AllJetAt B 1 g y
  diff : JetTinyAt B (f - g) y

/-- All chamber coefficients are read off the plate, which is stably
near an admissible raw plate. -/
theorem chamber (h : D.RawOK) (w : D.Warm G) (l : lv ≤ B) (p : Pair B H G)
    {q : Plate → E} (hq : Plate.Regular q) (b : Bool) (hy : fieldOfView y) :
    Shot B (q ∘ plate b H) (q ∘ plate b G) y := by
  obtain ⟨z, v⟩ := (shadow h).view hy
  have n := near_plate w.near v b
  have hc := (ok_raw h b v.hz).mono (hq _)
  have claim (k : ℕ) : ∃ a : Hy ℝ, a ≺[B] 1 ∧
      PairAt B k a (q ∘ plate b H) (q ∘ plate b G) y y := by
    obtain ⟨a, m, t⟩ := p.diff k
    have s := strict_one t
    have d : H - G ≲g[B, cdGauge k] a := .of_ball m
    have r : PairAt B k a (H ∘ putAt b) (G ∘ putAt b) y y :=
      .of_right ((p.right k).put b (within hy)) ((B.total a 1).resolve_right s)
        (d.put b (within hy))
    have j := ((frame.J b hy).prodMk (frame.X b hy)).mono_budget l
    have u : PairAt B k a (plate b H) (plate b G) y y :=
      (PairAt.refl (j k)).prodMk r
    exact ⟨a, s, u.comp_left (halo_chord l n hc s u.val k)⟩
  exact {
    right k := let ⟨_, _, c⟩ := claim k; c.right
    diff k := let ⟨_, s, c⟩ := claim k; ⟨c.sub_jet.cd, strict_trans c.sub_jet.bound s⟩
  }

end

end Aperture

/-!
## 5. Cartesian price control and generation of fading films

Composition in Cartesian settings, using room estimates at all
Sobolev orders. The point of 'fade' is to work with *pairs* of fields,
affordable (all cylindrical derivative orders) with tiny difference.
All operations on the metrics of interest preserve such pairs. This
builds the Fade API and, diagonally, Film too.
-/

section Fade

open Outward.Exact Micro
open Render (gravLin divert)
open scoped Render.ModuleShortcut Outward.Exact.FDShortcut

attribute [local irreducible] GBound

variable {D : Desk} {B : Budget}

namespace Pair

variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : Hy (X4 → E)}

theorem affordable (p : Pair B f g) (s : ℕ) : g ≲g[B, h4 s] 1 :=
  (p.right s).cd_loc

theorem tiny (p : Pair B f g) (s : ℕ) : f - g ≺₀g[B, h4 s] 1 :=
  (p.diff s).cd_loc

theorem add {f' g' : Hy (X4 → E)} (p : Pair B f g) (p' : Pair B f' g') :
    Pair B (f + f') (g + g') where
  right j := (cdGauge_valid j).evValid.add (p.right j) (p'.right j)
  diff j := ((cdGauge_valid j).evValid.add (p.diff j) (p'.diff j)).congr
    (.of_forall (add_sub_add_comm ..).symm)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem of_rooms (h : ∀ s : ℕ, 4 ≤ s → g ≲g[B, h4 s] 1 ∧ f - g ≺₀g[B, h4 s] 1) :
    Pair B f g where
  right j := (h (j + 4) (by omega)).1.h4_cd (by omega)
  diff j := (h (j + 4) (by omega)).2.h4_cd (by omega)

theorem prod {f' g' : Hy (X4 → F)} (p : Pair B f g) (p' : Pair B f' g') :
    Pair B (fun x => (f x, f' x)) (fun x => (g x, g' x)) :=
  of_rooms fun s _ =>
    ⟨(p.affordable s).loc_prod (p'.affordable s), (p.tiny s).loc_prod (p'.tiny s)⟩

theorem direction : Pair B dir dir :=
  .refl fun j => (h4_dir (j + 3)).h4_cd le_rfl

variable [DilationAPI]

theorem jet (p : Pair B f g) : Pair B (rj1 f) (rj1 g) :=
  of_rooms fun _ hs =>
    ⟨(p.affordable _).h4_rj1 hs,
      (runs_rj1 hs).diff h4_ev (p.tiny _) (p.affordable _).mem⟩

theorem compose [TorBoxAPI] (p : Pair B f g) {q : Hy (E → F)}
    (h : ∀ x : Hy X4, Ev (x ≠ 0) → ∀ y : Hy E, ‖y‖ ≲[B] 1 →
      Haze B y (g x) → AllJetAt B 1 q y) :
    Pair B (brew q f) (brew q g) :=
  of_rooms fun s hs =>
    have st : Steep B s q g :=
      ⟨hs, p.affordable s, fun x hx y hy =>
        h x hx y (hy.bound ((p.affordable s).h4_eval hs x)) hy⟩
    ⟨st.bound, st.near (p.tiny s)⟩

end Pair

/-! ### Fade pairs -/

structure Scene (D : Desk) (B : Budget) (H G : Hy Fabric) : Prop where
  warm : D.Warm G
  level : lv ≤ B
  pair : Pair B H G

namespace Scene

variable {G H : Hy Fabric} (r : Scene D B H G)
include r

theorem sound {x : Hy X4} (hx : Ev (x ≠ 0)) : Sound B (G x) :=
  fun y hy => r.warm.sound x hx y (.inr (strict_mono (strict_one hy) r.level))

theorem nondeg {x : Hy X4} (hx : Ev (x ≠ 0)) {y : Hy T} (hy : Haze B y (G x)) :
    Nondeg B y :=
  ((r.sound hx).shift hy).up r.level

theorem health (s : ℕ) : Health B s G := ⟨r.level, r.pair.affordable s, r.sound⟩

variable {d' d c' c : Hy VField} {k h : Hy Fabric}
variable [DilationAPI] [TorBoxAPI]

theorem pair_gau (p : Pair B d' d) :
    Pair B (gau d' H) (gau d G) :=
  (p.prod r.pair.jet).compose (q := fun y => gaugeFiber y.1 y.2)
    fun _ hx _ b n => gaugeFiber_all b (r.nondeg hx n.snd.fst)

theorem pair_cut (p : Pair B d' d) (q : Pair B c' c) :
    Pair B (cut d' H c') (cut d G c) :=
  (Pair.direction.prod (p.prod (r.pair.prod q.jet))).compose
    (q := fun y => cutFiber y.1 y.2.1 y.2.2.1 y.2.2.2)
    fun _ hx _ b n => cutFiber_all b (r.nondeg hx n.snd.snd.fst)

theorem pair_lin (p : Pair B d' d) (q : Pair B k h) :
    Pair B (lin d' H k) (lin d G h) := by
  refine ((p.prod r.pair.jet).prod q.jet).compose
    (q := fun y => fderiv ℝ (gaugeFiber y.1.1) y.1.2 y.2)
    fun _ hx y b n => ?_
  have w := AllJetAt.id b
  have c := gaugeFiber_fderiv_all w.fst.val (r.nondeg hx n.fst.snd.fst)
  exact ((w.fst.comp_left c).clm_apply w.snd).mono (.const _)

variable [Render.Gravity.UltraAPI]

theorem pair_chr : Pair B (gamma H) (gamma G) :=
  Pair.of_rooms fun _ hs =>
    ⟨(r.health _).gamma_bound hs, (r.health _).gamma_shift hs (r.pair.tiny _)⟩

theorem pair_grav : Pair B (grav H) (grav G) :=
  Pair.of_rooms fun _ hs =>
    ⟨(r.health _).grav_bound hs, (r.health _).grav_shift hs (r.pair.tiny _)⟩

theorem pair_gravLin (p : Pair B k h) :
    Pair B (gravLin H k) (gravLin G h) :=
  Pair.of_rooms fun s hs =>
    have t := r.health (s + 2)
    have m := t.runs_gravLin hs
    have d := t.gravLin_shift hs (r.pair.tiny _) (p.left (s + 2)).cd_loc
    have e := m.diff h4_ev (p.tiny _) (p.affordable _).mem
    ⟨m.bound (p.affordable _), (d.h4_add e).congr (.of_forall (sub_add_sub_cancel ..))⟩

theorem pair_divert (p : Pair B k h) :
    Pair B (divert H k) (divert G h) :=
  Pair.of_rooms fun s hs =>
    have t := r.health (s + 1)
    have m := t.runs_divert hs
    have d := t.divert_shift hs (r.pair.tiny _) (p.left s).cd_loc
    have e := m.diff h4_ev (p.tiny _) (p.affordable _).mem
    ⟨m.bound (p.affordable _), (d.h4_add e).congr (.of_forall (sub_add_sub_cancel ..))⟩

theorem pair_band (p : Pair B d' d) (q : Pair B k h) :
    Pair B (band d' H k) (band d G h) :=
  (r.pair_gravLin q).add (r.pair_cut p (r.pair_lin p q))

/-! ### Producing films -/

theorem film (a : D.RawOK) : D.Film B G where
  toWarm := r.warm
  level := r.level
  cost := r.pair.right
  grav := r.pair_grav.right
  gravLin p := (r.pair_gravLin (.refl p)).right
  divert p := (r.pair_divert (.refl p)).right
  chr := r.pair_chr.right
  gau p := (r.pair_gau (.refl p)).right
  cut p q := (r.pair_cut (.refl p) (.refl q)).right
  lin p q := (r.pair_lin (.refl p) (.refl q)).right
  band p q := (r.pair_band (.refl p) (.refl q)).right
  d := fun j => (cost_d a j).mono r.level
  outU b _ hy := (chamber a r.warm r.level r.pair Plate.reg_code b hy).right
  L b _ hy := (chamber a r.warm r.level r.pair Plate.reg_coat b hy).right
  «M» b _ hy := (chamber a r.warm r.level r.pair Plate.reg_feed b hy).right
  Linv b _ hy := (chamber a r.warm r.level r.pair Plate.reg_coatInv b hy).right
  Minv b _ hy := (chamber a r.warm r.level r.pair Plate.reg_feedInv b hy).right
  A b _ hy := (chamber a r.warm r.level r.pair Plate.reg_symb b hy).right

theorem fade (a : D.RawOK) : D.Fade B H G where
  left := film ⟨pair_warm a r.warm r.level r.pair, r.level, .refl r.pair.left⟩ a
  right := r.film a
  cost := r.pair.diff
  grav := r.pair_grav.diff
  gravLin p t := (r.pair_gravLin ⟨p, t⟩).diff
  divert p t := (r.pair_divert ⟨p, t⟩).diff
  chr := r.pair_chr.diff
  gau_same p := (r.pair_gau (.refl p)).diff
  gau p t := (r.pair_gau ⟨p, t⟩).diff
  cut p t q u := (r.pair_cut ⟨p, t⟩ ⟨q, u⟩).diff
  lin p t q u := (r.pair_lin ⟨p, t⟩ ⟨q, u⟩).diff
  band p t q u := (r.pair_band ⟨p, t⟩ ⟨q, u⟩).diff
  outU b _ hy := (chamber a r.warm r.level r.pair Plate.reg_code b hy).diff
  L b _ hy := (chamber a r.warm r.level r.pair Plate.reg_coat b hy).diff
  «M» b _ hy := (chamber a r.warm r.level r.pair Plate.reg_feed b hy).diff
  Linv b _ hy := (chamber a r.warm r.level r.pair Plate.reg_coatInv b hy).diff
  Minv b _ hy := (chamber a r.warm r.level r.pair Plate.reg_feedInv b hy).diff
  A b _ hy := (chamber a r.warm r.level r.pair Plate.reg_symb b hy).diff

end Scene

/-- Coefficient reports at arbitrary stations, including
comparisons of the normalized Cartesian and chamber equations. -/
public theorem makeAPI [DilationAPI] [TorBoxAPI] [Render.Gravity.UltraAPI] : WeatherAPI where
  report h := of_fade h fun w l p => Scene.fade ⟨w, l, p⟩ h
  frame := frame
  gaugeFiber_all := gaugeFiber_all
  gaugeFiber_fderiv_all := gaugeFiber_fderiv_all
  cutFiber_all := cutFiber_all

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Weather.makeAPI

end Fade

/-!
## 6. Warp and material

Room prices admit estimates for metrics moving through negligible distances
in a single order. This gives the nearby-metric estimates of Material.
-/

section Textile

open Outward.Exact Micro
open scoped Render.ModuleShortcut Outward.Exact.FDShortcut

/-! ### Carrier for threading

Threading a matrix-valued coefficient looks nonlocal in the metric,
but is pointwise: the Cartesian metric is called at the very point in
question. To express it as composition with this metric globally, we
also use a carrier, smooth fields that contain the frame where needed.
Scale by the carrier cutoff, evaluate the chamber coefficient using
frames divided by this scale. This can lead to invalid frames, but
threading vanishes where the carrier scale is near zero.
-/

abbrev FilmBox := ℝ × M × M

def frames (b : Bool) (y : X4) :=
  (putJac b y, lensX (putAt b) y)

def carrier (b : Bool) (x : X4) : FilmBox :=
  threadLevel b x • ((1 : ℝ), frames b (getAt b x))

def stock (b : Bool) (G : Fabric) (x : X4) :=
  (carrier b x, G x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extend (q : Plate → E) (p : FilmBox × T) :=
  Real.smoothTransition (2 * p.1.1 - 1) • q ((p.1.1)⁻¹ • p.1.2, p.2)

variable {q : Plate → E}

theorem extend_cd_zero {p : FilmBox × T} (h : p.1.1 = 0) :
    ContDiffAt ℝ ∞ (extend q) p := by
  have c : ContinuousAt (fun p : FilmBox × T => 2 * p.1.1 - 1) p :=
    (continuousAt_const.mul continuousAt_fst.fst).sub continuousAt_const
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [c.eventually (gt_mem_nhds (show 2 * p.1.1 - 1 < 0 by rw [h]; norm_num))]
    with y hy
  rw [extend, Real.smoothTransition.zero_of_nonpos hy.le, zero_smul]

def pad (p : ℝ × Plate) : FilmBox × T := ((p.1, p.1 • p.2.1), p.2.2)

theorem extend_cd (hq : Plate.Regular q) (c : ℝ) (p : Plate) (hp : p.ok) :
    ContDiffAt ℝ ∞ (extend q) (pad (c, p)) := by
  by_cases hc : c = 0
  · exact extend_cd_zero hc
  let z := pad (c, p)
  have m : Plate.ok ((z.1.1)⁻¹ • z.1.2, z.2) := by
    change Plate.ok (c⁻¹ • c • p.1, p.2)
    rwa [inv_smul_smul₀ hc]
  have i : ContDiffAt ℝ ∞ (fun w => w) z := contDiffAt_id
  have r := ((i.fst.fst.inv hc).smul i.fst.snd).prodMk i.snd
  have t := (contDiffAt_const (c := (2:ℝ))).mul i.fst.fst |>.sub (contDiffAt_const (c := (1:ℝ)))
  exact (Real.smoothTransition.contDiffAt.fun_comp z t).smul ((hq _ m).fun_comp z r)

def take (b : Bool) (q : Plate → E) (G : Fabric) :=
  thread b (q ∘ plate b G)

section

variable (b : Bool)

theorem take_eq (q : Plate → E) (G : Fabric) :
    take b q G = brew (extend q) (stock b G) := by
  funext x
  unfold take thread threadCut brew
  by_cases h : threadLevel b x = 0
  · have e := Real.smoothTransition.zero_of_nonpos (show 2 * threadLevel b x - 1 ≤ 0 by
      rw [h]; norm_num)
    rw [e, zero_smul]
    by_cases hx : x = 0
    · rw [hx, puncture_at_zero]
    rw [puncture_eq _ hx]
    simp only [extend, stock, carrier, Prod.smul_fst, smul_eq_mul, mul_one, e, zero_smul]
  · have m := threadLevel_support b h
    have hx : x ≠ 0 := zone_subset m
    rw [puncture_eq _ hx]
    simp only [comp_apply, plate, putAt_getAt (zone_port m), extend, stock, carrier,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, inv_smul_smul₀ h, frames]

theorem period_plate {G : Fabric} {p : ℕ} (h : Echo p G) :
    Periodic (plate b G) (tx (shift p) 0) := by
  intro y
  simp only [plate, putJac_shift, outX_shift, putAt_dy, h (putAt b y)]

theorem echo_take {G : Fabric} {p : ℕ} (h : Echo p G) :
    Echo p (take b q G) :=
  thread_echo b fun y _ => congrArg q (period_plate b h y)

end

variable {D : Desk} {B : Budget} {G : Hy Fabric}

theorem sees {y : Hy X4} (h : Ev (rad (sp y) ≤ 0.1385)) : fieldOfView y :=
  h.mono fun h => h.trans (by norm_num)

theorem carrier_cost (b : Bool) : CdAll lv (carrier b) :=
  fun j => GBound.thread_level b (u := fun y => (1, frames b y))
    fun _ hy => .prodMk (.const (.const _))
      (.prodMk (frame.J b (sees hy) j) (frame.X b (sees hy) j))

theorem level_std (b : Bool) (x : Hy X4) :
    ∃ c : Hy ℝ, NearStd 1 c (threadLevel b x) := by
  have m : Ev (threadLevel b x ∈ Icc (0 : ℝ) 1) := by
    refine .of_forall ?_
    intro
    by_cases h : x ∈ port b
    · rw [threadLevel, indicator_of_mem h]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [threadLevel, indicator_of_notMem h]
      exact left_mem_Icc.mpr zero_le_one
  obtain ⟨c, -, n⟩ := NearStd.of_compact (k := 1) (.const _)
    (.of_forall fun [_i : UIdx] => isCompact_Icc) m
  exact ⟨c, n⟩

/-- Affordability of the extension function all the way out to the
level-one halo of a stock value. -/
theorem halo (h : D.RawOK) (w : D.Warm G) (b : Bool) (hq : Plate.Regular q)
    {x : Hy X4} (hx : Ev (x ≠ 0)) (v : Hy (FilmBox × T))
    (hv : Close lv v (stock b G x)) :
    AllJetAt lv 1 (extend q) v := by
  rcases ev_or.mp (.of_forall (eq_or_ne (threadLevel b x) 0)) with m | m
  · obtain ⟨z, n, -⟩ := w.cart hx
    have k : Ev (0 = carrier b x) := m.mono fun e => by rw [carrier, e, zero_smul]
    have n₀ : NearStd 1 (0 : Hy FilmBox) (carrier b x) := (NearStd.refl (.const 0)).congr k
    exact via_halo (hv.near (n₀.prod n)) (.of_forall fun [_i : UIdx] => extend_cd_zero rfl)
  · obtain ⟨c, n⟩ := level_std b x
    have ma := m.mono fun e => mem_zone.mp (threadLevel_support b e)
    obtain ⟨z, t⟩ := (shadow h).view (sees ma.right)
    have eq : Ev (pad (threadLevel b x, plate b G (getAt b x)) = stock b G x) :=
      ma.left.mono fun hp => by
        simp [pad, plate, putAt_getAt hp, stock, carrier, frames]
    have cp : Continuous pad :=
      (continuous_fst.prodMk (continuous_fst.smul continuous_snd.fst)).prodMk
        continuous_snd.snd
    have ns := ((n.prod (near_plate w.near t b)).map_const cp).congr eq
    exact via_halo (hv.near ns) ((ok_raw h b t.hz).mono fun m => extend_cd hq c _ m)

/-! ### Warp -/

variable {g g' : Hy Fabric} {s : ℕ} {p : Hy ℕ}

theorem low_take (h : D.RawOK) (w : D.Warm G) (b : Bool) (hq : Plate.Regular q)
    (x : Hy X4) : ‖take b q G x‖ ≲[lv] 1 := by
  simp only [take_eq, brew]
  rcases ev_or.mp (.of_forall (eq_or_ne x 0)) with e | ne
  · refine (Budget.Bound.of_ev_eq ?_).trans (.const 0)
    exact e.mono fun e => by rw [e, puncture_at_zero, norm_zero]
  · refine (Budget.Bound.of_ev_eq ?_).trans (halo h w b hq ne _ (.refl _)).val
    exact ne.mono fun ne => congrArg norm (puncture_eq _ ne)

attribute [local irreducible] GBound

theorem stock_sub (b : Bool)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {a : Hy ℝ}
    (d : GBound R (room p univ s) (g - g') a) :
    GBound R (h4 s) (stock b g - stock b g') a := by
  have ht : GBound R (h4 (E := FilmBox) s) 0 a := .h4_zero
  exact (ht.loc_prod d.room_loc).congr (.of_forall (funext fun _ =>
    Prod.ext (sub_self _).symm rfl))

theorem steep_stock (h : D.RawOK) (f : D.Film B G) (hs : 4 ≤ s)
    (b : Bool) (hq : Plate.Regular q) :
    Steep B s (extend q) (stock b G) where
  order := hs
  cost := ((carrier_cost b s).cd_loc.mono f.level).loc_prod (f.cost s).cd_loc
  halo _ hx y hy :=
    (halo h f.toWarm b hq hx y (strict_mono (strict_one hy) f.level)).mono_budget f.level

theorem move_echo (e : Ev (Echo p G)) (m : SmallMove B p G s g) :
    Ev (Echo p g) := by
  filter_upwards [e, (room_gbound.mp m).1] with _ e d x
  exact sub_left_inj.mp (show g _ - G x = g x - G x by simpa only [Pi.sub_apply, e x] using d x)

theorem no_move : SmallMove B p G s G := by
  simp only [SmallMove, sub_self]
  exact room_evValid.zero

section

variable [DilationAPI] [TorBoxAPI] [FiniteDimensional ℝ E]
variable (h : D.RawOK) (f : D.Film B G) (e : Ev (Echo D.p G))
variable (b : Bool) (hq : Plate.Regular q)
include h f e hq

theorem shift_take (hs : 4 ≤ s) (m : SmallMove B D.p G s g) :
    take b q g ≲g[B, room D.p univ s] 1 := by
  refine room_gbound.mpr ⟨(move_echo e m).mono fun e => echo_take b e,
    .of_forall (fun _ => trivial), ?_⟩
  simp only [take_eq]
  exact ((steep_stock h f hs b hq).shift (stock_sub b m)).bound

theorem diff_take (hs : 4 ≤ s) (m : SmallMove B D.p G s g) (m' : SmallMove B D.p G s g')
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R B] {a : Hy ℝ}
    (d : GBound R (room D.p univ s) (g - g') a) :
    GBound R (room D.p univ s) (take b q g - take b q g') a := by
  refine room_gbound.mpr ⟨?_, .of_forall (fun _ => trivial), ?_⟩
  · filter_upwards [move_echo e m, move_echo e m'] with _ e e' x
    exact congrArg₂ (· - ·) (echo_take (q := q) b e x) (echo_take (q := q) b e' x)
  · simp only [take_eq]
    exact (steep_stock h f hs b hq).diff (stock_sub b m) (stock_sub b m') (stock_sub b d)

theorem warp : Warp B D.p G (take b q) where
  low := low_take h f.toWarm b hq
  cost s := (shift_take h f e b hq (s := max s 4) (le_max_right ..) no_move).room_lower
    (le_max_left ..)
  shift := shift_take h f e b hq
  tiny hs m := diff_take h f e b hq hs m no_move m
  lip hs m m' := diff_take h f e b hq hs m m'

end

/-! ### Transforming the principal part

The discrepancy in the second derivative of the coated variation
is precisely the lower-order action from `hess_coat`. Construct it
globally, preserving support. The comparison formula does not charge
for any jets of the new metric, using the principal symbol.
-/

section

open Render (gravPrin rj2)
open _root_.Matrix

theorem closed_zone (b : Bool) : Boundary (zone b 0.13) :=
  fun x hx h =>
    mem_of_superset ((isOpen_diff_zone b 0.13).mem_nhds
      (show x ∈ Cyl.X \ zone b 0.13 from ⟨hx, h⟩)) (fun _ hy => hy.2)

theorem cutHigh_zero (g : T) : cutHigh g 0 = 0 := by
  have hg : gaugeFiber 0 (g, 0) = 0 := by
    unfold gaugeFiber
    rw [show ((0, 0, 0) : PDE.Ein.Settings) = PDE.Ein.target 0 by rfl,
      PDE.Ein.gauge_target, add_zero]
    funext i; simp [PDE.Ein.gaugePrincipal]
  unfold cutHigh cutFiber
  simp only [Pi.zero_apply, hg, smul_zero, sub_zero]
  exact (Reduced.Bfun_linear _ _).map_zero

theorem prin_support {k : Fabric} {b : Bool} (hk : support k ⊆ zone b 0.13) (g : Fabric) :
    support (bandPrin g k) ⊆ zone b 0.13 := by
  refine support_in.mpr fun x h => ?_
  unfold bandPrin
  rw [Pi.add_apply]
  by_cases hx : x = 0
  · rw [hx, Render.gravPrin_at_zero, puncture_at_zero, add_zero]
  · have z := (closed_zone b).zero_germ hk hx h
    rw [puncture_eq _ hx, Render.gravPrin_congr .rfl z, Render.rj2_congr z,
      (Render.gravPrin_linear _).zero, Render.rj2_linear.zero]
    exact (zero_add _).trans (cutHigh_zero _)

def peel (b : Bool) (G k : Fabric) (x : X4) :=
  thread b (lower (outL b G) (putAt b)) x (rj1 k x)

theorem conjugate [CovAPI] {G k g : Fabric} {b : Bool} {y : X4}
    (hL : ContDiffAt ℝ 2 (outL b G) y) (hk : ContDiffAt ℝ 2 k (putAt b y))
    (hg : outSlice g) (hy : rad (sp y) ≤ 0.138) :
    (outL b G y * (outL b g y)⁻¹ * outM b g y) *ᵥ bandPrin g k (putAt b y) =
    -boxJet (outA b g y)
      ((j2 (fun z => outL b G z *ᵥ k (putAt b z)) y).2 - peel b G k (putAt b y)) := by
  have m := hg b y (hy.trans (by norm_num))
  have hd : (outL b g y).det ≠ 0 := coatMat_det m
  have f := ((contDiff_putAt b).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide))
  rw [peel, thread_apply b _ (hy.trans (by norm_num)),
    hess_coat hL hk f.contDiffAt (putAt_ne b y),
    ← mulVec_mulVec, out_bandPrin m hk, ← mulVec_mulVec, mulVec_neg, inv_mv hd, mulVec_neg]
  simp only [boxJet, mulVec_sum, mulVec_smul]

theorem period_lower {G : Fabric} {p : ℕ} (h : Echo p G) (b : Bool) :
    Periodic (lower (outL b G) (putAt b)) (tx (shift p) 0) := by
  intro y
  rw [lower, j2_translate (outL_echo b h), outX_shift, outH_shift]
  rfl

end

theorem lower_cost (f : D.Film B G) (b : Bool) {y : Hy X4} (hy : fieldOfView y) :
    AllJetAt B 1 (lower (outL b G) (putAt b)) y := by
  have w := (frame.X b hy).prodMk (frame.H b hy)
  have m := (AllJetAt.prodMk (.const (.const ‖(1 : ℝ)‖)) (w.mono_budget f.level)).map minor
  have a := (cost_j2 (f.L b hy)).map action
  exact (a.bilinear (ContinuousLinearMap.compL ..) m).mono (.const _)

theorem lower_room (f : D.Film B G) (e : Ev (Echo D.p G)) (b : Bool) (j : ℕ) :
    thread b (lower (outL b G) (putAt b)) ≲g[B, room D.p univ j] 1 :=
  room_gbound.mpr
    ⟨e.mono (fun e => thread_echo b fun y _ => period_lower e b y),
      .of_forall (fun _ => trivial),
      (GBound.thread b fun _ hy => lower_cost f b (sees hy) j).cd_loc⟩

variable [DilationAPI] [TorBoxAPI]

theorem peel_cost (f : D.Film B G) (e : Ev (Echo D.p G)) (b : Bool)
    {k : Hy Fabric} {j : ℕ} {a : Hy ℝ} (hj : 4 ≤ j)
    (hk : k ≲g[B, room D.p (zone b 0.13) (j + 1)] a) :
    peel b G k ≲g[B, room D.p (zone b 0.13) j] a := by
  have jet := (works_rj1 (.of_forall fun [_i : UIdx] => closed_zone b) hj).room.bound hk
  exact ((lower_room f e b j).room_bilin jet hj (.of_forall (fun z => z.2)) (.id ..)).trans
    (.of_ev_eq (.of_forall (one_mul _)))

theorem material [CovAPI] (h : D.RawOK) (f : D.Film B G) (e : Ev (Echo D.p G)) :
    D.Material B G where
  film := f
  echo := e
  warm hs m := (shadow h).warm fun x =>
    Close.trans (strict_mono (strict_one (m.room_loc.h4_eval hs x)) f.level) (f.near x)
  L b := warp h f e b Plate.reg_coat
  «M» b := warp h f e b Plate.reg_feed
  Linv b := warp h f e b Plate.reg_coatInv
  Minv b := warp h f e b Plate.reg_feedInv
  A b := warp h f e b Plate.reg_symb
  lower b {j k} _ hj hk := by
    have sk := (room_gbound.mp hk).2.1
    have ck : Ev (IsCd 2 k) := hk.room_loc.h4_isCd (k := 2) (by omega)
    have l : Ev (∀ y, rad (sp y) ≤ 0.138 → ContDiffAt ℝ 2 (outL b G) y) :=
      ev_forall.mpr fun y => ev_imp.mpr fun hy =>
        (f.L b (hy.mono fun hy => hy.trans (by norm_num)) 2).cd
    refine ⟨peel b G k, peel_cost f e b (by omega) hk, ?_⟩
    filter_upwards [sk, ck, l] with _ sk ck l g
    exact ⟨prin_support sk g, fun hg y hy =>
      conjugate (l y hy) (ck.contDiffAt (putAt_ne b y)) hg hy⟩

/-- Coefficient estimates for rough changes and principal
comparison. -/
public theorem makeMaterialAPI [CovAPI] : MaterialAPI where
  material := material

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Weather.makeMaterialAPI

end Textile

end PRS.House.Weather

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
