module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.WxCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Transport through a light pipe

Here we extract the decaying fundamental solution estimate for the
`carry` equation from the given HF bound. The equation in label
coordinates has matrix `motor`. By the WKB identity, the basic
amplitude generator `Wave.gen` splits into this matrix and an
additional scalar corresponding exactly to transport of half-density;
the half-density is controlled both ways by pipe regularity. We
work on the slowly growing boxes, so losses are subpower. The
fundamental solution then admits full symbol estimates by standard
ODE calculus, used subsequently in solving the forced transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped Dominance

open Set Filter
open scoped Topology

open Cyl ER Robust.Train

open scoped Matrix.Norms.Elementwise
open Wave (phaseCov phaseVel)
open Loom
open Gauge (Drift)

abbrev Operator := Matrix IdS IdS ℝ

def action : Operator →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

lemma action_mul (A B : Operator) (v : Ten ℝ) :
    action (A*B) v = action A (action B v) :=
  (Matrix.mulVec_mulVec v A B).symm

lemma action_one (v : Ten ℝ) : action 1 v = v := Matrix.one_mulVec v

namespace Loom

-- Covector xi, tangent cov (contravariant!), its time component rate,
-- hence velocity vel; "lapse" is the factor to normalize fast transport.

abbrev xi (t : Tube) := phaseCov (t.lab 0)
abbrev cov (l : Loom) (t : Tube) (x : X 4) := (l.wave.prin x).ell.mv (xi t x)
abbrev rate (l : Loom) (t : Tube) (x : X 4) := l.cov t x 0
abbrev vel (l : Loom) (t : Tube) := phaseVel l.wave.prin (t.lab 0)
abbrev lapse (l : Loom) (t : Tube) (x : X 4) := (2 * l.rate t x)⁻¹

def motor (l : Loom) (t : Tube) (x : X 4) : Operator :=
  -l.lapse t x • weight (l.raw l.g x) (angleJet (t.lab 0) x)

def density (t : Tube) (y : X 4) := Real.sqrt |(jac t.param y).det|

/-- Local properties of any point in a pipe, valid on a neighborhood. -/
structure Site (l : Loom) (t : Tube) (x : X 4) : Prop where
  time (y) : t.param y 0 = y 0
  left : t.coord ∘ t.param =ᶠ[𝓝 (t.coord x)] id
  right : t.param ∘ t.coord =ᶠ[𝓝 x] id
  pc : CAt 2 t.param (t.coord x)
  cc : CAt 2 t.coord x
  temporal : ∀ᶠ y in 𝓝 x, Temporal (tensor l.g y)
  null : ∀ᶠ y in 𝓝 x, ∀ i,
    (tensor l.g y).inv.bil (xi t y) (phaseCov (t.lab i) y) = 0
  wave : CAt 2 l.wave x
  rate_reg : CAt 1 (l.rate t) x
  xi_reg : CAt 1 (xi t) x

variable {l : Loom} {t : Tube} {x y : X 4}

namespace Site

variable (h : l.Site t x)
include h

lemma near : ∀ᶠ y in 𝓝 x, l.Site t y := by
  filter_upwards [h.right.eventually_nhds,
    h.cc.continuousAt.eventually h.left.eventually_nhds,
    h.cc.continuousAt.eventually (h.pc.eventually (by decide)),
    h.cc.eventually (by decide), h.temporal.eventually_nhds, h.null.eventually_nhds,
    h.wave.eventually (by decide), h.rate_reg.eventually (by decide),
    h.xi_reg.eventually (by decide)]
  exact fun _ hr hl p c a b d r v => ⟨h.time, hl, hr, p, c, a, b, d, r, v⟩

lemma visit : t.param (t.coord x) = x := h.right.self_of_nhds

lemma coord_time : t.coord x 0 = x 0 := by rw [← h.time (t.coord x), h.visit]

lemma pdiff : DifferentiableAt ℝ t.param (t.coord x) := h.pc.differentiableAt (by decide)
lemma cdiff : DifferentiableAt ℝ t.coord x := h.cc.differentiableAt (by decide)

lemma lab (i) : CAt 2 (t.lab i) x := (contDiffAt_pi.mp h.cc) _

lemma prin : CAt 2 l.wave.prin x := h.wave.fst

lemma good : (l.wave.prin x).Good := h.temporal.self_of_nhds.wpOf_good

lemma det_mul :
    (jac t.param (t.coord x)).det * (jac t.coord x).det = 1 := by
  rw [← Mat.det_mm, ← jac_comp h.pdiff h.cdiff, jac_congr h.right, jac_id, Mat.det_one]

lemma orth (i) :
    (l.wave.prin x).ell.bil (xi t x) (phaseCov (t.lab i) x) = 0 := by
  change (optic (l.raw l.g x)).bil _ _ = 0
  rw [optic_eq (j := l.raw l.g x) h.temporal.self_of_nhds, Mat.smul_bil]
  change _ • ((tensor l.g x).inv.bil _ _) = _
  rw [h.null.self_of_nhds i, smul_zero]

lemma wire (v : X 4) :
    fderiv ℝ t.param (t.coord x) (fderiv ℝ t.coord x v) = v := by
  simpa [fderiv_comp x h.pdiff h.cdiff] using
    DFunLike.congr_fun (h.right.fderiv_eq (𝕜 := ℝ)) v

lemma back (v : X 4) :
    fderiv ℝ t.coord x (fderiv ℝ t.param (t.coord x) v) = v := by
  have e : DifferentiableAt ℝ t.coord (t.param (t.coord x)) := h.visit.symm ▸ h.cdiff
  simpa [fderiv_comp _ e h.pdiff, h.visit] using DFunLike.congr_fun (h.left.fderiv_eq (𝕜 := ℝ)) v

omit h in
lemma proj {f : X 4 → X 4} (hd : DifferentiableAt ℝ f x) (i : Fin 4) (v : X 4) :
    fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v :=
  (DFunLike.congr_fun (fderiv_apply hd i) v).symm

lemma mark (i : Fin 3) (v : X 4) :
    fderiv ℝ t.coord x v i.succ = phaseCov (t.lab i) x ⬝ᵥ v := by
  rw [proj h.cdiff, dotProduct_comm, fderiv_eq_sum (ι := Fin 4)]
  rfl

lemma time_d (v : X 4) : fderiv ℝ t.param (t.coord x) v 0 = v 0 := by
  rw [proj h.pdiff, funext h.time]
  simpa using (proj (x := t.coord x) differentiableAt_id 0 v).symm

lemma spatial :
    (xi t x).tail ⬝ᵥ (pd (Fin.succ 0) t.param (t.coord x)).tail = 1 := by
  have e := (h.mark 0 (pd (Fin.succ 0) t.param (t.coord x))).symm
  rw [pd, h.back, dotProduct, Fin.sum_univ_succ, h.time_d] at e
  simpa using! e

lemma ne : (xi t x).tail ≠ 0 := by
  intro hc
  have := h.spatial
  rw [hc, zero_dotProduct] at this
  exact zero_ne_one this

lemma cov_exists : ∃ e, xi t x = Wave.cov (l.wave.prin x) e (xi t x).tail :=
  h.good.exists_cov (h.orth 0)

lemma rate_ne : l.rate t x ≠ 0 := by
  obtain ⟨e, he⟩ := h.cov_exists
  unfold rate cov
  rw [he]
  exact h.good.speed_ne e h.ne

lemma direction : fderiv ℝ t.coord x (l.vel t x) = axis (X 4) 0 := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [← h.time_d (fderiv ℝ t.coord x _), h.wire]
    change (l.rate t x)⁻¹ * l.rate t x = _
    rw [inv_mul_cancel₀ h.rate_ne]; simp
  | succ i =>
    rw [h.mark]
    change _ ⬝ᵥ (_ • ((l.wave.prin x).ell.mv (xi t x))) = _
    rw [dotProduct_smul, ← Mat.bil_eq_dot, h.good.ell_symm.bil, h.orth]
    simp

lemma tangent : pd 0 t.param (t.coord x) = l.vel t x := by rw [pd, ← h.direction, h.wire]

lemma det_ne : (jac t.param (t.coord x)).det ≠ 0 := left_ne_zero_of_mul_eq_one h.det_mul

lemma mass_diff : DifferentiableAt ℝ (fun y => |(jac t.param y).det|) (t.coord x) :=
  (((Mat.smooth_det.differentiable (by simp) _).comp _
    ((jac_reg (k := 1) h.pc).differentiableAt (by decide))).norm ℝ h.det_ne)

lemma mass_pd :
    pd 0 (fun y => |(jac t.param y).det|) (t.coord x) =
      |(jac t.param (t.coord x)).det| * Wave.divSpace (l.vel t) x := by
  have hu := Wave.phaseVel_diff (h.prin.differentiableAt (by decide)) (h.lab 0) h.rate_ne
  have hd : ∀ᶠ y in 𝓝 (t.coord x), pd 0 t.param y = (1:ℝ) • l.vel t (t.param y) := by
    have he : ∀ᶠ w in 𝓝 (t.param (t.coord x)), l.Site t w := h.visit.symm ▸ h.near
    filter_upwards [h.pdiff.continuousAt.eventually he, h.left] with y h hy
    simpa [show t.coord (t.param y) = y from hy] using h.tangent
  rw [← h.visit] at hu
  simpa [h.visit] using Wave.divSpace_clock h.pc h.det_ne
    (differentiableAt_const 1) one_ne_zero hu.1 hu.2 hd

lemma null_deriv : fderiv ℝ (fun y => (l.wave.prin y).ell.bil (xi t y) (xi t y)) x = 0 := by
  have : (fun y => (l.wave.prin y).ell.bil (xi t y) (xi t y)) =ᶠ[𝓝 x] fun _ => 0 :=
    h.near.mono fun _ h => h.orth 0
  rw [this.fderiv_eq]; simp

lemma motor :
    l.motor t x = Wave.gen l.wave x (xi t x) - (Wave.divSpace (l.vel t) x / 2) • 1 := by
  have hu : weight (l.raw l.g x) (angleJet (t.lab 0) x) =
      l.rate t x • (Wave.divSpace (l.vel t) x • (1:Operator) -
        (2:ℝ) • Wave.gen l.wave x (xi t x)) :=
    Wave.wkb_identity (L := l.wave) (φ := t.lab 0) (x := x)
      (h.prin.differentiableAt (by decide)) h.good (h.lab 0) h.null_deriv h.rate_ne
  have hv : -l.lapse t x * l.rate t x = -1/2 := by
    unfold lapse; field_simp [h.rate_ne]
  rw [Loom.motor, hu, smul_smul, hv]
  module

lemma cov_eq (e : Bool) (hs : l.rate t x * Wave.sign e < 0) :
    xi t x = Wave.cov (l.wave.prin x) e (xi t x).tail := by
  obtain ⟨b, hb⟩ := h.cov_exists
  suffices b = e by rwa [← this]
  rw [rate, cov, hb, Wave.WP.speed] at hs
  cases b <;> cases e
  · rfl
  · simp only [Wave.sign, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul, mul_one] at hs
    exact absurd hs (Real.sqrt_nonneg _).not_gt
  · simp only [Wave.sign, ↓reduceIte, neg_mul, one_mul, Bool.false_eq_true,
      mul_neg, mul_one, neg_neg] at hs
    exact absurd hs (Real.sqrt_nonneg _).not_gt
  · rfl

lemma force :
    fderiv ℝ (xi t) x (l.vel t x) = (Wave.hamVec l.wave.prin x (xi t x)).2 := by
  exact Wave.phaseCov_vel (q := l.wave.prin) (φ := t.lab 0)
    (h.prin.differentiableAt (by decide)) h.good (h.lab 0) h.null_deriv

end Site

def path (t : Tube) (q : X 3) (u : ℝ) := t.param (X.cons u q)
def line (t : Tube) (q : X 3) (u : ℝ) : Ray.Phase 3 :=
  ((path t q u).tail, (xi t (path t q u)).tail)
def vol (t : Tube) (q : X 3) (u : ℝ) := density t (X.cons u q)

def field (l : Loom) (t : Tube) (q : X 3) (u : ℝ) :=
  action (l.motor t (path t q u))

structure Along (l : Loom) (t : Tube) (q : X 3) (u : ℝ) : Prop
    extends l.Site t (path t q u) where
  coord : t.coord (path t q u) = X.cons u q
  inside : rad (path t q u) ≤ l.R+l.d
  motor_reg : CAt 1 (l.motor t) (path t q u)

variable {q : X 3} {u : ℝ} {e : Bool}

namespace Along
open StableAttractors.Extensions
variable (h : l.Along t q u)
include h

lemma tangent : HasDerivAt (path t q) (l.vel t (path t q u)) u := by
  have hd := h.pdiff
  rw [h.coord] at hd
  rw [← h.toSite.tangent, h.coord]
  exact DifferentiableAt.along_time hd

lemma pos : 0 < vol t q u := by
  have hd := h.det_ne
  rw [h.coord] at hd
  unfold vol density
  positivity

lemma vol_deriv :
    HasDerivAt (vol t q) (vol t q u * (Wave.divSpace (l.vel t) (path t q u) / 2)) u := by
  have hd := h.mass_diff
  have hm := h.mass_pd
  have hn := h.det_ne
  rw [h.coord] at hd hm hn
  have ha := (DifferentiableAt.along_time hd).sqrt (abs_ne_zero.mpr hn)
  rw [hm] at ha
  refine ha.congr_deriv ?_
  unfold vol density
  field_simp
  rw [Real.sq_sqrt (by positivity)]; ring

lemma event : Ray.event u (line t q u) = path t q u := by
  have hu : path t q u 0 = u := h.time _
  ext i; cases i using Fin.cases
  · exact hu.symm
  · rfl

lemma bmat (hs : l.rate t (path t q u) * Wave.sign e < 0) :
    Wave.bmat l.wave e u (line t q u) =
      Wave.gen l.wave (path t q u) (xi t (path t q u)) := by
  unfold Wave.bmat
  rw [h.event]
  exact congrArg (Wave.gen l.wave (path t q u)) (h.cov_eq e hs).symm

lemma line_deriv (hs : l.rate t (path t q u) * Wave.sign e < 0) :
    HasDerivAt (line t q)
      (Ray.hamil (Wave.ham l.wave.prin e u) (line t q u)) u := by
  have hi : Wave.liftCov l.wave.prin e u (line t q u) =
      (path t q u, xi t (path t q u)) := by
    unfold Wave.liftCov
    rw [h.event]
    exact Prod.ext rfl (h.cov_eq e hs).symm
  have hd : fderiv ℝ (xi t) (path t q u) (l.vel t (path t q u)) =
      (Wave.hamVec l.wave.prin (path t q u) (xi t (path t q u))).2 := h.force
  rw [Wave.hamil_eq (by rw [h.event]; exact h.prin.differentiableAt (by decide))
    (by rw [h.event]; exact h.good) h.ne, hi]
  have hf := ((h.xi_reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ h.tangent)
  rw [hd] at hf
  exact h.tangent.xtail.prodMk hf.xtail

end Along

structure Interval (l : Loom) (t : Tube) (q : X 3) (a b : ℝ) : Prop where
  ord : a ≤ b
  atPath (u : ℝ) : u ∈ uIcc a b → l.Along t q u

namespace Interval

variable {a b : ℝ} (h : l.Interval t q a b)
include h

lemma sign : ∃ e : Bool, ∀ u ∈ uIcc a b, l.rate t (path t q u) * Wave.sign e < 0 := by
  by_cases hneg : ∀ u ∈ uIcc a b, l.rate t (path t q u) < 0
  · exact ⟨true, by simpa [Wave.sign]⟩
  push Not at hneg
  obtain ⟨v, hv, hv'⟩ := hneg
  have hc : ContinuousOn (fun u => l.rate t (path t q u)) (uIcc a b) := by
    intro u hu
    have r := h.atPath u hu
    exact (r.rate_reg.continuousAt.comp r.tangent.continuousAt).continuousWithinAt
  refine ⟨false, fun u hu => ?_⟩
  simp only [Wave.sign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Left.neg_neg_iff]
  by_contra! hn
  obtain ⟨w, hw, he⟩ := isPreconnected_uIcc.intermediate_value hu hv hc ⟨hn, hv'⟩
  exact (h.atPath w hw).rate_ne he

lemma coeff : Ode.Coeff (l.field t q) a b := by
  intro u hu
  have r := h.atPath u hu
  have pc := r.pc
  rw [r.coord] at pc
  have : CAt 1 (path t q) u :=
    (pc.of_le (by decide)).comp (f := fun y => X.cons y q) u (by fun_prop)
  exact (action.contDiff.comp_contDiffAt u (r.motor_reg.comp u this)).of_le (by decide)

variable (he : ∀ u ∈ uIcc a b, l.rate t (path t q u) * Wave.sign e < 0)
include he

private lemma ray : Wave.Track l.wave e a b (line t q a) ∧
    ∀ u ∈ uIcc a b, Wave.traj l.wave.prin e a u (line t q a) = line t q u := by
  have hn : ∀ u ∈ uIcc a b, (line t q u).2 ≠ 0 := fun u hu => (h.atPath u hu).ne
  obtain ⟨hp, hp'⟩ := Wave.RayPath.of_solution (q := l.wave.prin) (e := e) rfl hn
    (by intro u hu; rw [(h.atPath u hu).event]; exact (h.atPath u hu).prin)
    (by intro u hu; rw [(h.atPath u hu).event]; exact (h.atPath u hu).good)
    (fun u hu => ((h.atPath u hu).line_deriv (he u hu)).hasDerivWithinAt)
  refine ⟨⟨hp, ?_⟩, hp'⟩
  intro u hu
  rw [hp' u hu, (h.atPath u hu).event]
  exact (h.atPath u hu).wave.of_le (by decide)

lemma stays : Wave.RayStays l.wave.prin (Cyl.ball (l.R+l.d)) a b e (line t q a) := by
  obtain ⟨hp, hp'⟩ := h.ray he
  refine ⟨(h.atPath a left_mem_uIcc).ne, hp.flows, fun u hu => ?_⟩
  have hu' := Icc_subset_uIcc hu
  rw [hp' u hu']
  exact (h.atPath u hu').inside

omit h he in
/-- If T flows by G and m by scalar D then (const/m) T flows by G-D. -/
private lemma divide {T : ℝ → Operator} {G : Operator} {m : ℝ → ℝ} {D u : ℝ}
    (hd : HasDerivAt T (G * T u) u) (hm : HasDerivAt m (m u * D) u)
    (hn : m u ≠ 0) (c : ℝ) (v : Ten ℝ) :
    let f (s) := (c/m s) • action (T s) v
    HasDerivAt f (action (G - D • 1) (f u)) u := by
  have hr : HasDerivAt (fun w => c/m w) (-(c/m u * D)) u := by
    refine ((hasDerivAt_const u c).div hm hn).congr_deriv ?_
    field_simp
    ring
  have hv : HasDerivAt (fun w => action (T w) v) (action G (action (T u) v)) u := by
    rw [← action_mul]
    exact ((ContinuousLinearMap.apply ℝ _ v).comp action).hasFDerivAt.comp_hasDerivAt _ hd
  dsimp only
  refine (hr.smul hv).congr_deriv ?_
  rw [map_smul, map_sub, map_smul, sub_apply, smul_apply, action_one]
  module

lemma prop_eq :
    Ode.prop (l.field t q) a b =
      (vol t q a / vol t q b) • action (Wave.transport l.wave e a b (line t q a)) := by
  let T (u : ℝ) := Wave.transport l.wave e a u (line t q a)
  ext1 v
  let f (u : ℝ) := (vol t q a / vol t q u) • action (T u) v
  have ha : f a = v := by
    simp [f, T, (h.atPath a left_mem_uIcc).pos.ne', Wave.transport_self, action_one]
  suffices ∀ u ∈ uIcc a b, HasDerivWithinAt f (l.field t q u (f u)) (uIcc a b) u by
    exact (ha ▸ h.coeff.eq_prop_apply this).symm
  intro u hu
  let r := h.atPath u hu
  obtain ⟨hp, hp'⟩ := h.ray he
  have hd := (hp.mono hu).transport_deriv
  rw [hp' u hu, r.bmat (he u hu)] at hd
  unfold field
  rw [r.motor]
  exact (divide hd r.vol_deriv r.pos.ne' (vol t q a) v).hasDerivWithinAt

omit he in
/-- Along an interval of a box ray, transfer propagation to standard HF decay,
up to ratios of the half-density and of the frequency. -/
lemma transfer (hs : l.Standard) :
    ∃ M : Operator, ‖M‖ ≤ l.H * Real.exp (-0.9*(b-a)) ∧
      Ode.prop (l.field t q) a b =
        (vol t q a / vol t q b) •
        ((Ray.freq (line t q b) / Ray.freq (line t q a))⁻¹ • action M) := by
  obtain ⟨e, he⟩ := h.sign
  refine ⟨_, hs.decay _ _ h.ord _ _ (h.stays he), ?_⟩
  rw [h.prop_eq he, Wave.weightedTransport, (h.ray he).2 b right_mem_uIcc,
      Real.rpow_one, map_smul, inv_smul_smul₀]
  exact div_ne_zero
    (len_pos.mpr (h.atPath _ right_mem_uIcc).ne).ne'
    (len_pos.mpr (h.atPath _ left_mem_uIcc).ne).ne'

end Interval

lemma Site.rate_lower (h : l.Site t x) :
    ‖(xi t x).tail‖ ^ 2 ≤ temporalSize (tensor l.g x)^2 * (l.rate t x)^2 := by
  have u := h.orth 0
  change (l.wave.prin x).ell.bil (xi t x) (xi t x) = _ at u
  rw [Wave.WP.bil_ell] at u
  rw [rate, cov, Wave.WP.mv_zero, sub_eq_zero.mp u]
  exact h.temporal.self_of_nhds.wpOf_quad_lo _

end Loom

/-! ## Subpower estimates -/

/-- Point in the parameter box, counterpart of `Here` (point in image). -/
structure There (l : ℋ Loom) (t : ℋ Tube) (y : ℋ (X 4)) : Prop where
  tile : Ev (t ∈ l.tiles)
  box : Ev (y ∈ t.box)

variable {K : Scale} {l : ℋ Loom} {t : ℋ Tube} {x y : ℋ (X 4)}

lemma There.here (hy : There l t y) : Here l t (t.param y) :=
  ⟨hy.tile, hy.box.mono fun h => ⟨_, h, rfl⟩⟩

namespace Rich

variable (h : Rich l K)
include h

lemma there (hx : Here l t x) : There l t (t.coord x) := by
  refine ⟨hx.tile, ?_⟩
  evt [hx.image, h.tile hx.tile] with hx h
  obtain ⟨y, hy, he⟩ := hx
  rwa [← he, h.left hy]

lemma left (hy : There l t y) : Ev (t.coord (t.param y) = y) := by
  evt [h.tile hy.tile, hy.box] with h hy; exact h.left hy

lemma param' (hy : There l t y) : OK K t.param y 1 := h.param hy.tile hy.box

lemma wave (hx : On l x) : OK K l.wave x 1 :=
  (Inp.eCoeff_twin (h.raw hx).twin (h.adm hx) (h.adm hx)).left

lemma near_time (hx : Here l t x) : Ev (∀ᶠ y in 𝓝 x, Temporal (tensor l.g y)) := by
  evt [Inside.germ (h.inside hx), h.temporal] with ha hb; exact ha.mono hb

lemma xi_ok (hx : Here l t x) : OK K (xi t) x 1 := (h.lab hx 0).grad

lemma cov_ok (hx : Here l t x) : OK K (l.cov t) x 1 :=
  ((h.raw (h.on hx)).optic (h.adm (h.on hx)) (h.near_time hx)).mv (h.xi_ok hx)

lemma rate_ok (hx : Here l t x) : OK K (l.rate t) x 1 := (h.cov_ok hx).app 0

lemma site (hx : Here l t x) : Ev (l.Site t x) := by
  evt [h.tile hx.tile, hx.image, (h.there hx).box, (h.param' (h.there hx)).cat 2,
    (h.coord hx).cat 2, h.near_time hx, (h.wave (h.on hx)).cat 2,
    (h.rate_ok hx).cat 1, (h.xi_ok hx).cat 1] with ht hx hb hp hc h hw hr hi
  exact ⟨ht.time', ht.left' _ hb, ht.right _ hx, hp, hc, h, ht.null' _ hx, hw, hr, hi⟩

lemma here_bd (hx : Here l t x) : K.g.Dom x 1 :=
  (h.param' (h.there hx)).val.congr ((h.site hx).mono (·.visit))

lemma there_bd (hy : There l t y) : K.g.Dom y 1 :=
  (h.coord hy.here).val.congr (h.left hy)

lemma xi_lo (hx : Here l t x) : K.g.Dom (1:ℋ ℝ) ‖(xi t x).tail‖ := by
  have hp := (((h.param' (h.there hx)).pd (Fin.succ 0)).clm (X.tailL 3)).val
  simpa only [mul_one] using
    (Gauge.Dom.self_norm.dot hp).congr ((h.site hx).mono (·.spatial))

lemma xi_mag (hx : Here l t x) : K.Mag 0 (len (xi t x).tail) := by
  have hlo : Ev (‖(xi t x).tail‖ ≤ ‖len (xi t x).tail‖) :=
    Ev.all ((norm_le_len _).trans (le_abs_self _))
  have hp : K.g.Dom (len (xi t x).tail) 1 := ((h.xi_ok hx).clm (X.tailL 3)).val.len
  dominance only [hlo, hp, h.xi_lo hx]

lemma rate_lo (hx : Here l t x) : K.g.Dom (1:ℋ ℝ) (l.rate t x) := by
  have e : K.g.Dom (‖(xi t x).tail‖^2)
      (temporalSize (tensor l.g x)^2 * (l.rate t x)^2) := by
    refine Gauge.Dom.of_le ?_
    evt [h.site hx] with h
    rw [Real.norm_of_nonneg (by positivity)]
    exact h.rate_lower.trans (le_abs_self _)
  dominance only [e, h.xi_lo hx, (h.adm (h.on hx)).size]

lemma lapse_ok (hx : Here l t x) : OK K (l.lapse t) x 1 :=
  ((OK.fixed 2).mulL (h.rate_ok hx)).inv (by dominance only [h.rate_lo hx])

lemma motor_ok (hx : Here l t x) : OK K (l.motor t) x 1 :=
  (h.lapse_ok hx).neg.smulL ((h.raw (h.on hx)).weight (h.lab hx 0).angle
    (h.adm (h.on hx)) (h.near_time hx))

omit h in
private lemma det {f : ℋ (X 4 → X 4)} (hf : OK K f x 1) :
    K.g.Dom (jac f x).det 1 := by
  have : OK K (jac f) x 1 := OK.pi fun i => OK.pi fun j => (hf.pd j).app i
  simpa using this.det.val

lemma density_mag (hy : There l t y) : K.Mag 0 (density t y) := by
  have hc : Ev ((jac t.param y).det * (jac t.coord (t.param y)).det = 1) := by
    evt [h.site hy.here, h.left hy] with h he
    simpa only [he] using h.det_mul
  have hs : Ev ((density t y)^2 = |(jac t.param y).det|) :=
    Ev.all (Real.sq_sqrt (by positivity))
  dominance only [hc, hs, det (h.coord hy.here), det (h.param' hy)]

lemma along {q : ℋ (X 3)} {u : ℋ ℝ} (hy : There l t (X.cons u q)) :
    Ev (l.Along t q u) := by
  evt [h.site hy.here, h.left hy, h.on hy.here, (h.motor_ok hy.here).cat 1] with s a b c
  exact ⟨s, a, b, c⟩

end Rich

structure Span (l : ℋ Loom) (t : ℋ Tube) (q : ℋ (X 3)) (a b : ℋ ℝ) : Prop where
  le : Ev (a ≤ b)
  start : There l t (X.cons a q)
  finish : There l t (X.cons b q)

variable {q : ℋ (X 3)} {a b : ℋ ℝ}

lemma Span.during (s : Span l t q a b) {u : ℋ ℝ} (hu : Ev (u ∈ uIcc a b)) :
    There l t (X.cons u q) := by
  refine ⟨s.start.tile, ?_⟩
  evt [hu, s.le, s.start.box, s.finish.box] with hu h a0 b0
  rw [uIcc_of_le h] at hu
  exact in_box b0 ⟨(show t.lo 0 ≤ a from a0.1 0).trans hu.1, hu.2⟩

lemma Span.interval (s : Span l t q a b) (h : Rich l K) : Ev (l.Interval t q a b) := by
  have hc : Ev (∀ u ∈ uIcc a b, l.Along t q u) :=
    Ev.forall_imp.mpr fun _ hu => h.along (s.during hu)
  evt [s.le, hc] with le hc; exact ⟨le, hc⟩

lemma Rich.decay (h : Rich l K) (s : Span l t q a b) :
    K.g.Dom (Ode.prop (l.field t q) a b) (Real.exp (-0.9*(b-a))) := by
  obtain ⟨M, hM⟩ := Ev.exists_iff.mp <|
    ((s.interval h).and h.std).mono (fun d => d.1.transfer d.2)
  have hm : K.g.Dom M (l.H * Real.exp (-0.9*(b-a))) :=
    Gauge.Dom.of_le (hM.mono fun h => h.1.trans (le_abs_self _))
  have hv : K.g.Dom (vol t q a / vol t q b) 1 := by
    unfold vol
    dominance only [h.density_mag s.start, h.density_mag s.finish]
  have hf : K.g.Dom ((Ray.freq (line t q b) / Ray.freq (line t q a))⁻¹) 1 := by
    simp only [Ray.freq, line, path]
    dominance only [h.xi_mag s.start.here, h.xi_mag s.finish.here]
  have hp := hv.smul (hf.smul (hm.clm action))
  exact (hp.congr (hM.mono fun h => h.2.symm)).trans (by dominance only [h.Hdom])

/-! ## Symbol estimate for the propagator -/

lemma cons_map {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f : ℋ (E → ℝ)} {g : ℋ (E → X 3)} {z : ℋ E}
    (hf : K.g.Drift ⊤ f z 1 1) (hg : K.g.Drift ⊤ g z 1 1) :
    K.g.Drift ⊤ (fun y => X.cons (f y) (g y)) z 1 1 :=
  (hf.prodMk hg).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

namespace Rich
variable (h : Rich l K)
include h

lemma time_bd (hy : There l t (X.cons a q)) : K.g.Dom a 1 :=
  ((OK.identity (h.there_bd hy)).app 0).val

lemma field (hy : There l t (X.cons a q)) :
    OK K (Function.uncurry (l.field t)) (q, a) 1 := by
  have hp := OK.compose (h.param' hy).drift ((h.motor_ok hy.here).clm action)
  exact (OK.compose (x := (q, a)) (cons_map Drift.id.snd Drift.id.fst) hp :)

lemma prop_ok (s : Span l t q a b) :
    OK K (fun z : X 3 × ℝ × ℝ => Ode.prop (l.field t z.1) z.2.1 z.2.2) (q, a, b)
      (Real.exp (-0.9*(b-a))) := by
  let w (r : ℝ) := Real.exp (-0.9*r)
  have hr (r u : ℝ) : w r / w u = Real.exp (-0.9*(r-u)) := by
    rw [mul_sub, Real.exp_sub]
  have hm := Ode.Mass.one ((h.time_bd s.finish).sub (h.time_bd s.start))
  have hp (r : ℋ ℝ) (hr' : Ev (r ∈ uIcc a b)) (u : ℋ ℝ) (hu : Ev (u ∈ uIcc a r)) :
      K.g.Dom (Ode.prop (l.field t q) u r) (w r / w u) := by
    have hv : Ev (u ≤ r ∧ u ∈ uIcc a b) := by
      evt [s.le, hr', hu] with hl hr hu
      rw [uIcc_of_le hl] at *
      rw [uIcc_of_le hr.1] at hu
      exact ⟨hu.2, hu.1, hu.2.trans hr.2⟩
    simp only [hr]
    exact h.decay ⟨hv.mono (·.1), s.during (hv.mono (·.2)), s.during hr'⟩
  have d := Ode.sym_prop (A := l.field t) (p := q) (k := ⊤) (m := ⊤) (c := fun _ => 1)
    (τ := fun _ => 1) hm (by evt []; intros; positivity) hp
  have e {I J : Type} : Sum.elim (fun _ : I => (1:ℝ)) (fun _ : J => 1) = fun _ => 1 :=
    Sum.elim_one_one
  simp only [e, hr] at d
  exact d fun r hr => ⟨h.field (s.during hr),
    (OK.compose (Drift.id.prodMk (.const r)) (h.field (s.during hr))).drift⟩

end Rich

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
