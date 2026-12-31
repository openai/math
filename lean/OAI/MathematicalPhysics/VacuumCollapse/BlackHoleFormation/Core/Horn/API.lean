module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Weighted accuracy of trial readings

The strict E neck we use has a limiting degeneracy at both poles. To get numerical
control of the spectrum vs passage order, we must arrange the *actual* cost of rays near
the poles. We use local trial readings for this, and need to pay for the replacement.

Under pointwise tests we construct an intrinsic strict edge, controlling actual readings
on it by a high power of squared distance + floor. The main mechanism is that the small
strict toll, though degenerating, can more than pay for any cost of varying the weight
near these poles.

We work directly in the spacelike slicing. It's the regularity of a scalar Hamiltonian
we test for (the full field need not have an acceptable approximation in this slicing).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Bichar Toll SmoothBranching.World
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
sb_fix_matrix

@[expose] public section

abbrev Base := ℝ × V 3
abbrev Jet := ℝ × (Base →L[ℝ] ℝ)

/-- Spatial conormal, using ambient angular variable. -/
def normal (x : V 3) (a : Jet) : V 3 := fun i =>
  angle x i - rad x / a.1 * a.2 (0, Pi.single i 1 - angle x i • angle x)

/-- Scaled scalar Hamiltonian of the null graph equation. -/
def ham (g : Met) (μ : ℝ) (z : Base × Jet) : ℝ :=
  Bichar.ham (g (tx z.1.1 (z.2.1 • angle z.1.2))) (normal z.1.2 z.2) / μ

def E (δ : ℝ) (x : V 3) : ℝ := (δ^2 + (1 - (x 2)^2)) / 2

/-! Trial readings at test radius. Wind points in shrinking-time direction and uses
homogeneous extension. -/

def speed (g : Met) (μ R : ℝ) (q : Base) : ℝ := (read g q.1 R (angle q.2)).1 / μ

def toll (g : Met) (μ R : ℝ) (q : Base) : ℝ := (read g q.1 R (angle q.2)).2.1 / μ

def wind (g : Met) (μ R : ℝ) (q : Base) : V 3 := (rad q.2 / μ) • (read g q.1 R (angle q.2)).2.2

structure Bulk (g : Met) (μ C : ℝ) (q : Base) (a : Jet) : Prop where
  jet (i : ℕ) : i ≤ 6 → ‖iteratedFDeriv ℝ i (ham g μ) (q, a)‖ ≤ C
  convex : 0 < iteratedFDeriv ℝ 2 (ham g μ) (q, a) (fun _ => (0, 1, 0))

/-- Pointwise tests. `τ` is the tolerance on speed. Toll is charged for both
angular variations and variation of the weight; the height-drift term anticipates
the use of an auxiliary exponential weight. -/
structure Test (g : Met) (μ R : ℝ) (J n b : ℕ) (C L τ δ : ℝ) (q : Base) : Prop where
  bulk (a : Jet) : a.1 ∈ Icc 0.16 0.18 → ‖a.2‖ ≤ 1 → Bulk g μ C q a
  error (i : ℕ) : i ≤ 4 → ‖iteratedFDeriv ℝ i (speed g μ R) q‖ ≤ τ * E δ q.2 ^ (b+5*n)
  lower : E δ q.2 ^ n / C ≤ toll g μ R q
  dominates : (J+5) * ‖fderiv ℝ (wind g μ R) q‖ + (b+5*n) * |wind g μ R q 2| / E δ q.2 ≤
    toll g μ R q / 2 + L * wind g μ R q 2

def error (g : Met) (R : ℝ) (q : Base) : ℝ × V 3 :=
  actual g (edge g rim stop) q.1 (angle q.2) - (read g q.1 R (angle q.2)).2

structure Sound (g : Met) (μ R : ℝ) (J b : ℕ) (η δ : ℝ) : Prop where
  strict : StrictEdge g rim stop J
  radius (t : ℝ) (x : V 3) : rad x = 1 → |(edge g rim stop).r t x - R| ≤ η * E δ x ^ b
  faithful (q : Base) : rad q.2 = 1 →
    ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (error g R) q‖ ≤ μ * η * E δ q.2 ^ b

class API : Prop where
  solve (J n b : ℕ) (C η : ℝ) :
    0 < n → 5*n ≤ b → 1 ≤ C → 0 < η →
    ∃ τ > 0, ∀ (g : Met) (μ R L δ P : ℝ),
      0 < μ → R ∈ Icc 0.165 0.175 → L ∈ Icc 0 C → δ ∈ Ioc 0 1 →
      EdgeSetup g P rim stop J →
      (∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial g r) →
      (∀ q : Base, rad q.2 = 1 → Test g μ R J n b C L τ δ q) →
      Sound g μ R J b η δ

end

/-! ## Calculus -/

variable {x : V 3} {a : Jet} {k : ℕ∞ω}

public lemma normal_dot (x : V 3) (a : Jet) (v : V 3) :
    normal x a ⬝ᵥ v =
      angle x ⬝ᵥ v - rad x / a.1 * a.2 (0, v - (angle x ⬝ᵥ v) • angle x) := by
  induction v using Pi.single_induction with
  | zero => simp [show a.2 (0,0) = 0 from map_zero _]
  | add v w h g =>
    rw [dotProduct_add, h, g, dotProduct_add, add_smul, add_sub_add_comm,
      show ∀ p q : V 3, ((0,p+q) : Base) = (0,p)+(0,q) by simp, map_add]
    ring
  | single i r =>
    rw [show Pi.single i r = (r • Pi.single i 1 : V 3) from by ext; simp [Pi.single_apply],
      dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single,
      mul_one, mul_one, smul_eq_mul r, smul_eq_mul r, mul_smul, ← smul_sub,
      ← smul_zero r, ← Prod.smul_mk, map_smul, smul_eq_mul, normal]
    ring

public lemma normal_radial (x : V 3) (a : Jet) :
    normal x a ⬝ᵥ angle x = 1 := by
  simp [show a.2 (0,0) = 0 from map_zero _, normal_dot, rad_eq_one.mp (rad_angle _)]

public lemma normal_ne (x : V 3) (a : Jet) : normal x a ≠ 0 := by
  intro e
  simpa [e] using normal_radial x a

public lemma normal_zero (x : V 3) (r : ℝ) : normal x (r,0) = angle x := by
  ext; simp [normal]

public lemma cd_normal (hx : x ≠ 0) (hr : a.1 ≠ 0) :
    ContDiffAt ℝ k (fun y => normal y.1 y.2) (x, a) := by
  have θ := (contDiffAt_angle (k := k) hx).comp (x,a) contDiffAt_fst
  have r := (contDiffAt_rad (k := k) hx).comp (x,a) contDiffAt_fst
  refine contDiffAt_pi.mpr fun i => ?_
  have e := contDiffAt_pi.mp θ i
  exact e.sub ((r.div contDiffAt_snd.fst hr).mul
    (contDiffAt_snd.snd.clm_apply
      (contDiffAt_const.prodMk (contDiffAt_const.sub (e.smul θ)))))

public lemma speed_eq (g μ R q) : speed g μ R q = ham g μ (q,R,0) := by
  simp only [ham, normal_zero]
  rfl

variable {g : Met} {μ : ℝ} {q : Base}

public lemma cd_ham (hx : q.2 ≠ 0) (hr : a.1 ≠ 0)
    (hg : ContDiffAt ℝ k g (tx q.1 (a.1 • angle q.2)))
    (hs : Sliced (g (tx q.1 (a.1 • angle q.2)))) :
    ContDiffAt ℝ k (ham g μ) (q, a) := by
  have θ := (contDiffAt_angle (k := k) hx).comp (q,a) contDiffAt_fst.snd
  have g' := hg.comp (q,a) (contDiffAt_fst.fst.tx (contDiffAt_snd.fst.smul θ))
  have n := (cd_normal (k := k) hx hr).comp (q,a) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact ((Bichar.cd_ham hs (normal_ne _ _)).comp (q,a) (g'.prodMk n)).div_const μ

public lemma tangent_split (x : V 3) {r : ℝ} (hr : 0 < r) (v : V 3) :
    v - (angle x ⬝ᵥ v) • angle x = r • fderiv ℝ angle (r • angle x) v := by
  have ne : r • angle x ≠ 0 := smul_ne_zero hr.ne' (rad_pos_iff.mp (by simp))
  rw [fderiv_angle ne, angle_smul hr, angle_angle, rad_smul, rad_angle, abs_of_pos hr,
    mul_one, smul_inv_smul₀ hr.ne']

public lemma tangent_perp (x : V 3) {r : ℝ} (hr : 0 < r) (v : V 3) :
    angle x ⬝ᵥ fderiv ℝ angle (r • angle x) v = 0 := by
  have e := congrArg (angle x ⬝ᵥ ·) (tangent_split x hr v)
  simp only [dotProduct_sub, dotProduct_smul, rad_eq_one.mp (rad_angle _), smul_eq_mul,
    mul_one, sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left hr.ne'

private lemma normal_der {r : ℝ → ℝ} {p : ℝ → Base →L[ℝ] ℝ}
    {s t : ℝ} {l : Base →L[ℝ] ℝ} {n' : V 3}
    (hr : 0 < r t) (dr : HasDerivAt r s t) (dp : HasDerivAt p l t)
    (dn : HasDerivAt (fun u => normal x (r u, p u)) n' t) (v : V 3) :
    let d := fderiv ℝ angle (r t • angle x) v
    n' ⬝ᵥ v = -rad x * l (0,d) - s * (d ⬝ᵥ normal x (r t,p t)) := by
  let w := v - (angle x ⬝ᵥ v) • angle x
  have co : HasDerivAt (fun u => -rad x * p u (0,w)) (-rad x * l (0,w)) t :=
    (((ContinuousLinearMap.apply ℝ ℝ (0,w)).hasFDerivAt).comp_hasDerivAt t dp).const_mul _
  have e := (dr.mul (((dn.dotProduct (hasDerivAt_const t v))).sub_const (angle x ⬝ᵥ v))).unique
    (co.congr_of_eventuallyEq ?_)
  swap
  · filter_upwards [dr.continuousAt.eventually_ne hr.ne'] with u hu
    dsimp only [Pi.mul_apply, w]
    rw [normal_dot]
    field_simp
    ring
  have id (a : Jet) : normal x a ⬝ᵥ v - angle x ⬝ᵥ v = normal x a ⬝ᵥ w := by
    rw [dotProduct_sub, dotProduct_smul, normal_radial, smul_eq_mul, mul_one]
  intro d
  rw [id, dotProduct_zero, add_zero, show w = r t • d from tangent_split x hr _,
    dotProduct_smul, smul_eq_mul, dotProduct_comm _ d,
    show ((0, r t • d) : Base) = r t • (0,d) by simp, map_smul, smul_eq_mul] at e
  apply mul_left_cancel₀ hr.ne'
  linear_combination e

private lemma vertical_alt {r : ℝ → ℝ} {p : ℝ → Base →L[ℝ] ℝ}
    {a' : Jet} {t : ℝ}
    (hx : q.2 ≠ 0) (hr : 0 < r t) (hg : Regular g (tx q.1 (r t • angle q.2)))
    (dr : HasDerivAt r a'.1 t) (dp : HasDerivAt p a'.2 t) :
    let n := normal q.2 (r t,p t)
    let z := tx q.1 (r t • angle q.2)
    let d := fderiv ℝ angle (r t • angle q.2) (Bichar.vel (g z) n)
    fderiv ℝ (ham g μ) (q,r t,p t) (0,a') =
      -(force g z n ⬝ᵥ angle q.2 + d ⬝ᵥ n) / μ * a'.1 +
      a'.2 (0, (rad q.2 / μ) • -d) := by
  let Z := fun u => tx q.1 (r u • angle q.2)
  have dz : HasDerivAt Z (tx 0 (a'.1 • angle q.2)) t :=
    (hasDerivAt_const ..).tx (dr.smul_const _)
  have dn := ((cd_normal hx hr.ne' (k := 1) (a := (r t,p t))).differentiableAt_one.hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_const t q.2).prodMk (dr.prodMk dp)))
  have dh := ((cd_ham (μ := μ) (q := q) (a := (r t,p t)) hx hr.ne' hg.cd hg.sliced).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk (dr.prodMk dp))
  have dg := (hg.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dz
  have eq := dh.unique ((Bichar.deriv_ham dg dn (dz.continuousAt.eventually hg.sliced_near)
    (normal_ne _ _)).div_const μ)
  intro n z d
  refine eq.trans ?_
  simp only [Function.comp_apply, Z]
  rw [normal_der hr dr dp (x := q.2) dn, ← neg_eq_iff_eq_neg.mpr
    (hg.force (p := n) (normal_ne _ _) (a'.1 • angle q.2)),
    dotProduct_smul, smul_eq_mul,
    show ((0, (rad q.2 / μ) • -d) : Base) = -(rad q.2 / μ) • (0,d) by simp, map_smul, smul_eq_mul]
  ring

public lemma vertical (hx : q.2 ≠ 0) (hr : 0 < a.1)
    (hg : Regular g (tx q.1 (a.1 • angle q.2))) (a' : Jet) :
    let n := normal q.2 a
    let z := tx q.1 (a.1 • angle q.2)
    let d := fderiv ℝ angle (a.1 • angle q.2) (Bichar.vel (g z) n)
    fderiv ℝ (ham g μ) (q,a) (0,a') =
      -(force g z n ⬝ᵥ angle q.2 + d ⬝ᵥ n) / μ * a'.1 +
      a'.2 (0, (rad q.2 / μ) • -d) := by
  have dr : HasDerivAt (fun t => a.1 + t • a'.1) a'.1 (0:ℝ) := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a'.1).const_add a.1
  have dp : HasDerivAt (fun t => a.2 + t • a'.2) a'.2 (0:ℝ) := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const a'.2).const_add a.2
  simpa only [zero_smul, add_zero] using vertical_alt (μ := μ) (a' := a') hx
    (by simpa) (by simpa) dr dp

public lemma trial_deriv {R : ℝ} (hx : q.2 ≠ 0) (hr : 0 < R)
    (hg : Regular g (tx q.1 (R • angle q.2))) (a : Jet) :
    fderiv ℝ (ham g μ) (q,R,0) (0,a) = -toll g μ R q * a.1 + a.2 (0, wind g μ R q) := by
  have perp (v) : fderiv ℝ angle (R • angle q.2) v ⬝ᵥ angle q.2 = 0 := by
    rw [dotProduct_comm, tangent_perp _ hr]
  rw [vertical hx hr hg a, normal_zero, perp, add_zero, neg_div]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn
