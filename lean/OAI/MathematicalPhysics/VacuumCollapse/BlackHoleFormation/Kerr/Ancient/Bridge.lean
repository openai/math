module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import all Mathlib.Basic.Complex.Basic -- complex mul reduction in vring
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge.Bundle
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Proof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cartesian–angular bridge for ancient rigidity

We prove the Cartesian charge theorem from its angular counterpart.

## Notation and roadmap

In compactified coordinates x = 1/r. The physical metric is obtained
from the unphysical coframe e (translation slot of the connection)
as x⁻² times the Minkowski metric in that coframe. We use the Cartan
API rewriting perturbations in physical Poincaré components PA where
x ≠ 0 (`pproj`).

* `Bridge.Algebra` contains the pointwise identities. Directions
  d, n, p, q index the two radial nulls (outgoing and past-ingoing)
  and complex conjugate angular nulls. η is Minkowski in null basis
  (dn = pq = 1). In an internal frame E with that Gram matrix, encode
  a PA element v, Z by the covariant components in E of x v and Z
  (`enc`). In this representation the physical Killing connection
  coefficients, including the frame and x change, take exactly the
  form `Ops.conn` of the angular system. This uses just the coframe
  and curvature alignment conditions `Aligned` and the equation for
  frame derivatives, with connection coefficients Γ. In turn the
  frame derivative law follows from the coframe and metric alignment,
  direction brackets, and vanishing torsion: skew connection tables
  agreeing on antisymmetrization must agree.
* `Bridge.Bundle` defines `cart`, the polar map from the angular frame
  bundle to Cartesian coordinates; the fibers are vertical circles.
  `Xi` are the Cartesian coefficients of the horizontal differentiation
  directions (`Ang.op (some i)`). Radially these are r times
  ∂v + F∂r and ∂r in advanced coordinates (F = 1/2 − x). Angularly
  they are horizontal lifts evaluated on Cartesian functions. Their
  projected brackets are explicit. `E` is an internal null frame,
  constructed to be e applied to Xi (i.e. physical coframe applied to
  Xi/r) in Schwarzschild.
* This file puts these together. Pull Cartesian PA fields to the
  bundle, expressing values via enc and taking one-form components on
  Xi. This intertwines differential operators (`Compatible.gauge`,
  `Compatible.curl`). We check compatibility of the stationary model
  at parameter zero, using the explicit coframe formula, algebraic
  Weyl formula and that the model is a solution. The Cartesian error
  equation (Weyl curvature variation) then gives the angular system.
* Regularity does not come for free from the equations; it is
  transported both ways. In particular, an angular gauge generator
  with spin and reality gives real PA data on the bundle constant on
  fibers; this descends with regularity via local sections of cart.
* Compact radial bounds transfer uniformly in time by stationarity.
  At large r the only curvature component needed by angular rigidity
  is dpdp, gaining x³ from the scaling and boost. The charge readout can
  be transported immediately at any interior sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff ComplexConjugate
sb_fix_matrix

noncomputable section
open SmoothBranching

section

open SmoothBranching.CEFE

/-!
## Cartesian charge properties

We only need the **unmodulated** equation here. The charges are slice-local,
actually a functional of connection values on just one sphere, and conserved
without boundedness assumptions. When they vanish and with our bounds we
only have a gauge.
-/

@[expose] public section

/-- Properties of the charge readout. -/
structure Charges (T b : ℝ) (obs : (V 4 → Frm TAlg) →ₗ[ℝ] (ℝ → V 4)) : Prop where
  bound : ∃ C : ℝ, ∀ a, ContinuousOn a (dom T b) → ∀ t < T, ∀ M : ℝ, 0 ≤ M →
    (∀ z ∈ dom T b, z 0 = t → Kerr.x z = 1/4 → ‖a z‖ ≤ M) →
    ‖obs a t‖ ≤ C * M
  const : ∀ a w, Error T b a w 0 → ∀ t < T, ∀ u < T, obs a t = obs a u
  pure : ∀ a w, Error T b a w 0 → InnerBound T b a → OuterBound T b w →
    (∀ t < T, obs a t = 0) →
    ∃ h, Generator T b h ∧ ∀ z ∈ dom T b, ∀ i, a z i = connPd Model.K i h z

end

end

namespace Bridge
open scoped SmoothBranching.RealArith SmoothBranching.TensorRing.Gen

/-!
## Lifting Cartan fields to the bundle

The lift of Poincaré-valued fields to null-frame slots, and of
one-forms (pull back as well on the tangent slot, i.e., evaluate on
the scaled directions). Regularity, reality and spin; descent for
recovering gauge generators.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n

variable [Strip]

def pull (v : V 4 → PA) : Z Y := fun k y =>
  enc (x y.1) (E y) (v (cart y)) k

abbrev Form := Fin 4 → V 4 → PA

def pullOne (v : Form) : A Y := fun i k y =>
  ∑ m, Xi y i m * pull (v m) k y

def vecL (a : Fin 4) : PA →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.proj a)).comp
    (ContinuousLinearMap.fst ℝ (V 4) LorAlg)

def rotL (a b : Fin 4) : PA →L[ℝ] ℂ :=
  (lowL a b).comp (ContinuousLinearMap.snd ℝ (V 4) LorAlg)

omit [Strip] in
lemma vecL_apply (a : Fin 4) (v : PA) : vecL a v = v.1 a := rfl
omit [Strip] in
lemma rotL_apply (a b : Fin 4) (v : PA) : rotL a b v = low v.2 a b := rfl

lemma harm_pull {k : ℕ∞ω} (lo : 1 ≤ k) (hi : k ≤ ∞) {v : V 4 → PA}
    (hv : ContDiffOn ℝ k v domain) (l : Slot) :
    Harm k l.spin (pull v l) := by
  have e (i a) := (harm_E i a).of_le hi
  cases l with
  | vec i =>
    exact (harm_x.of_le hi).mul_left (Harm.sum fun a =>
      ((e i a).mul_right (Harm.const (hs a))).mul_right
        (harm_cart_clm hv lo hi (vecL a)))
  | rot b =>
    exact Harm.sum fun a => Harm.sum fun c =>
      ((e b.left a).mul (e b.right c)).mul_right (harm_cart_clm hv lo hi (rotL a c))

lemma harm_pullOne {k : ℕ∞ω} (lo : 1 ≤ k) (hi : k ≤ ∞) {v : Form}
    (hv : ∀ m, ContDiffOn ℝ k (v m) domain) (i : Dir) (l : Slot) :
    Harm k (i.spin + l.spin) (pullOne v i l) :=
  Harm.sum fun m => ((harm_Xi i m).of_le hi).mul (harm_pull lo hi (hv m) l)

lemma mirror_eval (z : Z Y) (k : Slot) (y : Point) :
    Z.mirror z k y = Z.mirror (fun l => z l y) k := by
  cases k with | vec i => rfl | rot b => cases b <;> rfl

lemma conj_pull (v : V 4 → PA) (k : Slot) (y : Point) :
    conj (pull v k y) = Z.mirror (fun l => pull v l y) k :=
  enc_real (E_frame y) _ _ _

lemma pullOne_real (v : Form) : A.mirror (pullOne v) = star (pullOne v) := by
  funext i k y
  change Z.mirror (pullOne v i.mirror) k y = conj (pullOne v i k y)
  rw [mirror_eval]
  simp only [pullOne, map_sum, map_mul, conj_Xi, conj_pull]
  cases k with
  | vec j => rfl
  | rot b =>
    simp only [rotAt_mirror, rotAt_combo]

lemma pullOne_add (v w : Form) : pullOne (v+w) = pullOne v + pullOne w := by
  funext i k y
  simp only [pullOne, pull, Pi.add_apply, enc_add]
  tensor_ring

lemma pullOne_smul (t : ℝ) (v : Form) : pullOne (t • v) = t • pullOne v := by
  funext i k y
  simp only [pullOne, pull, Pi.smul_apply, enc_smul, Complex.real_smul]
  tensor_ring

/-! Descent of gauge generators -/

lemma harm_dual (a : Fin 4) (i : Dir) :
    Harm ∞ (-i.spin) (fun y => dual (E y) a i) := by
  refine (Harm.const (hs a)).mul_left (Harm.sum fun j => ?_)
  by_cases h : j.spin = -i.spin
  · exact ((harm_E j a).mul_right (Harm.const _)).weight h
  · have zero : η j i = 0 := by
      cases i <;> cases j <;> first | rfl | exact (h (by decide)).elim
    simp only [zero, mul_zero]; exact Harm.zero

lemma harm_rot {k : ℕ∞ω} {z : Z Y} (hz : ∀ l, Harm k l.spin (z l))
    (i j : Dir) : Harm k (i.spin + j.spin) (fun y => rotAt (fun l => z l y) i j) := by
  have e (b : Bi) : Harm k (b.left.spin + b.right.spin) (z b) := hz b
  have f (b : Bi) := ((e b).weight (add_comm _ _)).neg
  cases i <;> cases j
  · exact Harm.zero
  · exact e dn
  · exact e dp
  · exact e dq
  · exact f dn
  · exact Harm.zero
  · exact e np
  · exact e nq
  · exact f dp
  · exact f np
  · exact Harm.zero
  · exact e pq
  · exact f dq
  · exact f nq
  · exact f pq
  · exact Harm.zero

lemma exists_pull {k : ℕ∞ω} (hk : k ≤ ∞) {z : Z Y}
    (hz : ∀ l, Harm k l.spin (z l)) (hr : Z.mirror z = star z) :
    ∃ v, ContDiffOn ℝ k v domain ∧ pull v = z := by
  let zy (y : Point) : Z ℂ := fun l => z l y
  let vv (y : Point) := decV (x y.1) (E y) (zy y)
  let rr (y : Point) := decR (E y) (zy y)
  have vv0 (a : Fin 4) : Harm k 0 (fun y => vv y a) := by
    have ri : Harm k 0 (fun y => (x y.1 : ℂ)⁻¹) := by
      simp only [← Complex.ofReal_inv]
      exact (Harm.realBase r_regular).of_le hk
    exact (ri.mul_right (Harm.const (hs a))).mul_left (Harm.sum fun i =>
      (((harm_dual a i).of_le hk).mul (hz i)).weight (neg_add_cancel i.spin))
  have rr0 (a b : Fin 4) : Harm k 0 (fun y => rr y a b) :=
    Harm.sum fun i => Harm.sum fun j =>
      ((((harm_dual a i).of_le hk).mul ((harm_dual b j).of_le hk)).mul
        (harm_rot hz i j)).weight (by abel)
  have vvreg (a : Fin 4) : Ck k (fun y => (vv y a).re) :=
    (vv0 a).reg.postcomp Complex.reCLM.contDiff
  have rrreg (a b : Fin 4) : Ck k (fun y => (rr y a b).re) :=
    (rr0 a b).reg.postcomp Complex.reCLM.contDiff
  let f (y : Point) : PA := (fun a => (vv y a).re, high (rr y))
  have freg : Ck k f := by
    have hv : Ck k (fun y a => (vv y a).re) := cm_pi.mpr vvreg
    have hr1 : Ck k (fun y (i : Fin 3) => (rr y i.succ 0).re) :=
      cm_pi.mpr fun i => rrreg i.succ 0
    suffices hr2 : Ck k (fun y => (high (rr y)).2) from hv.prodMk (hr1.prodMk hr2)
    refine cm_pi.mpr fun i => ?_
    fin_cases i
    · exact rrreg 3 2
    · exact rrreg 1 3
    · exact rrreg 2 1
  have feq (y y' : Point) (e : cart y = cart y') : f y = f y' := by
    have h1 : vv y = vv y' := funext fun a => (vv0 a).fiber_eq e
    have h2 : rr y = rr y' := funext fun a => funext fun b => (rr0 a b).fiber_eq e
    unfold f; rw [h1, h2]
  obtain ⟨v, cv, ve⟩ := descent freg feq
  refine ⟨v, cv, ?_⟩
  funext l y
  have h (l) : conj (zy y l) = Z.mirror (zy y) l :=
    (congrFun (congrFun hr.symm l) y).trans (mirror_eval z l y)
  rw [pull, ve]
  exact congrFun (enc_dec (x_pos y.1).ne' (E_frame y) h) l

end

/-!
## Pulling back the physical Killing connection

We work over any background satisfying the alignment conditions
on the angular bundle. Pullback intertwines the angular Poincaré
system and the physical Killing connection of that background.

In this section the only differential input on the background, beyond
regularity, is vanishing of torsion.
-/

section
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n
variable [Strip]

structure Compatible (R : V 4 → Raw) : Prop where
  aligned (y : Point) : Aligned (x y.1) (R (cart y)) (E y) (Xi y)
  cdθ (m : Fin 4) : ContDiffOn ℝ 1 (fun z => pcof (R z) m) domain
  tor (z : V 4) (hz : z ∈ domain) (m l : Fin 4) :
    pd m (fun t => pcof (R t) l) z + (pconn (R z) m).act (pcof (R z) l) =
      pd l (fun t => pcof (R t) m) z + (pconn (R z) l).act (pcof (R z) m)

variable {R : V 4 → Raw}

def dE (y : Point) (i : Dir) : Basis := fun j a =>
  op (some i) (fun z => E z j a) y

lemma der_E (y : Point) (i j : Dir) (a : Fin 4) :
    Der (some i) y (fun z => E z j a) (dE y i j a) :=
  Der.here _ _ (harm_E _ _).reg1

lemma Compatible.dE_eq (c : Compatible R) (y : Point) :
    dE y = frameTerm (x y.1) (R (cart y)) (E y) (Xi y) := by
  refine frame_law (c.aligned y) (dE y) (dXi y)
    (fun m l => pd m (fun t => pcof (R t) l) (cart y))
    (c.tor _ (cart_mem y)) ?_ ?_ (dXi_br y)
  · intro i j k
    have eq := (Der.sum fun a =>
      ((der_E y i j a).mul_const (hs a)).mul (der_E y i k a)).eq
    simp only [fun z => (E_frame z).dot j k, op_const, Pi.zero_apply] at eq
    exact eq.symm
  · intro i j a
    have eq := (Der.sum fun m =>
      ((der_x y i).mul (der_Xi y i j m)).mul
        (der_cart_vec (c.cdθ m) a i y)).eq
    simp only [fun z => (c.aligned z).theta j a] at eq
    exact eq

lemma der_pull {v : V 4 → PA} (hv : ContDiffOn ℝ 1 v domain)
    (y : Point) (i : Dir) (k : Slot) :
    Der (some i) y (pull v k)
      (dEnc (x y.1) (E y) (-dil (x y.1) i * x y.1) (dE y i) (v (cart y)) k +
        ∑ m, Xi y i m * enc (x y.1) (E y) (pd m v (cart y)) k) := by
  cases k with
  | vec j =>
    have h := (der_x y i).mul (Der.sum fun a =>
      ((der_E y i j a).mul_const (hs a)).mul (der_cart hv (vecL a) i y))
    refine h.congr ?_
    simp only [dEnc, enc, vecL_apply]
    tensor_ring!
  | rot b =>
    have h := Der.sum fun a => Der.sum fun e =>
      ((der_E y i b.left a).mul (der_E y i b.right e)).mul
        (der_cart hv (rotL a e) i y)
    refine h.congr ?_
    simp only [dEnc, enc, rotL_apply]
    tensor_ring!

lemma conn_eval (y : Point) (z : Z Y) (i : Dir) (k : Slot) :
    ops.conn i z k y =
      (staticOps (x y.1)).conn i (fun l => z l y) k := by
  cases k with
  | vec j => cases i <;> cases j <;> rfl
  | rot b => cases i <;> cases b <;> rfl

lemma bracket_eval (y : Point) (a : A Y) (b : Bi) (k : Slot) :
    ops.bracket a b k y =
      -∑ i, br (x y.1) b.left b.right i * a i k y := by
  refine Eq.trans ?_ (bracket_static (x y.1) (fun i k => a i k y) k b)
  cases b <;> rfl

lemma Compatible.gauge (c : Compatible R) {v : V 4 → PA}
    (hv : ContDiffOn ℝ 1 v domain) :
    ops.gauge (pull v) = pullOne (fun m => connPd (pkconn ∘ R) m v) := by
  funext i k y
  change op (some i) (pull v k) y + ops.conn i (pull v) k y = _
  rw [(der_pull hv y i k).eq, conn_eval, c.dE_eq]
  have point : (fun k => pull v k y) = enc (x y.1) (E y) (v (cart y)) := rfl
  rw [point, add_right_comm, (c.aligned y).dEnc_conn]
  simp only [pullOne, pull, connPd, enc_add, Function.comp_apply]
  have pk (m) : pkconn (R (cart y)) m (v (cart y)) =
      pkw (R (cart y)) m (v (cart y)) := rfl
  simp only [pk]
  tensor_ring!

lemma mixed_pullOne {v : Form} (hv : ∀ m, ContDiffOn ℝ 1 (v m) domain)
    (y : Point) (i j : Dir) (k : Slot) :
    ops.mixed (pullOne v) i j k y =
      (∑ m, dXi y i j m * pull (v m) k y) +
      (∑ m, Xi y j m * ops.gauge (pull (v m)) i k y) := by
  have reg (m) := (der_pull (hv m) y i k).reg
  have der := Der.sum fun m =>
    (der_Xi y i j m).mul (Der.here (some i) y (reg m))
  change op (some i) _ y + ops.conn i (pullOne v j) k y = _
  rw [conn_eval]
  unfold pullOne
  rw [der.eq, conn_combo _ (Xi y j) (fun m k => pull (v m) k y)]
  have e : ops.diff i k.spin = op (some i) := rfl
  simp only [Ops.gauge, Pi.add_apply, e, conn_eval]
  tensor_ring!

lemma Compatible.curl (c : Compatible R) {v : Form}
    (hv : ∀ m, ContDiffOn ℝ 1 (v m) domain)
    (y : Point) (b : Bi) (k : Slot) :
    ops.curl (pullOne v) b k y =
      ∑ m, ∑ l, Xi y b.left m * Xi y b.right l *
        enc (x y.1) (E y)
          (connPd (pkconn ∘ R) m (v l) (cart y) -
           connPd (pkconn ∘ R) l (v m) (cart y)) k := by
  have brk (m) := sub_eq_iff_eq_add.mp (dXi_br y b.left b.right m)
  rw [Ops.curl, Pi.add_apply, Pi.sub_apply,
    mixed_pullOne hv, mixed_pullOne hv, bracket_eval]
  simp only [fun m => c.gauge (hv m), pullOne, pull, enc_sub, brk]
  tensor_ring!

lemma Compatible.pullOne_inj (c : Compatible R) {v w : Form}
    (h : pullOne v = pullOne w) (m : Fin 4) {z : V 4} (hz : z ∈ domain) :
    v m z = w m z := by
  obtain ⟨y, rfl⟩ := cart_surj hz
  apply enc_inj (x_pos y.1).ne' (E_frame y)
  funext k
  exact (c.aligned y).cancel (fun m => pull (v m) k y) (fun m => pull (w m) k y)
    (fun i => congrFun (congrFun (congrFun h i) k) y) m

theorem Compatible.descend_gauge (c : Compatible R) {v : Form} {z : Z Y}
    (h : Gauged (pullOne v) z) :
    ∃ f, ContDiffOn ℝ 2 f domain ∧
      ∀ m y, y ∈ domain → v m y = connPd (pkconn ∘ R) m f y := by
  have hz (k : Slot) : Harm 2 k.spin (z k) :=
    ⟨h.reg k, (h.reg k).of_le (by decide), h.spin k⟩
  obtain ⟨f, hf, rfl⟩ := exists_pull (by decide) hz h.real
  refine ⟨f, hf, fun m y hy => ?_⟩
  exact c.pullOne_inj (h.eq.trans (c.gauge (hf.of_le (by decide)))) m hy

end

/-!
## Matching the static metric

Compatibility of the Cartesian implementation of Schwarzschild.
In this hyperboloidal gauge the slices have radial slope `slope`.
-/

section
open SmoothBranching.CEFE Dir Bi Slot Coordinates

open Set Filter
open scoped Topology

/-- Radial time tilt in the model hyperboloidal gauge at parameter zero. -/
def slope (a : ℝ) : ℝ :=
  a ^ 2 * Model.b 0 a / (1 - Model.s 0 a)

variable {a : ℝ}

lemma shift_pos (ha : 0 < a) (hz : a ∈ Model.band) :
    0 < 1 - Model.s 0 a := by
  by_cases hf : a ≤ 2/5
  · have hP := Model.P_pos Model.zero_small ha hf
    have h := Model.blend_mem a
    unfold Model.s
    have : 0 < 1 - Model.P 0 a := sub_pos.mpr (Model.P_lt_one Model.zero_small hz)
    rarith [h.2 * this, hP]
  · rarith [Model.s_nonpos Model.zero_small hz (by rarith [hf])]

lemma slope_mul (ha : 0 < a) (hz : a ∈ Model.band) :
    a ^ 2 * Model.b 0 a = slope a * (1 - Model.s 0 a) :=
  (div_mul_cancel₀ _ (shift_pos ha hz).ne').symm

lemma slope_eq (ha : 0 < a) (hz : a ∈ Model.band) :
    1 - (1/2 - a) * slope a = (1 - Model.s 0 a) / 2 := by
  apply mul_right_cancel₀ (shift_pos ha hz).ne'
  have pr := Model.profile Model.zero_small a
  rw [Model.P_zero] at pr
  rarith [slope_mul ha hz * (1/2 - a), pr]

lemma band_of {a c : ℝ} (hc : c ≤ 2/3) (h : a ∈ Ioo 0 c) :
    a ∈ Model.band :=
  ⟨by rarith [h.1], by rarith [h.2, hc]⟩

abbrev modelStrip (t c : ℝ) (lo : 1/2 < c) (hi : c ≤ 2/3) : Strip where
  top := t
  edge := c
  horizon := lo
  upper := hi
  slope := slope
  smooth :=
    ((contDiffOn_id.pow 2).mul (Model.contDiff_b Model.zero_small).contDiffOn).div
      (contDiffOn_const.sub (Model.contDiff_s 0).contDiffOn)
      fun _ hz => (shift_pos hz.1 (band_of hi hz)).ne'
  tilt _ hz :=
    div_pos (mul_pos (pow_pos hz.1 _) (Model.b_pos Model.zero_small (band_of hi hz)))
      (shift_pos hz.1 (band_of hi hz))
  space _ hz := by
    rw [slope_eq hz.1 (band_of hi hz)]
    exact half_pos (shift_pos hz.1 (band_of hi hz))
  outer := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/5 by norm_num)] with a ha
    have hh := band_of (by norm_num) ha
    have h := slope_eq ha.1 hh
    rw [Model.s_far _ ha.2.le, Model.P_zero] at h
    have nz : 1/2 - a ≠ 0 := by rarith [ha.2]
    apply mul_left_cancel₀ nz
    rarith [h, mul_inv_cancel₀ nz]

variable [Strip]

lemma domain_band {z : V 4} (hz : z ∈ domain) : Kerr.x z ∈ Model.band :=
  band_of Strip.upper hz.2

lemma base_band (c : Base) : x c ∈ Model.band :=
  band_of Strip.upper (x_mem c)

section
variable (h : Strip.slope = slope) (c : Base)

lemma rx : r c * x c = 1 := inv_mul_cancel₀ (x_pos c).ne'

include h

lemma factor : 1 - F c * b c = (1 - Model.s 0 (x c)) / 2 := by
  rw [b_apply, h]
  exact slope_eq (x_pos c) (base_band c)

lemma boost_far (hc : x c ≤ 1/5) : boost c = F c * x c := by
  change r c * (1 - F c * b c) = _
  rw [factor h, Model.s_far _ hc, Model.P_zero, F_apply]
  rarith [rx c * ((1/2 - x c) * x c)]

lemma B_rel : Model.b 0 (x c) * x c = 2 * boost c * b c := by
  change _ = 2 * (r c * (1 - F c * b c)) * b c
  rw [factor h, b_apply, h]
  rarith [slope_mul (x_pos c) (base_band c) * r c,
    rx c * (Model.b 0 (x c) * x c)]

lemma f_rel : Model.f 0 (x c) * boost c = F c * x c := by
  have nz := (Model.b_pos Model.zero_small (base_band c)).ne'
  have fB : Model.f 0 (x c) * Model.b 0 (x c) = 1 + Model.s 0 (x c) :=
    div_mul_cancel₀ _ nz
  apply mul_right_cancel₀ nz
  rarith [fB * boost c, factor h c * boost c, B_rel h c * F c]

omit h in
lemma dt : D t c = boost c := by rw [D_t]; rfl

lemma α_rel (i : Dir) :
    Model.f 0 (x c) * baseD i t c + baseD i x c = timeC i c - radialC i c := by
  cases i <;> simp only [baseD, dt, D_x, N_t, N_x, Pi.neg_apply, Pi.mul_apply,
    Pi.zero_apply, timeC, radialC]
  · rarith [f_rel h c]
  · have rel : x c * boost c = 1 - F c * b c := by
      change x c * (r c * (1 - F c * b c)) = _
      rarith [rx c * (1 - F c * b c)]
    have nz := (boost_pos c).ne'
    apply mul_right_cancel₀ nz
    rarith [f_rel h c * (r c * b c), rel, rx c * (F c * b c), inv_mul_cancel₀ nz]
  all_goals ring

lemma β_rel (i : Dir) :
    (1 - Model.s 0 (x c)) / 2 * baseD i t c - Model.b 0 (x c) / 2 * baseD i x c =
      (timeC i c + radialC i c) / 2 := by
  rw [← factor h]
  cases i <;> simp only [baseD, dt, D_x, N_t, N_x, Pi.neg_apply, Pi.mul_apply,
    Pi.zero_apply, timeC, radialC]
  · rarith [B_rel h c * F c]
  · have e : boost c = r c * (1 - F c * b c) := rfl
    rarith [B_rel h c, e * b c]
  all_goals ring

end

open Ang hiding n

section
variable (h : Strip.slope = slope) (y : Point) (i : Dir)

lemma Xi_t :
    ∑ m, Xi y i m * e4 m 0 = (baseD i t y.1 : ℂ) := by
  simp [e4, Pi.single_apply, apply_ite]
  rfl

lemma Xi_x :
    ∑ m, Xi y i m * fderiv ℝ Kerr.x (cart y) (e4 m) = (baseD i x y.1 : ℂ) := by
  have cd : ContDiffOn ℝ 1 Kerr.x domain :=
    fun _ hz => (contDiffAt_x (Model.band_lt (domain_band hz))).contDiffWithinAt
  refine (der_cart cd Complex.ofRealCLM i y).eq.symm.trans ?_
  simp only [cart_x]
  exact ((horizontal_base x_regular).deriv i y).eq

lemma Xi_gamma (a : Fin 3) :
    ∑ m, Xi y i m * Model.γ 0 (cart y) (e4 m) a = axisD a i y.2 := by
  simp only [Model.γ, Model.c_zero, Model.δ_zero, zero_smul, add_zero]
  have cd : ContDiffOn ℝ 1 ang domain :=
    fun _ hz => (contDiffAt_ang (Model.band_lt (domain_band hz))).contDiffWithinAt
  refine (der_cart_vec cd a i y).eq.symm.trans ?_
  simp only [cart_ang]
  exact ((horizontal_axis a).deriv i y).eq

include h

lemma Xi_alpha :
    ∑ m, Xi y i m * Model.α 0 (cart y) (e4 m) =
      (timeC i y.1 : ℂ) - radialC i y.1 := by
  rw [← Complex.ofReal_sub, ← α_rel h]
  simp only [Model.α, Model.θ_zero, Model.q_zero, cart_x, one_mul]
  push_cast
  rw [← Xi_t y i, ← Xi_x y i]
  tensor_ring!

lemma Xi_beta :
    ∑ m, Xi y i m * Model.β 0 (cart y) (e4 m) =
      ((timeC i y.1 : ℂ) + radialC i y.1) / 2 := by
  rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← β_rel h]
  simp only [Model.β, Model.k, Model.θ_zero, Model.q_zero, cart_x, mul_one]
  push_cast
  rw [← Xi_t y i, ← Xi_x y i]
  tensor_ring!

lemma model_co (a : Fin 4) :
    ∑ m, Xi y i m * Model.E 0 (cart y) (e4 m) a = E y i a := by
  refine Fin.cases ?_ (fun b => ?_) a
  · simp only [Model.E, Model.N, Model.L, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tx_zero, E_zero]
    push_cast
    simp only [add_zero, mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, Xi_alpha h, Xi_beta h]
    ring
  · simp only [Model.E, Model.N, Model.L, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tx_succ, Pi.neg_apply, cart_ang, E_succ]
    push_cast
    rw [show row b 2 y.2 = (Ang.n y.2 b : ℂ) from rfl]
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, Xi_alpha h, Xi_beta h, Xi_gamma]
    ring

end

section
open scoped SmoothBranching.VRing
omit [Strip]

def hg (w : V 3) (a b : V 4) : ℝ :=
  -(a 0 * b 0) + dot w (tail a) * dot w (tail b)

lemma hg_e4 (w : V 3) :
    ∀ i k, (hg w (e4 i) (e4 k) : ℂ) = radialForm w i k := by
  simp only [← funext_iff]
  apply inj; vring

lemma md_e4 : ∀ i k, (mdot (e4 i) (e4 k) : ℂ) = flat i k := by
  simp only [← funext_iff]
  apply inj; vring

lemma low_md (M : LorAlg) :
    ∀ i j, low M i j = (mdot (e4 i) (M.act (e4 j)) : ℂ) := by
  simp only [← funext_iff]
  apply inj; vring

def psi (w : V 3) (M : LorAlg) : LorAlg :=
  ((3 * dot w M.1) • w - M.1, (3 * dot w M.2) • w - M.2)

set_option backward.isDefEq.respectTransparency.types false in
lemma psi_zero (z : V 4) (M : LorAlg) : Model.psi 0 z M = psi (ang z) M := by
  simp [Model.psi, Model.psiRe, Model.psiIm, Model.quad, psi, Model.dot_eq]

lemma psi_sch {w : V 3} (hw : dot w w = 1) (a b c e : V 4) :
    mdot a ((psi w (skew c e)).act b) =
      -(mdot a c * mdot b e - mdot a e * mdot b c) +
      3 * (hg w a c * hg w b e - hg w a e * hg w b c +
        ((mdot a c - hg w a c) * (mdot b e - hg w b e) -
          (mdot a e - hg w a e) * (mdot b c - hg w b c))) := by
  vring_mod [hw]

end

lemma model_curvature (y : Point) :
    nullW (E y) (weyl (Model.raw 0 (cart y))) = sch η radial := by
  refine nullW_sch (E_frame y) _ ?_ (E_radial y)
  have hn : dot (Ang.n y.2) (Ang.n y.2) = 1 := by
    rw [Model.dot_eq]
    exact rad_eq_one.mp (rad_n _)
  funext a b c e
  rw [slotW, ← on₂_e4, Model.on₂_weyl_raw Model.zero_small (domain_band (cart_mem y)),
    psi_zero, cart_ang, low_md, psi_sch hn]
  simp only [sch, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_ofNat, md_e4, hg_e4]

lemma model_aligned (h : Strip.slope = slope) (y : Point) :
    Aligned (x y.1) (Model.raw 0 (cart y)) (E y) (Xi y) :=
  ⟨(x_pos _).ne', cart_x y, E_frame y, model_co h y, model_curvature y⟩

lemma model_reg : ContDiffOn ℝ ∞ (Model.raw 0) domain :=
  fun _ hz => (Model.contDiffAt_raw Model.zero_small (domain_band hz)).contDiffWithinAt

lemma model_Ω {z : V 4} (hz : z ∈ domain) : (Model.raw 0 z).I.Ω ≠ 0 := hz.2.1.ne'

lemma model_vac [Model.Solution] {z : V 4} (hz : z ∈ domain) :
    RawVac (Model.raw 0) z :=
  Model.rawVac Model.zero_small (domain_band hz)

lemma model_compatible [CartanAPI] [Model.Solution] (h : Strip.slope = slope) :
    Compatible (Model.raw 0) where
  aligned := model_aligned h
  cdθ m := by
    have ch : ContDiffOn ℝ 1 (Model.raw 0) domain := model_reg.of_le (by decide)
    exact (ch.fst.fst.inv (fun _ hz => model_Ω hz)).smul
      ((contDiff_apply ℝ TAlg m).comp_contDiffOn ch.snd.fst).snd.fst
  tor _ hz := CartanAPI.ptorsion (model_vac hz) (model_Ω hz)

end

/-!
## Charges in Cartesian coordinates

Applying angular rigidity: pull the error to the bundle, gauge there
when charges vanish, descend the generator, and lift it via the inverse
of physical projection. The compact curvature bounds are not needed;
at the infinite end the outgoing two-slot contraction gains powers
through the boost.
-/

section
open scoped SmoothBranching.PolyFamily
open SmoothBranching.CEFE Dir Bi Slot

open Ang hiding n
open Set Filter
open scoped Topology

abbrev Field := V 4 → Frm TAlg

def projected (a : Field) : Form :=
  fun m z => pproj (Model.I z) (a z m)

variable [Strip]

def pullField : Field →ₗ[ℝ] A Y where
  toFun a := pullOne (projected a)
  map_add' _ _ := Eq.trans
    (congrArg pullOne (funext fun _ => funext fun _ => Lin.pproj₂_add ..)) (pullOne_add ..)
  map_smul' _ _ := Eq.trans
    (congrArg pullOne (funext fun _ => funext fun _ => Lin.pproj₂_smul ..)) (pullOne_smul ..)

abbrev Solves (a : Field) (w : V 4 → Two LorAlg) :=
  Error Strip.top Strip.edge a w 0

variable {a : Field} {w : V 4 → Two LorAlg}

lemma projected_reg (ha : ContDiffOn ℝ 20 a domain) (m : Fin 4) :
    ContDiffOn ℝ 20 (projected a m) domain := by
  change ContDiffOn ℝ 20 (fun z => pproj (Model.I z) (a z m)) domain
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  poly_fam [Model.I]
  · exact (model_reg.fst.contDiffAt (isOpen_dom.mem_nhds hz)).of_le (by decide)
  · exact ha.contDiffAt (isOpen_dom.mem_nhds hz)
  · exact model_Ω hz

section
open SmoothBranching.Extensions
variable [CartanAPI] [Model.Solution]
  (h : Strip.slope = slope) (e : Solves a w)
include e

lemma projected_curl {z : V 4} (hz : z ∈ domain) (m l : Fin 4) :
    connPd (pkconn ∘ Model.raw 0) m (projected a l) z -
      connPd (pkconn ∘ Model.raw 0) l (projected a m) z =
    (0, Kerr.x z • on₂ (w z) ((Model.raw 0 z).A m).e ((Model.raw 0 z).A l).e) := by
  have da := (e.cd_a.contDiffAt (isOpen_dom.mem_nhds hz)).differentiableAt (by decide)
  refine (CartanAPI.pproj_curl (model_vac hz) (model_Ω hz) da (e.stab z hz) m l).symm.trans ?_
  have hc := e.curl z hz m l
  simp only [Pi.zero_apply, map_zero, smul_zero, sub_self, add_zero] at hc
  change pproj (Model.I z) (connCurl Model.K m l a z) = _
  rw [hc, pproj_insertJ, Model.I_Ω]

include h

lemma curl_vec (y : Point) (b : Bi) (i : Dir) :
    ops.curl (pullField a) b i y = 0 := by
  refine ((model_compatible h).curl
    (fun m => (projected_reg e.cd_a m).of_le (by decide)) y b i).trans ?_
  simp only [projected_curl e (cart_mem y), enc, Pi.zero_apply, Complex.ofReal_zero,
    mul_zero, Finset.sum_const_zero]

lemma curl_rot (y : Point) (b c : Bi) :
    ops.curl (pullField a) b c y =
      x y.1 * nullW (E y) (w (cart y)) c.left c.right b.left b.right := by
  refine ((model_compatible h).curl
    (fun m => (projected_reg e.cd_a m).of_le (by decide)) y b c).trans ?_
  simp only [projected_curl e (cart_mem y), enc, low_smul, low_on₂, nullW, slotW, cart_x]
  tensor_ring! [(model_aligned h y).co]

lemma good : Good (pullField a) := by
  have hr := harm_pullOne (by decide) (by decide) (projected_reg e.cd_a)
  refine ⟨fun i k => (hr i k).reg.of_le (by decide), fun i k => (hr i k).spin,
    pullOne_real _, ?_⟩
  have wy (y) : IsWeyl (fun b k => ops.curl (pullField a) b k y) :=
    isWeyl_nullW (E_frame y) (e.weyl _ (cart_mem y)) _ (curl_vec h e y) _ (curl_rot h e y)
  exact
    { tor := fun b i => funext fun y => (wy y).tor b i
      sym := fun b c => funext fun y => (wy y).sym b c
      dd := funext fun y => (wy y).dd
      nn := funext fun y => (wy y).nn
      pp := funext fun y => (wy y).pp
      qq := funext fun y => (wy y).qq
      tr := funext fun y => (wy y).tr
      diag := funext fun y => (wy y).diag
      alt := funext fun y => (wy y).alt
      dP := funext fun y => (wy y).dP
      nP := funext fun y => (wy y).nP
      dQ := funext fun y => (wy y).dQ
      nQ := funext fun y => (wy y).nQ }

theorem pure_of_gauged {z : Z Y} (hg : Gauged (pullField a) z) :
    ∃ g, Generator Strip.top Strip.edge g ∧
      ∀ y ∈ domain, ∀ i, a y i = connPd Model.K i g y := by
  obtain ⟨f, cf, hf⟩ := (model_compatible h).descend_gauge (v := projected a) hg
  let g y := plift (Model.I y) (f y)
  have gen : Generator Strip.top Strip.edge g := by
    refine ⟨fun y hy => ContDiffAt.contDiffWithinAt ?_, fun _ hy => plift_act (model_Ω hy) _⟩
    unfold g
    poly_fam [Model.I]
    · exact (model_reg.fst.contDiffAt (isOpen_dom.mem_nhds hy)).of_le (by decide)
    · exact cf.contDiffAt (isOpen_dom.mem_nhds hy)
    · exact model_Ω hy
  refine ⟨g, gen, fun y hy i => ?_⟩
  have ev : ∀ᶠ u in 𝓝 y, u ∈ domain := isOpen_dom.mem_nhds hy
  have dg := (gen.cd.contDiffAt (isOpen_dom.mem_nhds hy)).differentiableAt (by decide)
  have stab := CartanAPI.connPd_stab (i := i) (model_vac hy) dg (ev.mono gen.stab)
  change _ = connPd (kconn ∘ Model.raw 0) i g y
  rw [← plift_pproj (model_Ω hy) (e.stab y hy i), ← plift_pproj (model_Ω hy) stab]
  apply congrArg (plift _)
  rw [CartanAPI.pproj_conn (model_vac hy) (model_Ω hy) dg (gen.stab y hy)]
  refine (hf i y hy).trans ?_
  have he : f =ᶠ[𝓝 y] (fun u => pproj (Model.raw 0 u).I (g u)) :=
    ev.mono fun u hu => (pproj_plift (model_Ω hu) (f u)).symm
  rw [connPd, he.pd_eq, he.eq_of_nhds]
  rfl

end

def localPull (y : Point) : Frm TAlg →L[ℝ] A ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun u i k => pullField (fun _ => u) i k y
    map_add' := fun u v => congrArg (fun f : A Y => fun i k => f i k y)
      (map_add pullField (fun _ => u) (fun _ => v))
    map_smul' := fun r u => congrArg (fun f : A Y => fun i k => f i k y)
      (map_smul pullField r (fun _ => u)) }

lemma localPull_eq {y z : Point} (he : x y.1 = x z.1) (hs : y.2 = z.2) :
    localPull y = localPull z := by
  refine ContinuousLinearMap.ext fun a => ?_
  funext i k
  change pullOne (projected (fun _ => a)) i k y = pullOne (projected (fun _ => a)) i k z
  simp only [pullOne, pull, projected, Xi_eq he hs, E_eq he hs, he,
    Model.I_eq_of_sp_eq (sp_cart_eq he hs)]

lemma continuous_localPull : Continuous localPull :=
  continuous_clm_apply.mpr fun u => continuous_pi fun i => continuous_pi fun k =>
    (harm_pullOne (by decide) (by decide)
      (projected_reg (a := fun _ => u) contDiffOn_const) i k).reg.continuous

lemma continuous_pull (ca : ContinuousOn a domain) (i : Dir) (k : Slot) :
    Continuous (pullField a i k) := by
  have cc := continuous_localPull.clm_apply (ca.comp_continuous reg_cart.continuous cart_mem)
  exact continuous_pi_iff.mp (continuous_pi_iff.mp cc i) k

open SmoothBranching.ADS (S3)

lemma bound_pull {l u : ℝ} (hl : 0 < l) (hu : u < Strip.edge) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Field) (i : Dir) (k : Slot) (y : Point), x y.1 ∈ Icc l u →
      ‖pullField a i k y‖ ≤ C * ‖a (cart y)‖ := by
  let c (r : Icc l u) : Base :=
    ⟨(Strip.top - 1, r), sub_one_lt Strip.top, hl.trans_le r.prop.1, lt_of_le_of_lt r.prop.2 hu⟩
  have cc : Continuous c := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have cf : Continuous (fun z : Icc l u × S3 => localPull (c z.1, z.2)) :=
    continuous_localPull.comp ((cc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨C, b⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max C 0, le_max_right .., fun a i k y hy => ?_⟩
  have by' : ‖localPull y‖ ≤ C := by
    rw [localPull_eq (y := y) (z := (c ⟨_, hy⟩, y.2)) rfl rfl]
    exact b (⟨_, hy⟩, y.2) trivial
  let vi := localPull y (a (cart y))
  exact (norm_le_pi_norm (vi i) k).trans ((norm_le_pi_norm vi i).trans
    ((localPull y).le_of_opNorm_le (by'.trans (le_max_left ..)) _))

/-- Outgoing spin-two curvature in the frame with unit boost. -/
def unscaled (y : Point) : Two LorAlg →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun w => (boost y.1 : ℂ)⁻¹ ^ 2 * nullW (E y) w d p d p
    map_add' := by
      intros
      simp only [nullW, slotW, ← on₂_e4, Lin.on₂₁_add, low_add]
      tensor_ring
    map_smul' := by
      intros
      simp only [nullW, slotW, ← on₂_e4, Lin.on₂₁_smul, low_smul,
        RingHom.id_apply, Complex.real_smul]
      tensor_ring }

lemma boost_nz (c : Base) : (boost c : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (boost_pos c).ne'

lemma continuous_unscaled : Continuous unscaled := by
  refine continuous_clm_apply.mpr (fun w => ?_)
  have cb : Continuous (fun y : Point => (boost y.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (boost_reg.continuous.comp continuous_fst)
  refine ((cb.inv₀ (fun _ => boost_nz _)).pow 2).mul ?_
  change Continuous (fun y => nullW (E y) w d p d p)
  unfold nullW
  iterate 4
    apply continuous_finsetSum
    intro _ _
  iterate 4
    refine Continuous.mul ?_ (harm_E _ _).reg.continuous
  exact continuous_const

lemma nullW_scale (c c' : Base) (s : S3) (w : Two LorAlg) :
    nullW (E (c, s)) w d p d p = (boost c : ℂ)^2 * unscaled (c', s) w := by
  have ed (i : Fin 4) :
      E (c, s) d i = (boost c : ℂ) * (boost c' : ℂ)⁻¹ * E (c', s) d i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [E_zero, timeC, mul_assoc, inv_mul_cancel₀ (boost_nz c'), mul_one]
    · simp only [E_succ, radialC, axisD, Pi.zero_apply, add_zero, mul_assoc,
        inv_mul_cancel_left₀ (boost_nz c')]
  have ep : E (c, s) p = E (c', s) p := rfl
  change _ = _ * ((boost c' : ℂ)⁻¹ ^ 2 * nullW (E (c', s)) w d p d p)
  simp only [nullW, ed, ep]
  tensor_ring

omit [Strip] in lemma quarter_lo : (0:ℝ) < 1/4 := by norm_num
lemma quarter_hi : 1/4 < Strip.edge := lt_trans (by norm_num) Strip.horizon

def quarter (v : ℝ) : Base :=
  ⟨(if v < Strip.top then v else Strip.top - 1, 1/4),
    by dsimp; split; assumption; exact sub_one_lt Strip.top,
    quarter_lo, quarter_hi⟩

lemma bound_outgoing (h : Strip.slope = slope) :
    ∃ C ≥ (0:ℝ), ∀ (y : Point) (w : Two LorAlg), x y.1 ≤ 1/5 →
      ‖x y.1 * nullW (E y) w d p d p‖ ≤ x y.1 ^ 3 * (C * ‖w‖) := by
  let o := quarter 0
  have co : Continuous (fun s => unscaled (o, s)) :=
    continuous_unscaled.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, b⟩ := isCompact_univ.exists_bound_of_continuousOn co.continuousOn
  refine ⟨max C 0, le_max_right .., ?_⟩
  rintro ⟨c, s⟩ w hc
  simp only
  rw [nullW_scale c o, ← mul_assoc, norm_mul]
  apply mul_le_mul _ ((unscaled (o, s)).le_of_opNorm_le
    ((b s trivial).trans (le_max_left ..)) w) (norm_nonneg _) (pow_nonneg (x_pos c).le _)
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (x_pos c).le, Real.norm_of_nonneg (boost_pos c).le]
  have one : boost c ≤ x c := by
    rw [boost_far h c hc, F_apply]
    rarith [x_pos c, x_pos c * x_pos c]
  rarith [one * x_pos c * boost_pos c, one * x_pos c * x_pos c]

lemma estimates [CartanAPI] [Model.Solution]
    (h : Strip.slope = slope) (e : Solves a w)
    (inner : InnerBound Strip.top Strip.edge a)
    (outer : OuterBound Strip.top Strip.edge w) :
    Estimates (pullField a) where
  bdd i k l u hl hu := by
    obtain ⟨C, C0, b⟩ := bound_pull hl hu
    obtain ⟨M, g⟩ := inner l u hl hu
    exact ⟨C * M, fun y hy => (b a i k y hy).trans
      (mul_le_mul_of_nonneg_left (g _ (cart_mem y) (by rwa [cart_x])) C0)⟩
  far := by
    obtain ⟨C, C0, b⟩ := bound_outgoing h
    obtain ⟨r, r0, M, g⟩ := outer
    refine ⟨1/8, ⟨by norm_num, by norm_num⟩, min r (1/5),
      lt_min r0 (by norm_num), C * M, fun y hy => ?_⟩
    rw [curl_rot h e]
    obtain ⟨hr, hf⟩ := le_min_iff.mp hy
    apply le_trans (b y _ hf)
    have gw := g _ (cart_mem y) (by rwa [cart_x])
    rw [cart_x] at gw
    rw [show (1/8:ℝ) = (3:ℕ) + (-23/8:ℝ) by norm_num,
      Real.rpow_add (x_pos _), Real.rpow_natCast]
    rarith [gw * C0 * x_pos y.1 * x_pos y.1 * x_pos y.1]

def observer (L : A Y →ₗ[ℝ] Base → V 4) : Field →ₗ[ℝ] ℝ → V 4 where
  toFun a v := L (pullField a) (quarter v)
  map_add' a b := by simp only [map_add]; rfl
  map_smul' t a := by simp only [map_smul]; rfl

lemma charges [CartanAPI] [Model.Solution] (h : Strip.slope = slope)
    {L : A Y →ₗ[ℝ] Base → V 4} (hl : IsCharge L) :
    Charges Strip.top Strip.edge (observer L) where
  bound := by
    obtain ⟨C, C0, b⟩ := bound_pull quarter_lo quarter_hi
    obtain ⟨D, _, g⟩ := hl.bounded (1/4)
    refine ⟨D * C, fun a ca v hv M m0 ha => ?_⟩
    have ht : t (quarter v) = v := ite_eq_left hv
    rw [mul_assoc]
    refine g _ (continuous_pull ca) (quarter v) rfl _ (mul_nonneg C0 m0) (fun i k s => ?_)
    refine (b a i k (quarter v, s) ⟨le_rfl, le_rfl⟩).trans ?_
    exact mul_le_mul_of_nonneg_left (ha _ (cart_mem _) ht (cart_x _)) C0
  const _ _ e _ _ _ _ := hl.conserved (good h e) _ _
  pure a w e inner outer ho := by
    let o := quarter 0
    have gd := good h e
    have zero : L (pullField a) = 0 := funext fun c =>
      (hl.conserved gd c (quarter (t o))).trans (ho _ (t_lt o))
    obtain ⟨z, hz⟩ := hl.kernel gd (estimates h e inner outer) zero
    exact pure_of_gauged h e hz

omit [Strip] in
/-- Cartesian charges: interpolate linearized solutions modulo gauge. -/
public theorem exists_charges [CartanAPI] [Model.Solution]
    (T b : ℝ) (lo : 1/2 < b) (hi : b ≤ 2/3) :
    ∃ obs, Charges T b obs := by
  let := modelStrip T b lo hi
  obtain ⟨L, hl⟩ := Ang.rigidity
  exact ⟨observer L, charges rfl hl⟩

end

end Bridge

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
