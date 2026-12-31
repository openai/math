module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjStatic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Calculus.Deriv.Abs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The constraint adjoint for conformally flat data

For time-symmetric data with spatial metric $w ^ 4 I$, derive the simpler static
equations for an adjoint solution. We compute the linearization in
cofactor-momentum variables as used throughout. On symmetric inputs write
the lower-order term of the scalar constraint in a form stationary with
respect to the connection (a Palatini trick); this makes the variation
particularly simple.

We also treat the adjoint equation for general pulled-back data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section
open SmoothBranching.Extensions

section
namespace Static
open scoped TensorRing.Gen
open _root_.Filter Adj Change
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "M" => Mat 3 3
local notation "ι" => Fin 3
local notation "V₃" => V 3
local notation "ΓType" => (ι → ι → ι → ℝ)
local notation "δ(" i ", " j ")" => (if i = j then (1:ℝ) else 0)

def trace (G : ΓType) (b : ι) : ℝ := ∑ i, G i i b

def defect (H : M) (D : ι → M) (G : ΓType) (i : ι) : ℝ :=
  (∑ a, D a i a) - ∑ b, ∑ a, (H i b * G a a b - H a b * G i a b)

def dcoef (G : ΓType) (T : V₃) (i a b : ι) : ℝ :=
  G i a b - δ(i, a) * T b - δ(i, b) * T a

def hcoef (G : ΓType) (T : V₃) (a b : ι) : ℝ :=
  (∑ i, ∑ j, G i a j * G j i b) - 2 * (∑ i, T i * G i a b) + T a * T b

/-- Modified lower-order scalar term. The connection and its trace are
now independent arguments. The modification is built from the divergence
identity for the cofactor; on genuine data it leaves the scalar unchanged. -/
def pal (H : M) (D : ι → M) (G : ΓType) (T : V₃) : ℝ :=
  (∑ i, ∑ a, ∑ b, D i a b * dcoef G T i a b) +
  ∑ a, ∑ b, H a b * hcoef G T a b

lemma pal_low (H : M) (D : ι → M) (G : ΓType) :
    pal H D G (trace G) = lowScalar H D G - ∑ i, trace G i * defect H D G i := by
  unfold lowScalar pal trace defect dcoef hcoef
  tensor_ring

section Base

variable (B : V₃)

/-- Base connection, $B=2 dw / w$. -/
def base (i a b : ι) : ℝ :=
  δ(i, a) * B b + δ(i, b) * B a - δ(a, b) * B i

def tr (i : ι) : ℝ := 3 * B i

lemma trace_base : trace (base B) = tr B := by
  funext i
  unfold trace base tr
  tensor_ring

lemma dcoef_base (i a b : ι) :
    dcoef (base B) (tr B) i a b =
    -2 * (δ(i, a) * B b + δ(i, b) * B a) - δ(a, b) * B i := by
  unfold dcoef base tr; ring

def sq : ℝ := ∑ i, B i ^ 2

lemma hcoef_base (a b : ι) :
    hcoef (base B) (tr B) a b = 2 * B a * B b + δ(a, b) * 4 * sq B := by
  unfold hcoef base tr sq
  tensor_ring

def H0 (s : ℝ) : M := s • 1

def D0 (s : ℝ) (i : ι) : M := (4 * B i) • H0 s

lemma pal_base (s : ℝ) :
    pal (H0 s) (D0 B s) (base B) (tr B) = -14 * s * sq B := by
  simp only [pal, H0, D0, Matrix.smul_apply, Matrix.one_apply,
    dcoef_base, hcoef_base, sq]
  tensor_ring

end Base

section Stationary

def hdot (G g : ΓType) (T u : V₃) (a b : ι) : ℝ :=
  (∑ i, ∑ j, (g i a j * G j i b + G i a j * g j i b)) -
  2 * (∑ i, (u i * G i a b + T i * g i a b)) + (u a * T b + T a * u b)

/-- Cancellation at the base of the variations through both connection
slots. -/
lemma stationary (B : V₃) (s : ℝ) (g : ΓType) (u : V₃) :
    (∑ i, ∑ a, ∑ b, D0 B s i a b * dcoef g u i a b) +
    ∑ a, ∑ b, H0 s a b * hdot (base B) g (tr B) u a b = 0 := by
  simp only [H0, D0, Matrix.smul_apply, Matrix.one_apply, dcoef, hdot, base, tr]
  tensor_ring

variable {B : V₃} {s : ℝ}

lemma pal_deriv {H : ℝ → M} {D : ℝ → ι → M} {G : ℝ → ΓType}
    {h : M} {d : ι → M}
    (eH : H 0 = H0 s) (eD : D 0 = D0 B s) (eG : G 0 = base B)
    (hh : ∀ a b, HasDerivAt (fun t => H t a b) (h a b) 0)
    (hd : ∀ i a b, HasDerivAt (fun t => D t i a b) (d i a b) 0)
    (hg : ∀ i a b, DifferentiableAt ℝ (fun t => G t i a b) 0) :
    HasDerivAt (fun t => pal (H t) (D t) (G t) (trace (G t)))
      (pal h d (base B) (tr B)) 0 := by
  let g := fun i a b => deriv (fun t => G t i a b) 0
  let T := fun t => trace (G t)
  have eT : T 0 = tr B := (congrArg trace eG).trans (trace_base B)
  have dg (i a b) : HasDerivAt (fun t => G t i a b) (g i a b) 0 := (hg i a b).hasDerivAt
  have dt (i) : HasDerivAt (fun t => T t i) (trace g i) 0 :=
    HasDerivAt.fun_sum fun _ _ => dg _ _ _
  have r (i a b) : HasDerivAt (fun t => dcoef (G t) (T t) i a b)
      (dcoef g (trace g) i a b) 0 :=
    ((dg _ _ _).sub ((dt _).const_mul _)).sub ((dt _).const_mul _)
  have q (a b) : HasDerivAt (fun t => hcoef (G t) (T t) a b)
      (hdot (G 0) g (T 0) (trace g) a b) 0 := by
    unfold hcoef hdot
    exact ((HasDerivAt.fun_sum fun _ _ => HasDerivAt.fun_sum fun _ _ =>
      (dg _ _ _).mul (dg _ _ _)).sub
      ((HasDerivAt.fun_sum fun _ _ => (dt _).mul (dg _ _ _)).const_mul _)).add
        ((dt _).mul (dt _))
  have R := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      (hd i a b).mul (r i a b)).add
    (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => (hh a b).mul (q a b))
  simp only [eT, eH, eD, eG, Finset.sum_add_distrib] at R
  rw [add_add_add_comm, stationary, add_zero] at R
  exact R

end Stationary

def connect (H : M) (D : ι → M) : ΓType :=
  gamma (fromH H) (fun i => fderiv ℝ fromH H (D i))

section

lemma pos_from {H : M} (hp : 0 < H.det) : (fromH H).det ≠ 0 :=
  (det_fromH hp).trans_ne (Real.sqrt_pos_of_pos hp).ne'

lemma det_ev {E : Type*} [TopologicalSpace E] {x : E} {F : E → M}
    (hc : ContinuousAt F x) (hp : 0 < (F x).det) :
    ∀ᶠ y in 𝓝 x, 0 < (F y).det :=
  (continuous_id.matrix_det.continuousAt.comp hc).eventually (lt_mem_nhds hp)

variable [Change.API]

lemma cd_from {H : M} (hp : 0 < H.det) : ContDiffAt ℝ ∞ fromH H := by
  have d := Change.API.dec (z := (H,0)) hp
  exact (d.comp H (contDiffAt_id.prodMk contDiffAt_const)).fst

/-- Use metric compatibility in realized symmetric jets. -/
lemma defect_zero [CurvatureAPI] {H : M} {D : ι → M}
    (hp : 0 < H.det) (hs : H.IsSymm) (hd : ∀ i, (D i).IsSymm) (i : ι) :
    defect H D (connect H D) i = 0 := by
  let L : V₃ →L[ℝ] M := ∑ j, (ContinuousLinearMap.proj j).smulRight (D j)
  let f : V₃ → M := fun y => H + L y
  let g := fromH ∘ f
  have cf : ContDiffAt ℝ ∞ f 0 := contDiffAt_const.add L.contDiff.contDiffAt
  have e : f 0 = H := by simp [f]
  have d (j) : pd j f 0 = D j := by
    rw [pd_const_add, pd_clm]
    simp [L, Pi.single_apply]
  have p : 0 < (f 0).det := by rwa [e]
  have cg : Coord.IsMetricAt 1 g 0 := by
    refine ⟨((cd_from p).comp 0 cf).of_le (by decide), Eventually.of_forall fun y => ?_,
      pos_from p⟩
    have s : (f y).IsSymm := hs.add (by
      ext a b
      simp [L, Matrix.sum_apply, (hd _).apply])
    exact s.inv.smul _
  have dg (j) : pd j g 0 = fderiv ℝ fromH H (D j) := by
    rw [pd_comp ((cd_from p).differentiableAt (by decide)) (cf.differentiableAt (by decide)),
        e, d]
  have conn : Coord.christ g 0 = connect H D := by
    change gamma (fromH (f 0)) (fun i => pd i g 0) = _
    simp only [connect, dg, e]
  have eq : toH ∘ g =ᶠ[𝓝 0] f :=
    (det_ev cf.continuousAt p).mono fun _ hy => toH_fromH hy
  have q : toH (g 0) = H := eq.eq_of_nhds.trans e
  unfold defect
  apply sub_eq_zero.mpr
  simpa only [eq.pd_eq, d, conn, q] using div_H cg i

lemma diff_conn {H : ℝ → M} {D : ℝ → ι → M}
    (h : DifferentiableAt ℝ H 0) (p : 0 < (H 0).det)
    (d : ∀ i, DifferentiableAt ℝ (fun t => D t i) 0)
    (i a b : ι) : DifferentiableAt ℝ (fun t => connect (H t) (D t) i a b) 0 := by
  have hf := cd_from p
  have inv : DifferentiableAt ℝ (fun t => (fromH (H t))⁻¹) 0 :=
    ((hf.differentiableAt (by decide)).comp 0 h).matrix_inv (pos_from p)
  have v (k) : DifferentiableAt ℝ (fun t => fderiv ℝ fromH (H t) (D t k)) 0 :=
    ((((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).comp 0 h).clm_apply
      (d k))
  simp only [differentiableAt_matrix] at v inv
  unfold connect gamma
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ =>
    (inv i j).mul (((v _ _ _).add (v _ _ _)).sub (v _ _ _)))

end

section Radial

variable {r : ℝ}

lemma pos_H0 (hr : 0 < r) : 0 < (H0 r).det := by
  simp [H0, pow_pos hr]

lemma to_H (r : ℝ) : toH (H0 r) = H0 (r ^ 2) := by
  have e : r ^ 3 * r⁻¹ = r ^ 2 := by
    rcases eq_or_ne r 0 with rfl|h
    · norm_num
    · field_simp
  simp [H0, toH, Coord.inv_smul, smul_smul, e]

lemma from_H (hr : 0 < r) : fromH (H0 (r ^ 2)) = H0 r := by
  rw [← to_H, fromH_toH (pos_H0 hr)]

lemma f_H [Change.API] (hr : 0 < r) :
    fderiv ℝ fromH (H0 (r ^ 2)) (H0 (2 * r)) = 1 := by
  have d : HasDerivAt (fun t => H0 (t ^ 2)) (H0 (2*r)) r := by
    simpa [H0] using ((hasDerivAt_id' r).pow 2).smul_const (1:M)
  have e := ((cd_from (pos_H0 (pow_pos hr 2))).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt r d
  have g : HasDerivAt H0 1 r := by
    simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const (1:M))
  exact e.unique (g.congr_of_eventuallyEq
    (mem_of_superset (lt_mem_nhds hr) (fun _ ht => from_H ht)))

lemma connect_base [Change.API] (B : V₃) (hr : 0 < r) :
    connect (H0 (r ^ 2)) (D0 B (r ^ 2)) = base B := by
  have d (j) : D0 B (r ^ 2) j = (2 * B j * r) • H0 (2 * r) := by
    simp only [D0, H0, smul_smul]
    congr 1; ring
  funext i a b
  simp only [connect, gamma, from_H hr, d, map_smul, f_H hr]
  simp only [H0, Coord.inv_smul, show (1 : M)⁻¹ = 1 by simp, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, base]
  rw [Finset.sum_eq_single i]
  · simp only [ite_eq_left, eq_comm]
    field_simp
    ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp

end Radial

def z (H : M) (D : ι → M) : Change.Jet := ((H,0), D)
def point (B : V₃) (s : ℝ) : Change.Jet := z (H0 s) (D0 B s)

lemma lowMom_zero (G : ΓType) : lowMom 0 G = 0 := by funext; simp [lowMom]
lemma dec_K0 (H : M) : (dec (H,0)).2 = 0 := by simp [dec, fromK]
lemma extrinsic_zero (H : M) : extrinsic 0 H 0 = 0 := by simp [extrinsic]

section
variable [Change.API] [CurvatureAPI]

lemma lower_pal {H : M} {D : ι → M}
    (hp : 0 < H.det) (hs : H.IsSymm) (hd : ∀ i, (D i).IsSymm) :
    lower 0 (z H D) = (pal H D (connect H D) (trace (connect H D)), 0) := by
  simp only [z, lower, dec_K0, extrinsic_zero, add_zero, lowMom_zero, pal_low,
    defect_zero hp hs hd, mul_zero, Finset.sum_const_zero, sub_zero]
  rfl

end

lemma Hsym (s : ℝ) : (H0 s).IsSymm := Matrix.isSymm_one.smul _
lemma Dsym (B : V₃) (s : ℝ) (i : ι) : (D0 B s i).IsSymm := (Hsym s).smul _

lemma line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x d : E) :
    HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x

section
variable [Change.API] (B : V₃) {r : ℝ}

lemma lower_deriv (hr : 0 < r) (q : Change.Jet) :
    HasDerivAt (fun t : ℝ => lower 0 (point B (r ^ 2) + t • q))
      (fderiv ℝ (lower 0) (point B (r ^ 2)) q) 0 := by
  have d : DifferentiableAt ℝ (lower 0) (point B (r ^ 2)) :=
    (Change.API.lower 0 (z := point B (r ^ 2)) (pos_H0 (pow_pos hr 2))).differentiableAt (by decide)
  have e := d.hasFDerivAt
  rw [show point B (r ^ 2) = point B (r ^ 2) + (0:ℝ) • q by simp] at e
  simpa using! e.comp_hasDerivAt 0 (line (point B (r ^ 2)) q)

variable [CurvatureAPI]

lemma lower_base (hr : 0 < r) :
    lower 0 (point B (r ^ 2)) = (-14 * r ^ 2 * sq B, 0) := by
  rw [point, lower_pal (pos_H0 (pow_pos hr 2)) (Hsym _) (Dsym B (r ^ 2)), connect_base B hr,
    trace_base, pal_base]

/-- Vary a cofactor jet along a line, keeping momentum zero. -/
lemma d_lower (hr : 0 < r) {h : M} {d : ι → M}
    (hh : h.IsSymm) (hd : ∀ i, (d i).IsSymm) :
    fderiv ℝ (lower 0) (point B (r ^ 2)) (z h d) =
      (pal h d (base B) (tr B), 0) := by
  let H := fun t : ℝ => H0 (r ^ 2) + t • h
  let D := fun t : ℝ => D0 B (r ^ 2) + t • d
  let G := fun t => connect (H t) (D t)
  have eH : H 0 = H0 (r ^ 2) := by simp [H]
  have eD : D 0 = D0 B (r ^ 2) := by simp [D]
  have eG : G 0 = base B := by unfold G; rw [eH, eD, connect_base B hr]
  have p : 0 < (H 0).det := eH.symm ▸ pos_H0 (pow_pos hr 2)
  have df : DifferentiableAt ℝ H 0 := (line _ _).differentiableAt
  have dg (i) : DifferentiableAt ℝ (fun t => D t i) 0 :=
    (line (D0 B (r ^ 2) i) (d i)).differentiableAt
  have P := pal_deriv (h := h) (d := d) eH eD eG
    (fun a b => line (H0 (r ^ 2) a b) _) (fun i a b => line (D0 B (r ^ 2) i a b) _)
    (diff_conn df p dg)
  apply (lower_deriv B hr (z h d)).unique
  apply (P.prodMk (hasDerivAt_const _ (0 : V₃))).congr_of_eventuallyEq
  filter_upwards [det_ev df.continuousAt p] with t ht
  rw [show point B (r ^ 2) + t • z h d = z (H t) (D t) from
    Prod.ext (Prod.ext rfl (by simp [point, z])) rfl]
  exact lower_pal ht ((Hsym _).add (hh.smul t)) (fun i => (Dsym ..).add ((hd i).smul t))

end

lemma extrinsic_scale (t : ℝ) (h k : M) :
    extrinsic 0 h (t • k) = t ^ 2 * extrinsic 0 h k := by
  simp only [extrinsic, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  ring

lemma dec_scale (t : ℝ) (H K : M) :
    (dec (H,t • K)).2 = t • (dec (H,K)).2 := by
  simp only [dec, fromK, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

lemma lowMom_scale (t : ℝ) (K : M) (G : ΓType) :
    lowMom (t • K) G = t • lowMom K G := by
  funext i
  simp only [lowMom, Matrix.smul_apply, Pi.smul_apply, mul_smul_comm,
    ← smul_add, ← Finset.smul_sum]

lemma d_lower_k [Change.API] (B : V₃) {r : ℝ} (hr : 0 < r) (K : M) :
    fderiv ℝ (lower 0) (point B (r ^ 2)) ((0,K),0) = (0, lowMom K (base B)) := by
  let H := H0 (r ^ 2)
  let D := D0 B (r ^ 2)
  have e : connect H D = base B := connect_base B hr
  let c := extrinsic 0 (fromH H) (dec (H,K)).2
  apply (lower_deriv B hr _).unique
  have eq (t : ℝ) : lower 0 (point B (r ^ 2) + t • ((0,K),0)) =
      (lowScalar H D (base B) + t ^ 2 * c, t • lowMom K (base B)) := by
    rw [show point B (r ^ 2) + t • ((0,K),0) = ((H,t • K),D) by simp [point, z, H, D]]
    change (lowScalar H D (connect H D) + extrinsic 0 (fromH H) (dec _).2,
      lowMom (t • K) (connect H D)) = _
    rw [e, dec_scale, extrinsic_scale, lowMom_scale]
  simp only [eq]
  apply HasDerivAt.prodMk
  · simpa using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c).const_add
      (lowScalar H D (base B)))
  · simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (lowMom K (base B)))

/-! ### Apply at the actual data -/

variable {w : V₃ → ℝ} {x : V₃}

structure Nice (w : V₃ → ℝ) (x : V₃) : Prop where
  pos : 0 < w x
  cd : ContDiffAt ℝ 2 w x

/-- Twice logarithmic gradient; below, `c` denotes its derivative. -/
def b (w : V₃ → ℝ) (x : V₃) (i : ι) : ℝ := 2 * pd i w x / w x
def c (w : V₃ → ℝ) (x : V₃) (i j : ι) : ℝ := pd i (fun z => b w z j) x

lemma encode_eq (w : V₃ → ℝ) :
    encode (data w) = fun z => (H0 (w z ^ 8), 0) := by
  funext z
  change (toH (H0 (w z ^ 4)), toK (H0 (w z ^ 4)) 0) = _
  rw [to_H, ← pow_mul]
  simp [toK]

namespace Nice

lemma ev (h : Nice w x) : ∀ᶠ z in 𝓝 x, Nice w z := by
  filter_upwards [h.cd.continuousAt.eventually (lt_mem_nhds h.pos),
    h.cd.eventually (by decide)] with z p d using ⟨p, d⟩

lemma df (h : Nice w x) : DifferentiableAt ℝ w x := h.cd.differentiableAt (by decide)

lemma db (h : Nice w x) (i : ι) : DifferentiableAt ℝ (fun z => b w z i) x :=
  (((h.cd.pd (m := 1) i le_rfl).differentiableAt one_ne_zero).const_mul 2).mul
    (h.df.inv h.pos.ne')

lemma first (h : Nice w x) (i : ι) : pd i w x = w x * (b w x i / 2) := by
  unfold b
  have := h.pos
  field_simp

lemma first_pow (h : Nice w x) (i : ι) (n : ℕ) :
    pd i (w ^ n) x = w x ^ n * (n/2 * b w x i) := by
  rw [pd, fderiv_pow n h.df]
  change (n • w x ^ (n-1)) * pd i w x = _
  rw [nsmul_eq_mul, h.first]
  cases n with
  | zero => simp
  | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

lemma second_pow (h : Nice w x) (i j : ι) (n : ℕ) :
    pd i (pd j (w ^ n)) x =
    w x ^ n * (n/2 * c w x i j + (n/2:ℝ) ^ 2 * (b w x i * b w x j)) := by
  have e : pd j (w ^ n) =ᶠ[𝓝 x] w ^ n * ((n/2:ℝ) • fun z => b w z j) :=
    h.ev.mono fun _ hz => hz.first_pow _ _
  have d : DifferentiableAt ℝ ((n/2:ℝ) • fun z => b w z j) x := (h.db j).const_smul _
  rw [e.pd_eq, pd_mul (h.df.pow n) d, pd_const_smul, h.first_pow]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, c]
  ring

lemma second (h : Nice w x) (i j : ι) :
    pd i (pd j w) x = w x * (c w x i j / 2 + b w x i * b w x j / 4) := by
  have e := h.second_pow i j 1
  rw [pow_one] at e
  rw [e]
  push_cast
  ring

lemma sym (h : Nice w x) (i j : ι) : c w x i j = c w x j i := by
  apply mul_left_cancel₀ h.pos.ne'
  have e := pd_comm h.cd i j
  rw [h.second, h.second] at e
  linear_combination 2 * e

lemma lap_eq (h : Nice w x) :
    ∑ i, pd i (pd i w) x = w x * ((∑ i, c w x i i) / 2 + sq (b w x) / 4) := by
  simp only [h.second, sq]
  tensor_ring

lemma trace (h : Nice w x) (hl : ∑ i, pd i (pd i w) x = 0) :
    ∑ i, c w x i i = -sq (b w x) / 2 := by
  rw [h.lap_eq] at hl
  linear_combination 2 * (mul_eq_zero.mp hl).resolve_left h.pos.ne'

lemma jet_eq (h : Nice w x) :
    jet (encode (data w)) x = point (b w x) ((w x ^ 4) ^ 2) := by
  rw [encode_eq, ← pow_mul]
  refine Prod.ext rfl (funext fun i => ?_)
  change pd i (fun z => (w ^ 8) z • (1:M)) x = _ • (w x ^ 8 • (1:M))
  rw [pd_smul_const (h.df.pow 8), h.first_pow, smul_smul]
  congr 1
  push_cast
  ring

lemma second_H (h : Nice w x) (i j : ι) :
    pd i (pd j (fst (encode (data w)))) x = pd i (pd j (w ^ 8)) x • 1 := by
  rw [encode_eq]
  have e : pd j (fun z => H0 (w z ^ 8)) =ᶠ[𝓝 x] fun z => pd j (w ^ 8) z • (1:M) :=
    h.ev.mono fun _ hz => pd_smul_const (hz.df.pow 8) _
  exact e.pd_eq.trans (pd_smul_const
    (((h.cd.pow 8).pd (m := 1) j le_rfl).differentiableAt one_ne_zero) _)

lemma L_eq (h : Nice w x) :
    L (encode (data w)) x = (w x ^ 8 * (4 * (∑ i, c w x i i) + 16 * sq (b w x)), 0) := by
  unfold L
  congr 1
  · simp only [h.second_H, h.second_pow, Matrix.smul_apply, Matrix.one_apply, sq]
    push_cast
    tensor_ring
  · rw [encode_eq]
    funext
    unfold snd; simp [pd]

end Nice

public theorem res [Change.API] [CurvatureAPI]
    (hw : 0 < w x) (hd : ContDiffAt ℝ 2 w x) :
    Res 0 (data w) x = (8 * w x ^ 7 * (∑ i, pd i (pd i w) x), 0) := by
  have h : Nice w x := ⟨hw, hd⟩
  rw [Change.API.identity_at, N, h.L_eq, h.jet_eq,
    lower_base _ (pow_pos hw 4), h.lap_eq]
  · apply Prod.ext
    · simp only [Prod.fst_add]; ring
    · exact add_zero _
  · exact h.ev.mono fun _ hz =>
      ⟨Matrix.PosDef.one.smul (pow_pos hz.pos 4), Matrix.isSymm_zero⟩
  · exact ((hd.pow 4).smul contDiffAt_const).prodMk contDiffAt_const

/-! ### Read off both adjoint equations -/

variable {y : Source}

lemma sym_entry (i j a b : ι) :
    Adj.sym i j a b = δ(i, a)*δ(j, b) + δ(j, a)*δ(i, b) := by
  simp [Adj.sym, Matrix.single_apply, and_comm, ← ite_and]

lemma sym_sym (i j : ι) : (Adj.sym i j).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, sym_entry]; ring

lemma dsingle (i j k a m n : ι) :
    (Pi.single k (Adj.sym i j) : ι → M) a m n = δ(k, a) * Adj.sym i j m n := by
  by_cases hk : k = a
  · subst a; simp
  · simp [hk, Ne.symm hk]

def A (w : V₃ → ℝ) (y : Source) (j : ι) (x : V₃) := sc y x * b w x j

section
variable [Change.API] [CurvatureAPI]

lemma h_term (h : Nice w x) (i j : ι) :
    pair y (coef 0 (data w) (hDir i j)) x =
    sc y x * (4 * b w x i * b w x j + δ(i, j) * 8 * sq (b w x)) := by
  have e : coef 0 (data w) (hDir i j) x =
      (pal (Adj.sym i j) 0 (base (b w x)) (tr (b w x)), 0) := by
    rw [coef, h.jet_eq]
    exact d_lower _ (pow_pos h.pos _) (sym_sym _ _) (fun _ => Matrix.isSymm_zero)
  simp only [pair, sc, vec, e, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [pal, Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, sym_entry, hcoef_base]
  tensor_ring

lemma d_term (h : Nice w x) (i j k : ι) :
    pair y (coef 0 (data w) (dDir i j k)) x =
      (-4 * δ(k, i)) * A w y j x + (-4 * δ(k, j)) * A w y i x +
      (-2 * δ(i, j)) * A w y k x := by
  have e : coef 0 (data w) (dDir i j k) x =
      (pal 0 (Pi.single k (Adj.sym i j)) (base (b w x)) (tr (b w x)), 0) := by
    rw [coef, h.jet_eq]
    apply d_lower (d := Pi.single k (Adj.sym i j)) _ (pow_pos h.pos _) Matrix.isSymm_zero
    intro a
    by_cases ha : a = k
    · subst a; rw [Pi.single_eq_same]; exact sym_sym _ _
    · rw [Pi.single_eq_of_ne ha]; exact Matrix.isSymm_zero
  simp only [pair, A, sc, vec, e, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [pal, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    dsingle, sym_entry, dcoef_base]
  tensor_ring

end

lemma k_term [Change.API] (h : Nice w x) (i j : ι) :
    pair y (coef 0 (data w) (kDir i j)) x =
      5 * (b w x i * vec y j x + b w x j * vec y i x) -
      2 * δ(i, j) * (∑ k, b w x k * vec y k x) := by
  have e : coef 0 (data w) (kDir i j) x =
      (0, lowMom (Adj.sym i j) (base (b w x))) := by
    rw [coef, h.jet_eq]
    exact d_lower_k _ (pow_pos h.pos _) _
  simp only [pair, sc, vec, e, mul_zero, zero_add, lowMom, base, sym_entry, ite_true]
  tensor_ring

structure Regular (w : V₃ → ℝ) (y : Source) (x : V₃) extends Nice w x where
  field : ContDiffAt ℝ 2 y x

namespace Regular

lemma ds (h : Regular w y x) : DifferentiableAt ℝ (sc y) x :=
  h.field.fst.differentiableAt (by decide)

lemma cds (h : Regular w y x) : ContDiffAt ℝ 2 (sc y) x := h.field.fst

lemma dpds (h : Regular w y x) (i) : DifferentiableAt ℝ (pd i (sc y)) x :=
  (h.cds.pd (m := 1) i le_rfl).differentiableAt one_ne_zero

lemma cd_p (h : Regular w y x) : ContDiffAt ℝ 2 (p w y) x :=
  (h.cd.pow 7).mul h.cds

lemma dA (h : Regular w y x) (i) : DifferentiableAt ℝ (A w y i) x := h.ds.mul (h.db i)

lemma pA (h : Regular w y x) (i j) :
    pd i (A w y j) x = pd i (sc y) x * b w x j + sc y x * c w x i j :=
  pd_mul h.ds (h.db j)

section
variable [Change.API] [CurvatureAPI]

lemma d_term_deriv (h : Regular w y x) (i j k : ι) :
    pd k (pair y (coef 0 (data w) (dDir i j k))) x =
      (-4 * δ(k, i)) * pd k (A w y j) x + (-4 * δ(k, j)) * pd k (A w y i) x +
      (-2 * δ(i, j)) * pd k (A w y k) x := by
  let f := fun (c : ℝ) (a : ι) => c • A w y a
  have d (c : ℝ) (a : ι) : DifferentiableAt ℝ (f c a) x := (h.dA a).const_smul c
  have e : pair y (coef 0 (data w) (dDir i j k)) =ᶠ[𝓝 x]
      f (-4 * δ(k, i)) j + f (-4 * δ(k, j)) i + f (-2 * δ(i, j)) k :=
    h.toNice.ev.mono fun _ hz => d_term hz i j k
  rw [e.pd_eq, pd_add ((d ..).add (d ..)) (d ..), pd_add (d ..) (d ..)]
  simp only [f, pd_const_smul, smul_eq_mul]

lemma scalar_eq (h : Regular w y x) (i j : ι) :
    cofactor 0 (data w) y i j x / 2 =
      pd i (pd j (sc y)) x +
      2 * b w x i * b w x j * sc y x +
      2 * (pd i (A w y j) x + pd j (A w y i) x) +
      δ(i, j) * (4 * sq (b w x) * sc y x + ∑ k, pd k (A w y k) x) := by
  simp only [cofactor, h_term h.toNice, h.d_term_deriv, pd_comm h.cds]
  tensor_ring!

end

lemma ev (h : Regular w y x) : ∀ᶠ z in 𝓝 x, Regular w y z := by
  filter_upwards [h.toNice.ev, h.field.eventually (by decide)] with z a c using ⟨a,c⟩

def P1 (w : V₃ → ℝ) (y : Source) (i : ι) : V₃ → ℝ :=
  pd i (sc y) + (7/2:ℝ) • A w y i

lemma p1 (h : Regular w y x) (i) :
    pd i (p w y) x = w x ^ 7 * P1 w y i x := by
  change pd i (w ^ 7 * sc y) x = _
  rw [pd_mul (h.df.pow _) h.ds, h.first_pow]
  simp only [Pi.pow_apply, P1, A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma p2 (h : Regular w y x) (i j) :
    pd i (pd j (p w y)) x = w x ^ 7 *
      (7/2 * b w x i * P1 w y j x +
        (pd i (pd j (sc y)) x + 7/2 * pd i (A w y j) x)) := by
  have e : pd j (p w y) =ᶠ[𝓝 x] w ^ 7 * P1 w y j := h.ev.mono fun _ hz => hz.p1 j
  have d : DifferentiableAt ℝ ((7/2:ℝ) • A w y j) x := (h.dA j).const_smul _
  have dp1 : DifferentiableAt ℝ (P1 w y j) x := (h.dpds j).add d
  rw [e.pd_eq, pd_mul (h.df.pow _) dp1, h.first_pow, Pi.pow_apply, mul_add (w x ^ 7),
    mul_assoc]
  unfold P1
  rw [pd_add (h.dpds j) d, pd_const_smul, smul_eq_mul]
  push_cast
  rfl

lemma cross (h : Regular w y x) (hl : ∑ i, pd i (pd i w) x = 0) :
    2 * (∑ k, pd k w x * pd k (p w y) x) =
      w x ^ 8 * (4 * sq (b w x) * sc y x + ∑ k, pd k (A w y k) x) := by
  simp only [h.first, h.p1, h.pA, P1, Pi.add_apply, Pi.smul_apply, A]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.trace hl]
  unfold sq
  tensor_ring

/-- The cofactor adjoint equation, rewritten in the rescaled scalar `p`. -/
theorem spatial [Change.API] [CurvatureAPI]
    (h : Regular w y x) (hl : ∑ i, pd i (pd i w) x = 0) (i j : ι)
    (he : cofactor 0 (data w) y i j x = 0) :
    w x * pd i (pd j (p w y)) x + p w y x * pd i (pd j w) x -
      3 * (pd i w x * pd j (p w y) x + pd j w x * pd i (p w y) x) +
      (if i = j then 2 * ∑ k, pd k w x * pd k (p w y) x else 0) = 0 := by
  calc
    _ = w x ^ 8 * (cofactor 0 (data w) y i j x / 2) := by
      rw [h.scalar_eq, mul_add (w x ^ 8), mul_left_comm _ (if i=j then (1:ℝ) else 0),
        ← h.cross hl, ite_mul, one_mul, zero_mul]
      congr 1
      rw [h.second, h.p2]
      simp only [h.pA, h.p1, h.first, P1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, h.sym]
      unfold p
      ring
    _ = 0 := by rw [he, zero_div, mul_zero]

lemma lap [Change.API] [CurvatureAPI]
    (h : Regular w y x) (hl : ∑ i, pd i (pd i w) x = 0)
    (he : ∀ i, cofactor 0 (data w) y i i x = 0) :
    ∑ i, pd i (pd i (p w y)) x = 0 := by
  have s := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => h.spatial hl i i (he i)
  simp only [ite_eq_left, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hl] at s
  apply mul_left_cancel₀ h.pos.ne'
  rw [mul_zero, ← s]
  tensor_ring

lemma cd_shift (h : Regular w y x) : ContDiffAt ℝ 2 (shift w y) x :=
  ((h.cd.pow 10).inv (pow_pos h.pos 10).ne').smul h.field.snd

lemma vec_eq (h : Regular w y x) (j : ι) :
    vec y j x = w x ^ 10 * shift w y x j := by
  change vec y j x = w x ^ 10 * ((w x ^ 10)⁻¹ * vec y j x)
  rw [mul_inv_cancel_left₀ (pow_pos h.pos _).ne']

lemma vec_pd (h : Regular w y x) (i j : ι) :
    pd i (vec y j) x =
      w x ^ 10 * (pd i (shift w y) x j + 5 * b w x i * shift w y x j) := by
  have e : vec y j =ᶠ[𝓝 x] w ^ 10 * fun z => shift w y z j := h.ev.mono fun _ hz => hz.vec_eq j
  have d := h.cd_shift.differentiableAt (by decide)
  rw [e.pd_eq, pd_mul (h.df.pow _) (differentiableAt_pi.mp d j), h.first_pow, Pi.pow_apply,
    pd_apply d]
  push_cast
  ring

def scale (w : V₃ → ℝ) (y : Source) (x : V₃) : ℝ :=
  -(∑ k, b w x k * shift w y x k)

lemma shift_eq [Change.API] (h : Regular w y x) (i j : ι)
    (he : momentum 0 (data w) y i j x = 0) :
    pd i (shift w y) x j + pd j (shift w y) x i = if i = j then 2 * scale w y x else 0 := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (pow_pos h.pos 10).ne'
  conv_rhs => rw [mul_zero, ← neg_zero, ← he, momentum, h.vec_pd, h.vec_pd, k_term h.toNice]
  simp only [h.vec_eq]
  rw [show (if i = j then 2 * scale w y x else 0) = δ(i, j) * (2 * scale w y x)
    by simp]
  unfold scale
  tensor_ring

lemma factor_eq [Change.API] (h : Regular w y x)
    (he : ∀ i, momentum 0 (data w) y i i x = 0) :
    factor (shift w y) x = scale w y x := by
  have d (i) : pd i (shift w y) x i = scale w y x := by
    have e := h.shift_eq i i (he i)
    rw [ite_eq_left rfl] at e
    linear_combination e/2
  simp only [factor, d]
  tensor_ring

end Regular

public theorem staticAPI [Change.API] [CurvatureAPI] : Static.API where
  equations {U x w y} ho hx hw hd hl he := by
    have h : Regular w y x := ⟨⟨hw, hd⟩, (he.1 x hx).contDiffAt (ho.mem_nhds hx)⟩
    have r := he.2 x hx
    dsimp only
    rw [h.factor_eq (fun i => (r i i).2)]
    refine ⟨h.cd_p, h.cd_shift, h.lap hl (fun i => (r i i).1),
      fun i j => h.spatial hl i j (r i j).1, fun i j => h.shift_eq i j (r i j).2, ?_⟩
    simp only [fderiv_apply_eq_sum_pd, h.first, Regular.scale]
    tensor_ring

end Static
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Static.staticAPI

/-!
## The constraint adjoint transforms under spatial pullback

Proof by testing on variations (so we differentiate tensorial constraint
identities on genuine metric and second form fields). Under a coordinate
change with Jacobian J, scalar and vector residuals transform by det(J)²
and by J⁻¹ respectively, so we can push an adjoint field forward by duality.
-/

namespace Adj

open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

variable {Λ : ℝ} {U U' : Set (V 3)} {φ ψ : V 3 → V 3}
variable {w : Pair} {r : ℝ → Pair} {x : V 3} {y : Source}

structure Chart (U U' : Set (V 3)) (φ ψ : V 3 → V 3) : Prop where
  hu : IsOpen U
  hv : IsOpen U'
  hf : MapsTo φ U U'
  hg : MapsTo ψ U' U
  hi : LeftInvOn ψ φ U
  hj : LeftInvOn φ ψ U'
  cf (x : V 3) (hx : x ∈ U) : ContDiffAt ℝ 4 φ x
  cg (x : V 3) (hx : x ∈ U') : ContDiffAt ℝ 4 ψ x

lemma Chart.det (h : Chart U U' φ ψ) (hx : x ∈ U) : (jacmat φ x).det ≠ 0 := by
  have he : ψ ∘ φ =ᶠ[𝓝 x] id :=
    (h.hu.eventually_mem hx).mono fun _ hz => h.hi hz
  have hh := he.jacmat_eq
  rw [jacmat_comp ((h.cg _ (h.hf hx)).differentiableAt (by decide))
    ((h.cf _ hx).differentiableAt (by decide)), jacmat_id] at hh
  exact right_ne_zero_of_mul <| by rw [← Matrix.det_mul, hh, Matrix.det_one]; exact one_ne_zero

def pb (φ : V 3 → V 3) (w : Pair) : Pair := Data.pullback w φ

lemma congr_pb {v : Pair} (h : w (φ x) = v (φ x)) : pb φ w x = pb φ v x := by
  simp only [pb, Data.pullback, Coord.pullback, Data.h, Data.k, h]

lemma Variation.pb' (hr : Variation U' w r) (h : Chart U U' φ ψ) :
    Variation U (pb φ w) (fun t => pb φ (r t)) where
  smooth x hx := by
    let z := ((0 : ℝ), x)
    have hf : ContDiffAt ℝ 3 (fun z : ℝ × V 3 => (z.1, φ z.2)) z :=
      contDiffAt_fst.prodMk (((h.cf x hx).of_le (by decide)).comp z contDiffAt_snd)
    have hj : ContDiffAt ℝ 3 (fun z : ℝ × V 3 => jacmat φ z.2) z :=
      ((h.cf x hx).jacmat (r := 3) (by decide)).comp (f := Prod.snd) z contDiffAt_snd
    have hv := (hr.smooth _ (h.hf hx)).comp z hf
    exact (hv.fst.pull hj).prodMk (hv.snd.pull hj)
  base _ hx := congr_pb (hr.base (h.hf hx))
  valid x hx := by
    have ht : Tendsto (fun z : ℝ × V 3 => (z.1, φ z.2)) (𝓝 (0, x)) (𝓝 (0, φ x)) :=
      continuousAt_fst.prodMk_nhds ((h.cf x hx).continuousAt.tendsto.comp continuousAt_snd)
    filter_upwards [ht.eventually (hr.valid _ (h.hf hx)),
      continuousAt_snd.eventually (h.hu.eventually_mem hx)] with z hz hu
    exact ⟨hz.1.pull_of_det_ne (h.det hu), hz.2.pull _⟩
  fixed := by
    obtain ⟨K, hk, hs, he⟩ := hr.fixed
    refine ⟨ψ '' K, hk.image_of_continuousOn (fun z hz =>
      (h.cg z (hs hz)).continuousAt.continuousWithinAt),
      (h.hg.mono_left hs).image_subset, fun x hx hn => ?_⟩
    exact (he _ (h.hf hx) fun hz => hn ⟨_, hz, h.hi hx⟩).mono fun _ ht => congr_pb ht

def adjust (J : Mat 3 3) : (ℝ × V 3) →L[ℝ] ℝ × V 3 :=
  (J.det ^ 2 • ContinuousLinearMap.id ℝ ℝ).prodMap (matCL 3 3 J⁻¹)

lemma adjust_apply (J : Mat 3 3) (p : ℝ × V 3) :
    adjust J p = (J.det ^ 2 * p.1, J⁻¹ *ᵥ p.2) := rfl

lemma res_pb [CurvatureAPI] (hf : ContDiffAt ℝ 3 φ x) (hd : (jacmat φ x).det ≠ 0)
    (hw : ContDiffAt ℝ 2 w (φ x)) (hv : ∀ᶠ z in 𝓝 (φ x), (w z).1.PosDef) :
    Res Λ (pb φ w) x = adjust (jacmat φ x) (Res Λ w (φ x)) := by
  have hh : Coord.IsMetricAt 2 (fst w) (φ x) :=
    ⟨hw.fst, hv.mono (fun _ hz => hz.isSymm), hv.self_of_nhds.det_ne⟩
  have hk : ContDiffAt ℝ 1 (snd w) (φ x) := hw.snd.of_le (by decide)
  have e : fst (pb φ w) = Coord.pullback φ (fst w) := rfl
  have e' : snd (pb φ w) = Coord.pullback φ (snd w) := rfl
  simp only [Res, e, e', hh.ham_pullback hf hd, (hh.of_le (by decide)).mom_pullback
    (hf.of_le (by decide)) hd hk, Coord.pullback, det_pull, adjust_apply]
  apply Prod.ext
  · dsimp only
    ring
  · dsimp only
    rw [← push_inv_pull (fst w (φ x)) hd]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]

lemma delta_pb [CurvatureAPI] [Change.API] (hr : Variation U' w r)
    (h : Chart U U' φ ψ) (hx : x ∈ U) :
    delta Λ (fun t => pb φ (r t)) x = adjust (jacmat φ x) (delta Λ r (φ x)) := by
  have hf := hr.hasDerivAt (Λ := Λ) h.hv (h.hf hx)
  apply HasDerivAt.deriv
  apply (((adjust (jacmat φ x)).hasFDerivAt).comp_hasDerivAt 0 hf).congr_of_eventuallyEq
  have he := ((hr.smooth _ (h.hf hx)).eventually (by decide)).and (hr.valid _ (h.hf hx))
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with t ht
  apply res_pb ((h.cf _ hx).of_le (by decide)) (h.det hx) _ (ht.mono fun _ hz => hz.2.1)
  have hc := ht.self_of_nhds.1.comp (φ x) ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
  exact hc.of_le (by decide)

def push (φ : V 3 → V 3) (y : Source) : Source := fun x =>
  let J := jacmat φ x
  |J.det|⁻¹ • (J.det ^ 2 * (y x).1, (J⁻¹)ᵀ *ᵥ (y x).2)

lemma cd_push (h : Chart U U' φ ψ) (hy : ContDiffOn ℝ 2 y U) :
    ContDiffOn ℝ 2 (push φ y ∘ ψ) U' := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.comp z _ ((h.cg z hz).of_le (by decide))
  have hx := h.hg hz
  have hd := h.det hx
  have hj := (h.cf _ hx).jacmat (r := 2) (by decide)
  have hc := hy.contDiffAt (h.hu.mem_nhds hx)
  have hf := (hj.matrix_det.abs hd).inv (abs_ne_zero.mpr hd)
  exact hf.smul (((hj.matrix_det.pow 2).mul hc.fst).prodMk
    ((hj.matrix_inv hd).matrix_transpose.matrix_mulVec hc.snd))

lemma of_push_zero (hd : (jacmat φ x).det ≠ 0) (hz : push φ y x = 0) : y x = 0 := by
  dsimp only [push] at hz
  have he := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (abs_ne_zero.mpr hd))
  apply Prod.ext
  · exact (mul_eq_zero.mp (congrArg Prod.fst he)).resolve_left (pow_ne_zero _ hd)
  · have hv := congrArg Prod.snd he
    change (_)ᵀ *ᵥ (y x).2 = 0 at hv
    have hi := congrArg (fun v => (jacmat φ x)ᵀ *ᵥ v) hv
    simpa only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero, Prod.snd_zero] using hi

lemma pair_dot (y z : Source) (x : V 3) :
    pair y z x = (y x).1 * (z x).1 + (y x).2 ⬝ᵥ (z x).2 := rfl

lemma pair_push (h : Chart U U' φ ψ) (hx : x ∈ U)
    {v z : Source} (he : z x = adjust (jacmat φ x) (v (φ x))) :
    |(jacmat φ x).det| • pair (push φ y ∘ ψ) v (φ x) = pair y z x := by
  simp only [pair_dot, Function.comp_apply, h.hi hx, push, Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, smul_eq_mul, he, adjust_apply, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]
  rw [mul_add, mul_inv_cancel_left₀ (abs_ne_zero.mpr (h.det hx)), mul_assoc _ _ (v _).1,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr (h.det hx))]
  ring

lemma det_eq : (fderiv ℝ φ x).det = (jacmat φ x).det := by
  rw [← matCL_jacmat, ← LinearMap.det_toLin']
  rfl

lemma kernel_push [CurvatureAPI] [Change.API]
    (h : Chart U U' φ ψ) (hw : ContDiffOn ℝ 3 w U')
    (hv : ∀ z ∈ U', (w z).1.PosDef ∧ (w z).2.IsSymm)
    (hy : AdjKernel Λ (pb φ w) y U) : AdjKernel Λ w (push φ y ∘ ψ) U' := by
  refine of_variation h.hv hw hv (cd_push h hy.1) (fun r hr => ?_)
  have e : φ '' U = U' := le_antisymm h.hf.image_subset (fun z hz => ⟨_, h.hg hz, h.hj hz⟩)
  have hf (x) (hx : x ∈ U) :=
    ((h.cf x hx).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt (s := U)
  rw [← e, integral_image_eq_integral_abs_det_fderiv_smul volume h.hu.measurableSet hf h.hi.injOn,
    ← variation_zero hy h.hu (hr.pb' h)]
  apply setIntegral_congr_fun h.hu.measurableSet
  intro x hx
  dsimp only
  rw [det_eq]
  exact pair_push h hx (delta_pb hr h hx)

public theorem makePullAPI [CurvatureAPI] [Change.API] : PullAPI where
  witness_pullback hu hv hf hg hi hj hf₄ hg₄ hw hw₃ hy y hker x hx := by
    have h : Chart _ _ _ _ := ⟨hu, hv, hf, hg, hi, hj,
      fun _ hx => hf₄.contDiffAt (hu.mem_nhds hx),
      fun _ hx => hg₄.contDiffAt (hv.mem_nhds hx)⟩
    have hz := hy _ (kernel_push h hw₃ hw hker) (hf hx)
    rw [Function.comp_apply, hi hx] at hz
    exact of_push_zero (h.det hx) hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Constraint.Adj.makePullAPI

end Adj

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
