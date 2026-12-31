module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinFormula
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonLinOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Star
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC

/-!
# Coherent solutions to the paraxial equation

Deterministic quadratic propagation preliminaries.

`GoodRay` gives local hypotheses on a generator segment.
After conjugating by h, the two complex blocks P,Q propagate together:
(Pv,Qv) is a complex Hamiltonian ray for any constant v. Conservation of the
Wronskian shows that (P,Q) is a positive frame, hence Z = QP⁻¹ symmetric
with positive imaginary part. The frame remains nonsingular at real caustics.

* Eikonal identity by restricting phase to complex rays through real points.
* Packet solves PDE.
* Pairing identity by local conservation, for replay.
* Evolution solves PDE and initial reconstruction formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open Extensions

open _root_.Filter
open scoped Topology Matrix Matrix.Norms.Operator
open Complex (I)

section

/-! ## Rays and packets -/

def sq (x : Vec) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- Isotropic and positively normalized. -/
structure PosFrame (p q : CM) : Prop where
  iso (v w) : (p *ᵥ v) ⬝ᵥ (q *ᵥ w) = (q *ᵥ v) ⬝ᵥ (p *ᵥ w)
  pos (v) : (star (p *ᵥ v) ⬝ᵥ (q *ᵥ v)).im = sq v

lemma norm_sq_le (x : Vec) : ‖x‖^2 ≤ sq x := by

  let y := WithLp.toLp 2 x
  have h : ‖x‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le y)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (PiLp.norm_sq_eq_of_L2 _ y)

namespace PosFrame
variable {p q : CM}

lemma unit (h : PosFrame p q) : IsUnit p := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w he
  have hle := norm_sq_le (v - w)
  rw [← h.pos, Matrix.mulVec_sub, he] at hle
  exact sub_eq_zero.mp (by simpa using hle)

lemma det_unit (h : PosFrame p q) : IsUnit p.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.unit

lemma solve (h : PosFrame p q) (x : Vec) : p *ᵥ (p⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.det_unit, Matrix.one_mulVec]

lemma symmetric (h : PosFrame p q) (x y : Vec) :
    x ⬝ᵥ ((q * p⁻¹) *ᵥ y) = ((q * p⁻¹) *ᵥ x) ⬝ᵥ y := by
  simpa only [h.solve, ← Matrix.mulVec_mulVec] using h.iso (p⁻¹ *ᵥ x) (p⁻¹ *ᵥ y)

lemma metric (h : PosFrame p q) (x : Vec) :
    (star x ⬝ᵥ ((q * p⁻¹) *ᵥ x)).im = sq (p⁻¹ *ᵥ x) := by
  rw [← h.pos, h.solve, Matrix.mulVec_mulVec]

end PosFrame

lemma cv_apply (x : X 2) (i) : cv x i = x i := rfl
lemma cm_apply (m : Mat 2) (i j) : cm m i j = m i j := rfl

lemma cv_mv (A : Mat 2) (x : X 2) : cv (A.mv x) = cm A *ᵥ cv x := by
  ext
  simp [cv_apply, cm_apply, Matrix.mulVec, Mat.mv, dotProduct]
lemma cm_tp (A : Mat 2) : cm A.tp = (cm A)ᵀ := rfl
lemma cv_star (x : X 2) : star (cv x) = cv x := by ext; simp [cv_apply]
lemma cv_dot (x y : X 2) : cv x ⬝ᵥ cv y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [cv_apply, dotProduct]

lemma star_cm_mul (A : Mat 2) (x : Vec) : star (cm A *ᵥ x) = cm A *ᵥ star x := by
  ext
  simp [cm_apply, Matrix.mulVec, dotProduct]

/-- Already-scaled real Hamiltonian blocks. -/
structure Blocks where
  L : Mat 2
  T : Mat 2
  U : Mat 2

namespace Blocks

variable (d : Blocks)

def vx (x p : Vec) : Vec := cm d.L *ᵥ x + cm d.T *ᵥ p
def vp (x p : Vec) : Vec := -(cm d.U *ᵥ x + (cm d.L)ᵀ *ᵥ p)
def Symm : Prop := (cm d.T)ᵀ = cm d.T ∧ (cm d.U)ᵀ = cm d.U

structure Ray (t : ℝ) (x p : ℝ → Vec) : Prop where
  dx : HasDerivAt x (d.vx (x t) (p t)) t
  dp : HasDerivAt p (d.vp (x t) (p t)) t

end Blocks

lemma dot_deriv {x y : ℝ → Vec} {u v : Vec} {t : ℝ}
    (h : HasDerivAt x u t) (g : HasDerivAt y v t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ y s) (u ⬝ᵥ y t + x t ⬝ᵥ v) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp h i).mul (hasDerivAt_pi.mp g i)

namespace Blocks.Ray
variable {d : Blocks} {t : ℝ} {x p y q : ℝ → Vec}

lemma add (h : d.Ray t x p) (g : d.Ray t y q) :
    d.Ray t (fun s ↦ x s + y s) (fun s ↦ p s + q s) := by
  refine ⟨(h.dx.add g.dx).congr_deriv ?_, (h.dp.add g.dp).congr_deriv ?_⟩
  · simp only [vx, Matrix.mulVec_add]; abel
  · simp only [vp, Matrix.mulVec_add]; abel

lemma smul (h : d.Ray t x p) (c : ℂ) :
    d.Ray t (fun s ↦ c • x s) (fun s ↦ c • p s) := by
  refine ⟨(h.dx.const_smul c).congr_deriv ?_, (h.dp.const_smul c).congr_deriv ?_⟩
  · simp [vx, smul_add, Matrix.mulVec_smul]
  · simp [vp, smul_add, Matrix.mulVec_smul]

lemma conj (h : d.Ray t x p) :
    d.Ray t (fun s ↦ star (x s)) (fun s ↦ star (p s)) := by
  refine ⟨h.dx.star.congr_deriv ?_, h.dp.star.congr_deriv ?_⟩
  · simp only [vx, star_add, star_cm_mul]
  · simp only [vp, ← cm_tp, star_neg, star_add, star_cm_mul]

lemma wronskian (hs : d.Symm) (h : d.Ray t x p) (g : d.Ray t y q) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ q s - p s ⬝ᵥ y s) 0 t := by
  refine ((dot_deriv h.dx g.dp).sub (dot_deriv h.dp g.dx)).congr_deriv ?_
  -- move every matrix to left argument
  have move (x y : Vec) (a : CM) : x ⬝ᵥ (a *ᵥ y) = (aᵀ *ᵥ x) ⬝ᵥ y :=
    (Matrix.dotProduct_mulVec ..).trans (by rw [Matrix.mulVec_transpose])
  simp only [vx, vp, dotProduct_neg, dotProduct_add, neg_dotProduct, add_dotProduct,
    move, Matrix.transpose_transpose, hs.1, hs.2]
  abel

end Blocks.Ray

/-! ### Ray ODE along good segments -/

def blocks (q : Quad) (h u t : ℝ) : Blocks where
  L := q.L (u, t)
  T := h • q.M (u, t)
  U := h⁻¹ • q.N (u, t)

def RegularPoint (q : Quad) (h u t : ℝ) : Prop :=
  (blocks q h u t).Symm ∧
    CAt 0 (fun τ ↦ q.L (u, τ)) t ∧
    CAt 0 (fun τ ↦ q.M (u, τ)) t ∧
    CAt 0 (fun τ ↦ q.ham (u, τ)) t

/-- Local hypotheses on a generator segment. -/
structure GoodRay (q : Quad) (h u r t : ℝ) : Prop where
  ne : h ≠ 0
  near (s) (hs : s ∈ Set.uIcc r t) : ∀ᶠ v in 𝓝 s, RegularPoint q h u v

variable {q : Quad} {h u r t : ℝ}

namespace GoodRay
variable (g : GoodRay q h u r t)
include g

lemma sub {s} (hs : s ∈ Set.uIcc r t) : GoodRay q h u r s :=
  ⟨g.ne, fun _ hv ↦ g.near _ (Set.uIcc_subset_uIcc_left hs hv)⟩

lemma symm : (blocks q h u t).Symm :=
  (g.near t Set.right_mem_uIcc).self_of_nhds.1

lemma eventually : ∀ᶠ s in 𝓝 t, GoodRay q h u r s := by
  refine (eventually_all_uIcc (a := fun _ ↦ r)
    continuousAt_const continuousAt_id ?_).mono fun _ h ↦ ⟨g.ne, h⟩
  exact fun s hs ↦ (continuousAt_snd (p := (t, s))).eventually (g.near s hs).eventually_nhds

lemma dS : HasDerivAt (q.S u r) ((q.ham (u, t)).comp (q.S u r t)) t :=
  Ode.Coeff.hasDerivAt (A := fun τ ↦ q.ham (u, τ))
    (fun s hs ↦ (g.near s hs).self_of_nhds.2.2.2)

lemma push_ray (a b : X 2) :
    (blocks q h u t).Ray t
      (fun s ↦ cv (push h (q.S u r s) a b).1)
      (fun s ↦ cv (push h (q.S u r s) a b).2) := by
  have d := g.dS.clm_apply (hasDerivAt_const t (a, h • b))
  rw [map_zero, add_zero] at d
  refine ⟨(cv.hasFDerivAt.comp_hasDerivAt _ d.fst_val).congr_deriv ?_,
    (cv.hasFDerivAt.comp_hasDerivAt _ (d.snd_val.const_smul h⁻¹)).congr_deriv ?_⟩
  all_goals
    simp only [ContinuousLinearMap.comp_apply, Quad.ham_apply, push,
      Blocks.vx, Blocks.vp, blocks, map_smul, map_add, map_neg, cv_mv,
      cm_tp, Matrix.mulVec_smul, Matrix.smul_mulVec]
  · rw [inv_smul_smul₀ g.ne]
  · rw [smul_neg, smul_add]

lemma col_ray (i : Fin 2) :
    (blocks q h u t).Ray t
      (fun s ↦ (P h (q.S u r s)).col i)
      (fun s ↦ (Q h (q.S u r s)).col i) := by
  let e : X 2 := Pi.single i 1
  have d := (g.push_ray e 0).add ((g.push_ray 0 e).smul I)
  unfold push at d
  have hstep : ((0, h • e) : XP) = h • ((0, e) : XP) := by simp
  simp only [smul_zero, hstep, map_smul, Prod.smul_fst, Prod.smul_snd,
    inv_smul_smul₀ g.ne] at d
  exact d

lemma basis_ray (v : Vec) :
    (blocks q h u t).Ray t
      (fun s ↦ P h (q.S u r s) *ᵥ v)
      (fun s ↦ Q h (q.S u r s) *ᵥ v) := by
  simp only [Matrix.mulVec_eq_sum, op_smul_eq_smul, Fin.sum_univ_two]
  exact ((g.col_ray 0).smul _).add ((g.col_ray 1).smul _)

end GoodRay

lemma P_init : P h (q.S u r r) = 1 := by
  unfold P blockA blockB block
  ext
  simp [Quad.S, cm_apply, Matrix.one_apply, Pi.single_apply, apply_ite Complex.ofReal]

lemma Q_init : Q h (q.S u r r) = I • (1 : CM) := by
  unfold Q blockC blockD block
  ext
  simp [Quad.S, cm_apply, Matrix.one_apply, Pi.single_apply, apply_ite Complex.ofReal]

lemma const_seg (f : ℝ → ℂ) (hf : ∀ s ∈ Set.uIcc r t, HasDerivAt f 0 s) :
    f t = f r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ ↦ 0) hf
    intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

lemma GoodRay.iso (g : GoodRay q h u r t) (v w : Vec) :
    let p := P h (q.S u r t)
    let q' := Q h (q.S u r t)
    (p *ᵥ v) ⬝ᵥ (q' *ᵥ w) = (q' *ᵥ v) ⬝ᵥ (p *ᵥ w) := by
  have e := const_seg _ (fun s hs ↦
    ((g.sub hs).basis_ray v).wronskian (g.sub hs).symm ((g.sub hs).basis_ray w))
  rw [P_init, Q_init] at e
  exact sub_eq_zero.mp (by simpa [Matrix.smul_mulVec] using e)

lemma star_dot (v w : Vec) :
    (star v ⬝ᵥ w - star w ⬝ᵥ v).im = 2 * (star v ⬝ᵥ w).im := by
  have : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by simp [dotProduct, mul_comm]
  rw [this]
  simp; ring

lemma star_dot_self (v : Vec) : (star v ⬝ᵥ v) = (sq v : ℂ) := by
  simp [dotProduct, sq, Complex.conj_mul']

lemma GoodRay.frame (g : GoodRay q h u r t) :
    PosFrame (P h (q.S u r t)) (Q h (q.S u r t)) := by
  refine ⟨g.iso, fun v ↦ ?_⟩
  have e := const_seg _ (fun s hs ↦
    ((g.sub hs).basis_ray v).conj.wronskian (g.sub hs).symm ((g.sub hs).basis_ray v))
  rw [P_init, Q_init, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  apply_fun Complex.im at e
  rw [star_dot, star_dot] at e
  rw [dotProduct_smul, star_dot_self] at e
  simpa using e

/-! ### Linear blocks and smoothness along rays -/

namespace GoodRay
variable (g : GoodRay q h u r t)
include g

lemma diffZ : DifferentiableAt ℝ (fun s ↦ Z h (q.S u r s)) t := by
  unfold Z
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  have d := g.dS.differentiableAt
  exact DifferentiableAt.mul (by unfold Q; fun_prop)
    (DifferentiableAt.inverse (by unfold P; fun_prop) g.frame.unit)

lemma z_pair (x y : Vec) :
    x ⬝ᵥ (Z h (q.S u r t) *ᵥ y) = (Z h (q.S u r t) *ᵥ x) ⬝ᵥ y :=
  g.frame.symmetric x y

lemma z_col (v : Vec) :
    Z h (q.S u r t) *ᵥ (P h (q.S u r t) *ᵥ v) = Q h (q.S u r t) *ᵥ v := by
  rw [Z, Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ g.frame.det_unit, mul_one]

omit g in
def traceL : CM →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap _ ℝ ℂ)

lemma log_cont : ContinuousAt (logRate q h u r) t := by
  obtain ⟨_, hl, hm, _⟩ := (g.near t Set.right_mem_uIcc).self_of_nhds
  have hz := g.diffZ.continuousAt
  have l := cm.continuous.continuousAt.comp hl.continuousAt
  have m := cm.continuous.continuousAt.comp hm.continuousAt
  exact (traceL.continuous.continuousAt.comp (l.add ((m.const_smul h).mul hz))).neg.div_const _

lemma damp : HasDerivAt (amp q h u r) (amp q h u r t * logRate q h u r t) t := by
  have hi : ContinuousOn (logRate q h u r) (Set.uIcc r t) :=
    fun _ hs ↦ (g.sub hs).log_cont.continuousWithinAt
  exact (hi.intervalIntegrable.integral_hasDerivAt (g.eventually.mono fun _ k ↦ k.log_cont)).cexp

omit g in
private lemma det_deriv {p : ℝ → CM} (a : CM)
    (hd : ∀ i, HasDerivAt (fun s ↦ (p s).col i) (a *ᵥ (p t).col i) t) :
    HasDerivAt (fun s ↦ (p s).det) (a.trace * (p t).det) t := by
  have d (i j) : HasDerivAt (fun s ↦ p s i j) ((a *ᵥ (p t).col j) i) t :=
    hasDerivAt_pi.mp (hd j) i
  simp only [Matrix.det_fin_two]
  refine (((d 0 0).mul (d 1 1)).sub ((d 0 1).mul (d 1 0))).congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
    Matrix.col_apply]
  ring

lemma ddet :
    HasDerivAt (fun s ↦ (P h (q.S u r s)).det)
      ((cm (q.L (u, t)) + (h • cm (q.M (u, t))) * Z h (q.S u r t)).trace *
        (P h (q.S u r t)).det) t := by
  apply det_deriv
  intro i
  refine (g.col_ray i).dx.congr_deriv ?_
  have hz := g.z_col (Pi.single i 1)
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hz' : Z h (q.S u r t) *ᵥ (P h (q.S u r t)).col i = (Q h (q.S u r t)).col i := by
    simpa using hz
  rw [hz', ← map_smul cm]
  rfl

lemma amp_det : (amp q h u r t)^2 * (P h (q.S u r t)).det = 1 := by
  refine (const_seg (r := r) (fun s ↦ (amp q h u r s)^2 * (P h (q.S u r s)).det) ?_).trans ?_
  · intro s hs
    refine (((g.sub hs).damp.pow 2).mul (g.sub hs).ddet).congr_deriv ?_
    unfold logRate
    rw [Pi.pow_apply]
    ring
  · simp [P_init, amp]

end GoodRay

/-! ### Eikonal identity

Instead of differentiating the inverse matrix explicitly, evaluate the phase
on complex rays. At position `m + Pv` the quadratic-phase gradient is
`n + Qv`; the value there is one-half position times momentum plus a
constant (Wronskian). To compute the fixed-position derivative at one time,
follow the ray through this point; off-ray correction uses Taylor's formula.
-/

private def poly (z : CM) (m n : Vec) (c : ℂ) (x : Vec) : ℂ :=
  (n ⬝ᵥ x) - (n ⬝ᵥ m + c) / 2 + ((x-m) ⬝ᵥ (z *ᵥ (x-m))) / 2

private lemma poly_taylor {z : CM}
    (hz : ∀ a b, a ⬝ᵥ (z *ᵥ b) = (z *ᵥ a) ⬝ᵥ b)
    (m n : Vec) (c : ℂ) (x y : Vec) :
    poly z m n c (x+y) = poly z m n c x +
      (n + z *ᵥ (x-m)) ⬝ᵥ y + (y ⬝ᵥ (z *ᵥ y)) / 2 := by
  unfold poly
  rw [show x + y - m = x - m + y by abel, Matrix.mulVec_add]
  simp only [dotProduct_add, add_dotProduct]
  rw [hz (x-m) y, dotProduct_comm y (z *ᵥ (x-m))]
  ring

private lemma poly_ray {z : CM} (m n : Vec) (c : ℂ) (x p : Vec)
    (hp : n + z *ᵥ (x-m) = p) :
    poly z m n c x = (x ⬝ᵥ p + (x ⬝ᵥ n - p ⬝ᵥ m) - c) / 2 := by
  unfold poly
  rw [← hp]
  rw [sub_dotProduct, add_dotProduct, dotProduct_add, dotProduct_comm n x,
      dotProduct_comm m]
  ring

/-- Matrix-vector product (continuous bilinear). -/
def mulVL : CM →L[ℝ] Vec →L[ℝ] Vec :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ _ Matrix.add_mulVec Matrix.smul_mulVec
    Matrix.mulVec_add (fun _ _ _ ↦ Matrix.mulVec_smul ..))

private lemma poly_deriv {d : Blocks} (hd : d.Symm)
    {z : ℝ → CM} (hz : DifferentiableAt ℝ z t)
    (hs : ∀ᶠ s in 𝓝 t, ∀ a b, a ⬝ᵥ (z s *ᵥ b) = (z s *ᵥ a) ⬝ᵥ b)
    {m n x p : ℝ → Vec} (hm : d.Ray t m n) (hx : d.Ray t x p)
    (hp : ∀ᶠ s in 𝓝 t, n s + z s *ᵥ (x s - m s) = p s) (c : ℂ) :
    HasDerivAt (fun s ↦ poly (z s) (m s) (n s) c (x t))
      ((x t ⬝ᵥ d.vp (x t) (p t) - d.vx (x t) (p t) ⬝ᵥ p t) / 2) t := by
  have dw := hx.wronskian hd hm
  have dr := (((dot_deriv hx.dx hx.dp).add dw).sub_const c).div_const 2

  let y := fun s ↦ x t - x s
  have yt : y t = 0 := sub_self _
  have dy : HasDerivAt y (-d.vx (x t) (p t)) t := hx.dx.const_sub (x t)
  have dzy := ((mulVL.hasFDerivAt.comp_hasDerivAt _ hz.hasDerivAt).clm_apply dy)
  have drem : HasDerivAt (fun s ↦ (y s ⬝ᵥ (z s *ᵥ y s)) / 2) 0 t :=
    ((dot_deriv dy dzy).div_const 2).congr_deriv (by simp [yt])
  refine (((dr.add (dot_deriv hx.dp dy)).add drem).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [yt, dotProduct_zero, dotProduct_neg, dotProduct_comm (p t)]
    ring
  · filter_upwards [hs, hp] with s hs hp
    have e := poly_taylor hs (m s) (n s) c (x s) (y s)
    rw [show x s + y s = x t by unfold y; abel, hp,
      poly_ray _ _ _ (x s) (p s) hp] at e
    exact e

/-- Momentum, i.e. gradient of the complex phase. -/
def mom (h : ℝ) (S : Transfer) (a b Y : X 2) : Vec :=
  cv (push h S a b).2 + Z h S *ᵥ (cv Y - cv (push h S a b).1)

lemma phase_taylor {S : Transfer}
    (hf : PosFrame (P h S) (Q h S)) (a b X Y : StableAttractors.X 2) :
    phase h S a b (X+Y) = phase h S a b X +
      mom h S a b X ⬝ᵥ cv Y + (cv Y ⬝ᵥ (Z h S *ᵥ cv Y)) / 2 := by
  unfold phase
  rw [map_add cv]
  exact poly_taylor hf.symmetric _ _ _ _ _

/-- Scalar quadratic Hamiltonian. -/
def Blocks.ham (d : Blocks) (x p : Vec) : ℂ :=
  (cm d.L *ᵥ x) ⬝ᵥ p + ((cm d.T *ᵥ p) ⬝ᵥ p + x ⬝ᵥ (cm d.U *ᵥ x)) / 2

lemma Blocks.neg_ham (d : Blocks) (x p : Vec) :
    -d.ham x p = (x ⬝ᵥ d.vp x p - d.vx x p ⬝ᵥ p) / 2 := by
  have : x ⬝ᵥ ((cm d.L)ᵀ *ᵥ p) = (cm d.L *ᵥ x) ⬝ᵥ p := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  simp only [ham, vp, vx, dotProduct_neg, dotProduct_add, add_dotProduct, this]
  ring

namespace GoodRay
variable (g : GoodRay q h u r t)
include g

lemma d_phase (a b Y : X 2) :
    HasDerivAt (fun s ↦ phase h (q.S u r s) a b Y)
      (-(blocks q h u t).ham (cv Y) (mom h (q.S u r t) a b Y)) t := by
  rw [Blocks.neg_ham]
  let S := q.S u r
  let z s := Z h (S s)
  let m s := cv (push h (S s) a b).1
  let n s := cv (push h (S s) a b).2
  let v := (P h (S t))⁻¹ *ᵥ (cv Y - m t)
  let x s := m s + P h (S s) *ᵥ v
  let p s := n s + Q h (S s) *ᵥ v
  have xt : x t = cv Y := by
    unfold x v S; rw [g.frame.solve]; abel
  have hp : ∀ᶠ s in 𝓝 t, n s + z s *ᵥ (x s - m s) = p s := by
    filter_upwards [g.eventually] with s gs
    unfold x p z S
    rw [add_sub_cancel_left, gs.z_col]
  have d := poly_deriv (x := x) (p := p) g.symm g.diffZ
    (g.eventually.mono fun _ gs ↦ gs.z_pair)
    (g.push_ray a b) ((g.push_ray a b).add (g.basis_ray v)) hp (cv b ⬝ᵥ cv a)
  rw [← hp.self_of_nhds, xt] at d
  exact d

lemma d_packet (a b Y : X 2) :
    HasDerivAt (fun s ↦ packet q h u r s a b Y)
      ((logRate q h u r t - I * (blocks q h u t).ham (cv Y) (mom h (q.S u r t) a b Y))
        * packet q h u r t a b Y) t := by
  refine (g.damp.mul ((g.d_phase a b Y).const_mul I).cexp).congr_deriv ?_
  unfold packet
  ring

end GoodRay

/-! ### Gaussian size and initialization -/

lemma phase_im {S : Transfer}
    (hf : PosFrame (P h S) (Q h S)) (a b Y : X 2) :
    (phase h S a b Y).im =
      sq ((P h S)⁻¹ *ᵥ (cv Y - cv (push h S a b).1)) / 2 := by
  unfold phase Z
  rw [← hf.metric, star_sub, cv_star, cv_star]
  simp only [cv_dot, Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.ofReal_im]
  ring

lemma phase_gaussian {S : Transfer}
    (hf : PosFrame (P h S) (Q h S)) (a b Y : X 2) :
    ‖Complex.exp (I * phase h S a b Y)‖ =
      Real.exp (-(sq ((P h S)⁻¹ *ᵥ (cv Y - cv (push h S a b).1)) / 2)) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, phase_im hf]

/-- Exact packet at the launch time. -/
lemma packet_init (hh : h ≠ 0) (a b Y : X 2) :
    packet q h u r r a b Y =
      Complex.exp (-((Y-a) ⬝ᵥ (Y-a) : ℝ) / 2) * Torus.wave b (Y-a) := by
  have hz : Z h (q.S u r r) = I • (1 : CM) := by
    simp [Z, P_init, Q_init]
  have hp : push h (q.S u r r) a b = (a, b) := by simp [push, Quad.S, hh]
  unfold packet phase
  rw [hp, hz, show amp q h u r r = 1 by simp [amp], one_mul, Torus.wave, ← Complex.exp_add]
  apply congrArg
  dsimp only
  rw [← map_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    cv_dot, cv_dot, cv_dot, dotProduct_sub b, Complex.ofReal_sub]
  linear_combination (((Y-a) ⬝ᵥ (Y-a) : ℝ) : ℂ) / 2 * Complex.I_mul_I

end

/-! ### Quadratic Schrödinger equation -/

abbrev ST := ℝ × X 2

namespace Blocks

variable (d : Blocks)

def space (f : X 2 → ℂ) (Y : X 2) : ℂ :=
  (∑ i, d.L.mv Y i • pd i f Y) +
  (-I/2) * (∑ i, ∑ j, d.T i j • pd i (pd j f) Y) +
  (d.L.tr / 2 + (I/2) * d.U.bil Y Y) * f Y

def op (f : ST → ℂ) (x : ST) : ℂ :=
  pd (.inl ()) f x +
  (∑ i, d.L.mv x.2 i • pd (.inr i) f x) +
  (-I/2) * (∑ i, ∑ j, d.T i j • pd (.inr i) (pd (.inr j) f) x) +
  (d.L.tr / 2 + (I/2) * d.U.bil x.2 x.2) * f x

variable {f : ST → ℂ} {t : ℝ} {Y : X 2}

lemma split (hf : CAt 2 f (t, Y)) :
    d.op f (t, Y) = deriv (fun s ↦ f (s, Y)) t + d.space (fun y ↦ f (t, y)) Y := by
  have h (i j) : pd (.inr i) (pd (.inr j) f) (t, Y) =
      pd i (pd j (fun y ↦ f (t, y))) Y := (pds_right [i, j] hf).symm
  have hd := hf.diff (by decide)
  simp only [op, space, h, pd_inr _ hd, pd_inl _ hd, pd_real, add_assoc]

lemma local2 (x : ST) : Local2 x (fun g ↦ d.op g x) := by
  have mul {A : (ST → ℂ) → ℂ} {c : ℂ} (h : Local2 x A) :
      Local2 x (fun g ↦ c * A g) := h.map (ContinuousLinearMap.mul ℝ ℂ c)
  unfold op
  exact .add (.add
    (.add (Local2.first _) (.sum _ fun i ↦ (Local2.first _).smul _))
    (mul (.sum _ fun i ↦ .sum _ fun j ↦ (Local2.second _ _).smul _)))
    (mul .val)

lemma mul (hf : CAt 2 f (t, Y)) (c : ℂ) :
    d.op (fun x ↦ f x * c) (t, Y) = d.op f (t, Y) * c := by
  let A := (ContinuousLinearMap.mul ℝ ℂ).flip c
  have h (i) : pd i (fun x ↦ f x * c) (t, Y) = pd i f (t, Y) * c :=
    pd_clm i A (hf.diff (by decide))
  have hh (i j) : pd i (pd j (fun x ↦ f x * c)) (t, Y) = pd i (pd j f) (t, Y) * c :=
    pds_clm A [i, j] hf
  simp only [op, h, hh, add_mul, Finset.sum_mul, mul_assoc, smul_mul_assoc]

end Blocks

namespace GoodRay

variable {q : Quad} {h u r t : ℝ}
variable (g : GoodRay q h u r t) (a b Y : X 2)

private lemma cv_axis (i) : cv (axis (X 2) i) = Pi.single i 1 := by
  ext j
  change (((Pi.single i 1 : X 2) j : ℝ) : ℂ) = _
  by_cases h : j = i <;> simp [h]

include g

private lemma grad_line (i) :
    HasDerivAt (fun v : ℝ ↦ packet q h u r t a b (Y + v • axis (X 2) i))
      (I * mom h (q.S u r t) a b Y i * packet q h u r t a b Y) 0 := by
  have d : HasDerivAt (fun v : ℝ ↦ phase h (q.S u r t) a b (Y + v • axis (X 2) i))
      (mom h (q.S u r t) a b Y i) 0 := by
    simp only [phase_taylor g.frame, map_smul cv, cv_axis, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, dotProduct_single_one, Complex.real_smul]
    have hi : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
    refine HasDerivAt.congr_deriv
      (((hi.mul_const _).const_add _).add ((hi.mul (hi.mul_const _)).div_const _)) ?_
    simp
  unfold packet
  refine ((d.const_mul I).cexp.const_mul _).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

private lemma grad (hf : DifferentiableAt ℝ (packet q h u r t a b) Y) (i) :
    pd i (packet q h u r t a b) Y =
      I * mom h (q.S u r t) a b Y i * packet q h u r t a b Y :=
  (hf.along_line _).unique (g.grad_line a b Y i)

private lemma hess (hf : CAt 2 (packet q h u r t a b) Y) (i j) :
    pd i (pd j (packet q h u r t a b)) Y =
      let p := mom h (q.S u r t) a b Y
      (I * Z h (q.S u r t) j i - p j * p i) * packet q h u r t a b Y := by
  apply ((hf.pd j (by decide)).diff1.along_line (axis _ i)).unique
  let l := fun v : ℝ ↦ Y + v • axis (X 2) i
  have d : HasDerivAt (fun v ↦ mom h (q.S u r t) a b (l v) j)
      (Z h (q.S u r t) j i) 0 := by
    simp only [l, mom, map_add cv, map_smul cv, cv_axis, add_sub_right_comm,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.add_apply, Pi.smul_apply]
    refine (((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).const_add _).congr_deriv ?_)
    rw [one_smul]; rfl
  refine (((d.const_mul I).mul (g.grad_line a b Y i)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [l, zero_smul, add_zero]
    linear_combination mom h (q.S u r t) a b Y j * mom h (q.S u r t) a b Y i *
      packet q h u r t a b Y * Complex.I_sq
  · have ht : Tendsto l (𝓝 0) (𝓝 Y) := by
      simpa [l] using (show Continuous l by unfold l; fun_prop).tendsto 0
    filter_upwards [ht.eventually (hf.ev (by decide))] with v hv
    exact g.grad a b _ (hv.diff (by decide)) j

omit g in
private lemma cancel (d : Blocks) (Y : X 2) (p : Vec) (z : CM) (c : ℂ) :
    (-(cm d.L + cm d.T * z).trace / 2 - I * d.ham (cv Y) p) * c +
      ((∑ i, d.L.mv Y i • (I * p i * c)) +
      (-I/2) * (∑ i, ∑ j, d.T i j • ((I * z j i - p j * p i) * c)) +
      (d.L.tr / 2 + (I/2) * d.U.bil Y Y) * c) = 0 := by
  have hess : (∑ i, ∑ j, d.T i j • ((I * z j i - p j * p i) * c)) =
      (I * (cm d.T * z).trace - (cm d.T *ᵥ p) ⬝ᵥ p) * c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      cm_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Complex.real_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have grad : (∑ i, d.L.mv Y i • (I * p i * c)) =
      I * ((cm d.L *ᵥ cv Y) ⬝ᵥ p) * c := by
    rw [← cv_mv, dotProduct, Finset.mul_sum, Finset.sum_mul]
    simp only [cv_apply, Complex.real_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have pot : cv Y ⬝ᵥ (cm d.U *ᵥ cv Y) = d.U.bil Y Y := by
    rw [← cv_mv, cv_dot, Mat.bil_eq_dot]
  have tr : (cm d.L).trace = d.L.tr := by simp [cm_apply, Matrix.trace, Mat.tr]
  rw [hess, grad, Matrix.trace_add, tr, Blocks.ham, pot]
  linear_combination -(cm d.T * z).trace * c / 2 * Complex.I_sq

lemma packet_op
    (hf : CAt 2 (fun x : ST ↦ packet q h u r x.1 a b x.2) (t, Y)) :
    (blocks q h u t).op (fun x ↦ packet q h u r x.1 a b x.2) (t, Y) = 0 := by
  have hY : CAt 2 (packet q h u r t a b) Y :=
    CAt.chain (f := fun y ↦ (t, y)) hf (contDiffAt_const.prodMk contDiffAt_id)
  rw [Blocks.split _ hf, (g.d_packet a b Y).deriv]
  simp only [Blocks.space, g.hess a b Y hY, g.grad a b Y (hY.diff (by decide)),
    logRate, ← map_smul cm]
  exact cancel (blocks q h u t) ..

end GoodRay

/-!
## Pairing identity

The overlap of two solutions is locally conserved; used for uniqueness up to negligible errors.
-/

namespace Dual

open MeasureTheory
open scoped ComplexConjugate

variable (d : Blocks)

def density (f g : ST → ℂ) (x : ST) : ℂ :=
  f x * conj (g x)

def grad (i : Fin 2) (f : ST → ℂ) (x : ST) : ℂ :=
  ∑ j, d.T i j • pd (.inr j) f x

def flux (f g : ST → ℂ) (i : Fin 2) (x : ST) : ℂ :=
  d.L.mv x.2 i • density f g x +
  (-I/2) * (density (grad d i f) g x - density f (grad d i g) x)

variable {f g : ST → ℂ} {x : ST}

private lemma prodρ {i} {u v : ST → ℂ} (hf : PD i f x u) (hg : PD i g x v) :
    PD i (density f g) x (fun y ↦ u y * conj (g y) + f y * conj (v y)) :=
  hf.mul (hg.clm Complex.conjCLE.toContinuousLinearMap)

private lemma leaf (hf : CAt 2 f x) (i) : PD i f x (pd i f) :=
  .leaf (hf.lower (by decide))

private lemma grad_pd (hf : CAt 2 f x) (i) :
    PD (.inr i) (grad d i f) x (fun x ↦ ∑ j, d.T i j • pd (.inr i) (pd (.inr j) f) x) :=
  .sum fun j _ ↦ .const_smul (.leaf (hf.pd _ (by decide)))

private def row (f : ST → ℂ) (x : ST) (i : Fin 2) : ℂ :=
  d.L.mv x.2 i • pd (.inr i) f x +
  (-I/2) * (∑ j, d.T i j • pd (.inr i) (pd (.inr j) f) x) +
  ((d.L i i : ℂ) / 2) * f x

private lemma flux_pd (hf : CAt 2 f x) (hg : CAt 2 g x) (i) :
    PD (.inr i) (flux d f g i) x (fun x ↦
      row d f x i * conj (g x) + f x * conj (row d g x i) +
      (-I/2) * (grad d i f x * conj (pd (.inr i) g x)
        - pd (.inr i) f x * conj (grad d i g x))) := by
  have h := leaf hf (.inr i)
  have k := leaf hg (.inr i)
  have v : PD (.inr i) (fun y ↦ d.L.mv y.2 i) x (fun _ ↦ d.L i i) := by
    let m : ST →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (d.L.clm.comp (.snd ℝ _ _))
    have : m (axis _ (.inr i)) = d.L i i := dotProduct_single_one (d.L i) i
    rw [← this]
    exact PD.id.clm m
  have lift := (prodρ (grad_pd d hf i) k).sub (prodρ h (grad_pd d hg i))
  refine Eq.mp (congrArg (PD (.inr i) (flux d f g i) x) ?_) ((v.smul (prodρ h k)).add lift.const_mul)
  funext y
  unfold row
  simp only [density, Complex.real_smul, map_add, map_mul, map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

private lemma rows (f : ST → ℂ) :
    d.op f x = pd (.inl ()) f x + (∑ i, row d f x i) +
      (I/2 * d.U.bil x.2 x.2) * f x := by
  simp only [Blocks.op, row, Finset.sum_add_distrib, Mat.tr, Complex.ofReal_sum,
    ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private lemma cancel (hs : d.Symm) (f g : ST → ℂ) (x) :
    (∑ i, grad d i f x * conj (pd (.inr i) g x)) =
    ∑ i, pd (.inr i) f x * conj (grad d i g x) := by
  simp only [grad, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have e : (d.T j i : ℂ) = d.T i j := congrArg (fun m : CM ↦ m i j) hs.1
  rw [e]; ring

lemma conservation (hs : d.Symm) (hf : CAt 2 f x) (hg : CAt 2 g x)
    (ef : d.op f x = 0) (eg : d.op g x = 0) :
    pd (.inl ()) (density f g) x + (∑ i, pd (.inr i) (flux d f g i) x) = 0 := by
  rw [(prodρ (leaf hf _) (leaf hg _)).eq]
  simp only [(flux_pd d hf hg _).eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, cancel d hs, sub_self, mul_zero, add_zero]
  rw [rows] at ef eg
  have e := congrArg (starRingEnd ℂ) eg
  simp only [map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, map_zero] at e
  linear_combination conj (g x) * ef + f x * e

structure Cut (K : Set (X 2)) (χ : X 2 → ℝ) : Prop where
  compact : IsCompact K
  support : Function.support χ ⊆ K
  smooth (y) : CAt 1 χ y

variable {K : Set (X 2)} {χ : X 2 → ℝ}

private lemma parts (hc : Cut K χ) {g : X 2 → ℂ}
    (hg : ∀ y ∈ K, CAt 1 g y) (i) :
    (∫ y in K, χ y • pd i g y) = - ∫ y in K, pd i χ y • g y :=
  by_parts_on volume (.lsmul ℝ ℝ) i hc.compact
    (Set.inter_subset_left.trans (closure_minimal hc.support hc.compact.isClosed))
    (fun y _ ↦ hc.smooth y) hg Set.Subset.rfl

def overlap (K : Set (X 2)) (χ : X 2 → ℝ) (f g : ST → ℂ) (t : ℝ) : ℂ :=
  ∫ y in K, χ y • density f g (t, y)

def error (K : Set (X 2)) (χ : X 2 → ℝ) (f g : ST → ℂ) (t : ℝ) : ℂ :=
  ∑ i, ∫ y in K, pd i χ y • flux d f g i (t, y)

structure Solution (K : Set (X 2)) (d : Blocks) (f : ST → ℂ) (t : ℝ) : Prop where
  smooth (y) (hy : y ∈ K) : CAt 2 f (t, y)
  pde (y) (hy : y ∈ K) : d.op f (t, y) = 0

lemma rate (hc : Cut K χ) {t : ℝ} (hs : d.Symm)
    (hf : Solution K d f t) (hg : Solution K d g t) :
    CAt 1 (overlap K χ f g) t ∧ pd () (overlap K χ f g) t = error d K χ f g t := by
  have c (y) (hy : y ∈ K) : CAt 1 (density f g) (t, y) :=
    (prodρ (leaf (hf.smooth y hy) (.inl ())) (leaf (hg.smooth y hy) _)).reg
  let v := fun s y ↦ χ y • density f g (s, y)
  have h : IntJet 1 (volume.restrict K) v t :=
    intJet_compact hc.compact fun y hy ↦
      (CAt.chain (f := Prod.snd) (hc.smooth y) contDiffAt_snd).smul (c y hy)
  refine ⟨h.reg, ?_⟩
  let w := fun i y ↦ flux d f g i (t, y)
  have cw (i y) (hy : y ∈ K) : CAt 1 (flux d f g i) (t, y) :=
    (flux_pd d (hf.smooth y hy) (hg.smooth y hy) i).reg
  have dv (y) (hy : y ∈ K) :
      pd () (fun s ↦ v s y) t = -∑ i, χ y • pd i (w i) y := by
    have e := conservation d hs (hf.smooth y hy) (hg.smooth y hy) (hf.pde y hy) (hg.pde y hy)
    simp only [pd_inl _ (c y hy).diff1, pd_inr _ (cw _ y hy).diff1] at e
    refine ((PD.leaf (c y hy).left).const_smul.eq).trans ?_
    rw [eq_neg_of_add_eq_zero_left e, smul_neg, Finset.smul_sum]
  refine (h.pds [()] (by decide)).trans ?_
  refine (setIntegral_congr_fun hc.compact.measurableSet dv).trans ?_
  rw [integral_neg, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [parts hc (g := w i) (fun y hy ↦ (cw i y hy).right) i, neg_neg]
  · exact fun i _ ↦ ContinuousOn.integrableOn_compact hc.compact fun y hy ↦
      ((hc.smooth y).continuousAt.smul
        ((cw i y hy).right.pd i (show 0 + 1 ≤ 1 by decide)).continuousAt).continuousWithinAt

lemma transfer (hc : Cut K χ) {a b : ℝ} {d : ℝ → Blocks}
    (h : ∀ t ∈ Set.uIcc a b, (d t).Symm ∧ Solution K (d t) f t ∧ Solution K (d t) g t) :
    overlap K χ f g b =
      overlap K χ f g a + ∫ t in a..b, error (d t) K χ f g t := by
  have ht := fun t hs ↦ rate (d t) hc (h t hs).1 (h t hs).2.1 (h t hs).2.2
  rw [← intervalIntegral.integral_congr (fun t hs ↦ (ht t hs).2),
    intervalIntegral.integral_deriv_eq_sub' (overlap K χ f g), add_sub_cancel]
  · exact funext fun _ ↦ (pd_real _ _).symm
  · exact fun t hs ↦ (ht t hs).1.diff1
  · intro t hs
    exact ((ht t hs).1.pd _ (show 0 + 1 ≤ 1 by decide)).continuousAt.continuousWithinAt

def test (χ : X 2 → ℝ) (f : ST → ℂ) (t : ℝ) (a y : X 2) : ℂ :=
  χ y • (Complex.exp (-((y-a) ⬝ᵥ (y-a) : ℝ) / 2) * f (t, y))

lemma readout (hc : Cut K χ) (q : Quad) {h : ℝ} (hh : h ≠ 0) (u t : ℝ) (a ξ : X 2) :
    Torus.ft (test χ f t a) ξ =
      Torus.wave (-ξ) a *
        overlap K χ f (fun x ↦ packet q h u t x.1 a ξ x.2) t := by
  unfold Torus.ft overlap density test
  rw [← integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · congr 1
    ext1 y
    have e : Torus.wave (-ξ) y = Torus.wave (-ξ) a * conj (Torus.wave ξ (y-a)) := by
      rw [Torus.conj_wave, ← Torus.wave_add, add_sub_cancel]
    dsimp only
    rw [e, packet_init hh]
    simp only [Complex.real_smul, map_mul, ← Complex.exp_conj, map_div₀,
      map_neg, Complex.conj_ofReal, map_ofNat]
    ring
  · intro y hy
    have : χ y = 0 := by by_contra h; exact hy (hc.support h)
    rw [this, zero_smul, mul_zero]

end Dual

/-! ## Evolution by superposition -/

open MeasureTheory

def inner (q : Quad) (B h u r t : ℝ) (f : X 2 → ℂ) (a Y : X 2) : ℂ :=
  Torus.cvol 2 • ∫ b, term q B h u r t f a b Y

def centers (B : ℝ) : Set (X 2) := Metric.closedBall 0 (B^2)
def momenta (B : ℝ) : Set (X 2) := Metric.closedBall 0 (2*B)

variable {q : Quad} {B h u r t : ℝ} {f : X 2 → ℂ} {Y : X 2}

lemma weight_off (hb : 0 < B) {b} (hx : b ∉ momenta B) :
    weight B b = 0 := by
  unfold weight
  rw [lowBall_off hb hx, Complex.ofReal_zero]

lemma inner_eq (hb : 0 < B) (a : X 2) :
    inner q B h u r t f a Y =
      Torus.cvol 2 • ∫ b in momenta B, term q B h u r t f a b Y := by
  rw [inner, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro b hx
  rw [term, weight_off hb hx, zero_mul, mul_zero]

/-- Regularity conditions along one launch center. -/
def Regular (q : Quad) (B h u r t : ℝ) (f : X 2 → ℂ) (Y a : X 2) : Prop :=
  CAt 2 (fun z : ST × X 2 ↦ inner q B h u r z.1.1 f z.2 z.1.2) ((t, Y), a) ∧
    ∀ b ∈ momenta B,
      CAt 2 (fun z : ST × X 2 ↦ term q B h u r z.1.1 f a z.2 z.1.2) ((t, Y), b) ∧
      CAt 2 (fun z : ST ↦ packet q h u r z.1 a b z.2) (t, Y)

lemma evolve_op (hb : 0 < B) (g : GoodRay q h u r t)
    (hc : ∀ a ∈ centers B, Regular q B h u r t f Y a) :
    let y := fun z : ST ↦ evolve q B h u r z.1 f z.2
    CAt 2 y (t, Y) ∧ (blocks q h u t).op y (t, Y) = 0 := by
  have hc₁ : IntJet 2 (volume.restrict (centers B))
      (fun z : ST ↦ fun a ↦ inner q B h u r z.1 f a z.2) (t, Y) :=
    intJet_compact (isCompact_closedBall ..) (fun a ha ↦ (hc a ha).1)
  have hl := (blocks q h u t).local2 (t, Y)
  refine ⟨hc₁.reg, (hl.through hc₁).eq.symm.trans (setIntegral_eq_zero_of_forall_eq_zero ?_)⟩
  intro a ha
  have hc₂ : IntJet 2 (volume.restrict (momenta B))
      (fun z : ST ↦ fun b ↦ term q B h u r z.1 f a b z.2) (t, Y) :=
    intJet_compact (isCompact_closedBall ..) (fun b hb ↦ ((hc a ha).2 b hb).1)
  simp only [inner_eq hb]
  rw [hl.on_smul, ← (hl.through hc₂).eq, setIntegral_eq_zero_of_forall_eq_zero, smul_zero]
  intro b hb
  have hp := ((hc a ha).2 b hb).2
  unfold term
  rw [Blocks.mul _ hp, g.packet_op a b Y hp, zero_mul]

lemma evolve_mul (c : ℂ) :
    evolve q B h u r t (fun y ↦ c * f y) Y = c * evolve q B h u r t f Y := by
  unfold evolve
  rw [← integral_const_mul]
  congr 1
  ext1 a
  rw [mul_smul_comm, ← integral_const_mul]
  have ft (b) : Torus.ft (localize (fun y ↦ c * f y) a) b =
      c * Torus.ft (localize f a) b := by
    unfold Torus.ft localize
    rw [← integral_const_mul]
    simp only [mul_left_comm _ c]
  simp only [term, ft, mul_left_comm _ c]

/-! ### Initial reconstruction -/

def gauss (x : X 2) : ℂ :=
  Complex.exp (-(x ⬝ᵥ x : ℝ) / 2)

lemma inner_initial (hh : h ≠ 0) (a : X 2) :
    inner q B h u r r f a Y - window (Y-a) • f Y =
      gauss (Y-a) * (Torus.ift (fun b ↦ weight B b * Torus.ft (localize f a) b) (Y-a)
        - localize f a (Y-a)) := by
  unfold inner Torus.ift
  rw [mul_sub, mul_smul_comm, ← integral_const_mul]
  simp only [term, packet_init hh, gauss, mul_assoc]
  congr 1
  rw [localize, add_sub_cancel, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, neg_div,
    neg_add_cancel, Complex.exp_zero, one_mul, Complex.real_smul]

lemma evolve_initial (hreg : ∀ a ∈ centers B, Regular q B h u r r f Y a)
    (hY : ‖Y‖ + 2 ≤ B^2) :
    evolve q B h u r r f Y - f Y =
      ∫ a in centers B, inner q B h u r r f a Y - window (Y-a) • f Y := by
  have hc : ContinuousOn (fun a ↦ inner q B h u r r f a Y) (centers B) := fun a ha ↦
    ((hreg a ha).1.continuousAt.comp (f := fun z ↦ ((r, Y), z))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hk : IsCompact (centers B) := isCompact_closedBall ..
  rw [integral_sub (hc.integrableOn_compact hk), integral_smul_const]
  · rw [centers, window_integral_shift hY, one_smul]; rfl
  · exact ContinuousOn.integrableOn_compact hk
      (((window_smooth.continuous.comp (continuous_const.sub continuous_id)).smul
        continuous_const).continuousOn)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Para
