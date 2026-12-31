module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Center
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Null frames, transverse extension (PRS Poisson kernel)

Angular differentiation and zero mean of total derivatives (Haar on rotations).
Then basic Minkowski geometry in the moving null frame attached to the angular
variable. Then we construct cone data subject to a constraint, `flux = 0`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Matrix MeasureTheory _root_.Set Sphere
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo
sb_fix_matrix

-- Instance path shortcuts here where all normed structures are canonical.

namespace Aligned

variable (E ι κ : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype κ]

@[reducible] scoped instance (priority := 1200) : NormedSpace ℂ (ι → E) := by infer_instance
@[reducible] scoped instance (priority := 1200) :
    NormedSpace ℂ (Matrix ι κ E) := by infer_instance

scoped instance (priority := 1200) [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (ι → E) := by infer_instance
scoped instance (priority := 1200) [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (Matrix ι κ E) := by infer_instance

end Aligned

open scoped Aligned

section Haar
open Measure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def probability : Measure G :=
  haarMeasure ⟨⟨univ, isCompact_univ⟩,
    show (interior (univ : Set G)).Nonempty from by simp⟩

instance : IsProbabilityMeasure (probability G) := ⟨haarMeasure_self⟩

instance : (probability G).IsMulLeftInvariant := by
  unfold probability
  infer_instance

instance [SecondCountableTopology G] : (probability G).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have := isMulLeftInvariant_map_mul_right (μ := probability G) g
  symm
  apply (haarMeasure_eq_iff _ _).mpr
  change (Measure.map _ _) univ = _
  rw [Measure.map_apply (measurable_mul_const _) MeasurableSet.univ, preimage_univ, measure_univ]

end Haar

theorem integrable_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace SOBo

scoped instance (priority := 1300) : MeasurableSpace SO := borel _

scoped instance : BorelSpace SO := ⟨rfl⟩

end SOBo

open scoped SOBo

abbrev σ : Measure SO := probability SO

abbrev Tang := Fin 2

section Flow
open Sphere.SO

def turn : SO := phase (Real.pi / 2)

/-- Geodesic-flow generator in direction `i`. -/
def swing (i : Tang) (t : ℝ) : SO :=
  if i = 0 then arc t else turn * arc t * turn⁻¹

@[simp] theorem swing_zero (i : Tang) : swing i 0 = 1 := by simp [swing, arc_zero]

theorem swing_add (i : Tang) (s t : ℝ) : swing i (s+t) = swing i s * swing i t := by
  unfold swing
  split <;> simp [arc_add, mul_assoc]

theorem contDiffAt_swing (i : Tang) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun t => (swing i t).1) t := by
  unfold swing
  split
  · exact contDiff_arc.contDiffAt
  exact (contDiffAt_const.matrix_mul contDiff_arc.contDiffAt).matrix_mul contDiffAt_const

def cart (g : SO) (j : Tang) : V 3 := g.1.col j.castSucc

private theorem cart_zero_turn (g : SO) : cart (g * turn) 0 = cart g 1 := by
  change (up (g * turn)).col 0 = _
  rw [turn, phase_up, rot2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  funext i
  rw [col_apply, mul_apply, Fin.sum_univ_two]
  exact show _ * 0 + _ * 1 = _ from by rw [mul_zero, zero_add, mul_one]; rfl

private theorem cart_one_turn (g : SO) : cart (g * turn) 1 = -cart g 0 := by
  change (up (g * turn)).col 1 = _
  rw [turn, phase_up, rot2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  funext i
  rw [col_apply, mul_apply, Fin.sum_univ_two]
  change _ * (-1) + _ * 0 = _
  rw [mul_zero, add_zero, mul_neg_one]
  rfl

private theorem ang_turn (g : SO) : ang (g * turn) = ang g := phase_ang ..

private theorem swing_one (g : SO) (t : ℝ) :
    (g * swing 1 t) * turn = g * turn * arc t := by simp [swing, mul_assoc]

theorem tangent_cases (i : Tang) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

theorem deriv_ang (g : SO) (i : Tang) :
    HasDerivAt (fun t => ang (g * swing i t)) (cart g i) 0 := by
  rcases tangent_cases i with rfl|rfl
  · simpa only [arc_zero, mul_one] using! hasDerivAt_ang_arc g 0
  simp_rw [← ang_turn (g * swing _ _), swing_one, ← cart_zero_turn]
  simpa only [arc_zero, mul_one] using! hasDerivAt_ang_arc (g * turn) 0

theorem deriv_cart (g : SO) (i j : Tang) :
    HasDerivAt (fun t => cart (g * swing i t) j) (if i = j then -ang g else 0) 0 := by
  have h (g : SO) : HasDerivAt (fun t => cart (g * arc t) 0) (-ang g) 0 := by
    simpa only [arc_zero, mul_one] using! hasDerivAt_dir_arc g 0
  have e (g : SO) (t : ℝ) : cart (g * arc t) 1 = cart g 1 := arc_perp ..
  have z (g : SO) : HasDerivAt (fun t => cart (g * arc t) 1) 0 0 := by
    simp_rw [e]; exact hasDerivAt_const ..
  rcases tangent_cases i with rfl|rfl <;> rcases tangent_cases j with rfl|rfl
  · exact h _
  · exact z _
  · have neg g : cart g 0 = -cart (g * turn) 1 := by rw [cart_one_turn, neg_neg]
    simp_rw [neg, swing_one, e]
    exact hasDerivAt_const ..
  · simp_rw [← cart_zero_turn, swing_one]
    simpa only [ang_turn] using! h (g * turn)

end Flow

theorem integral_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : SO → E} (i : Tang) (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ g, HasDerivAt (fun t => f (g * swing i t)) (f' g) 0) :
    ∫ g, f' g ∂σ = 0 := by
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf'.continuousOn
  let a t g := f (g * swing i t)
  let b t g := f' (g * swing i t)
  have hd g t : HasDerivAt (fun t => a t g) (b t g) t := by
    have d := h (g * swing i t)
    rw [← sub_self t] at d
    simpa only [mul_assoc, ← swing_add, add_sub_cancel] using d.comp_sub_const t t
  have ha t : Integrable (a t) σ :=
    integrable_cont (hf.comp (continuous_id.mul continuous_const))
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (.of_forall fun t => (ha t).aestronglyMeasurable) (ha 0) (F' := b)
    (integrable_cont (hf'.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
    (.of_forall fun _ _ _ => hb _ trivial) (integrable_const B)
    (.of_forall fun g t _ => hd g t)).2
  simp only [a, b, integral_mul_right_eq_self] at d
  exact d.unique (hasDerivAt_const ..)

variable {m : ℕ}

private theorem exists_delta (m : ℕ) (i : Tang) :
    ∃ L : Gas m →L[ℂ] Gas m, ∀ (u : Gas m) g,
      HasDerivAt (fun t => u (g * swing i t)) (L u g) 0 := by
  have H (u : Gas m) : ∃ v : Gas m, ∀ g, HasDerivAt (fun t => u (g * swing i t)) (v g) 0 := by
    have hd g : ContDiffAt ℝ ∞ (fun t => u (g * swing i t)) 0 :=
      u.poly.contDiffAt fun _ =>
        (contDiffAt_const.matrix_mul (contDiffAt_swing i 0)).matrix_elem _ _
    let d g := deriv (fun t => u (g * swing i t)) 0
    have hp : APoly m d :=
      (IsPoly.fderiv (.of_forall fun t => u.poly.rot_right (swing i t))
        (fun g => (hd g).differentiableAt (by simp))).map
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).toLinearMap
    exact ⟨Angular.pick _ _ d, fun g => by
      rw [Angular.pick_apply hp trivial]
      exact ((hd g).differentiableAt (by simp)).hasDerivAt⟩
  choose L h using H
  exact ⟨LinearMap.toContinuousLinearMap
    { toFun := L
      map_add' := fun u v => Angular.ext _ _ fun g => (h (u + v) g).unique (by
        simp only [Angular.add_apply]
        exact (h u g).add (h v g))
      map_smul' := fun c u => Angular.ext _ _ fun g =>
        (h (c • u) g).unique (by
          simp only [Angular.smul_apply]
          exact (h u g).const_smul c) }, h⟩

@[no_expose] def delta (i : Tang) : Gas m →L[ℂ] Gas m :=
  (exists_delta m i).choose

theorem deriv_delta (i : Tang) (u : Gas m) (g : SO) :
    HasDerivAt (fun t => u (g * swing i t)) (delta i u g) 0 :=
  (exists_delta m i).choose_spec u g

def component {b : Fiber} (L : b.E →L[ℂ] ℂ) : Angular b m →L[ℂ] Gas m :=
  (Angular.pick _ _).comp (ContinuousLinearMap.pi fun g => L.comp (Angular.eval g))

@[simp] theorem component_apply {b : Fiber} (L : b.E →L[ℂ] ℂ) (u : Angular b m) (g : SO) :
    component L u g = L (u g) :=
  Angular.pick_apply (b := gasFiber) (u.poly.map (L.restrictScalars ℝ).toLinearMap) trivial g

def c0 : Scalar m →L[ℂ] Gas m := component (.id ℂ ℂ)

def c1 (i : Tang) : Vec m →L[ℂ] Gas m := component (.proj i)

def c2 (i j : Tang) : TF m →L[ℂ] Gas m :=
  component (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

@[simp] theorem c0_eval (u : Scalar m) (g : SO) : c0 u g = u g := by
  rw [c0, component_apply]; rfl

@[simp] theorem c1_eval (i : Tang) (u : Vec m) (g : SO) : c1 i u g = u g i := by
  rw [c1, component_apply]; rfl

@[simp] theorem c2_eval (i j : Tang) (u : TF m) (g : SO) : c2 i j u g = u g i j := by
  rw [c2, component_apply]; rfl

/-! ## The moving frame -/

open Sphere.SO (ang)

abbrev Ix := Fin 4

/-- Index of a screen vector. -/
def eye (i : Tang) : Ix := i.succ.succ

@[elab_as_elim] theorem frame_cases {P : Ix → Prop} (n : P 0) (w : P 1)
    (l : ∀ i, P (eye i)) (a) : P a := ef_cases n w l a

theorem frame_sum {E : Type} [AddCommMonoid E] (f : Ix → E) :
    ∑ a, f a = f 0 + f 1 + ∑ i, f (eye i) := by rw [ef_sum, add_assoc]; rfl

@[simp] theorem eye_eq (i j : Tang) : eye i = eye j ↔ i = j := by simp [eye]

@[simp] theorem eye_ne_zero (i : Tang) : eye i ≠ 0 := Fin.succ_ne_zero _

@[simp] theorem zero_ne_eye (i : Tang) : 0 ≠ eye i := (eye_ne_zero i).symm

@[simp] theorem eye_ne_one (i : Tang) : eye i ≠ 1 := by fin_cases i <;> decide

@[simp] theorem one_ne_eye (i : Tang) : 1 ≠ eye i := (eye_ne_one i).symm

def swap : Equiv.Perm Ix := Equiv.swap 0 1

@[simp] theorem swap_zero : swap 0 = 1 := rfl

@[simp] theorem swap_one : swap 1 = 0 := rfl

@[simp] theorem swap_eye (i : Tang) : swap (eye i) = eye i := by fin_cases i <;> rfl

@[simp] theorem swap_swap (a : Ix) : swap (swap a) = a := by simp [swap]

variable {A : Type}

/-- Build a row in frame order. -/
def row4 (n w : A) (t : Tang → A) : Ix → A := cprepend n w t

@[simp] theorem row4_zero (n w : A) (t : Tang → A) : row4 n w t 0 = n := rfl

@[simp] theorem row4_one (n w : A) (t : Tang → A) : row4 n w t 1 = w := rfl

@[simp] theorem row4_eye (n w : A) (t : Tang → A) (i : Tang) : row4 n w t (eye i) = t i := rfl

/-- Columns are the outgoing null, incoming null, tangent legs. -/
def P (g : SO) : Mat 4 4 :=
  (Matrix.of (row4 (tx 1 (ang g)) (tx (-1/2) ((1/2 : ℝ) • ang g))
    (fun i => tx 0 (cart g i))))ᵀ

def Q (g : SO) : Mat 4 4 :=
  Matrix.of (row4 (tx (1/2) ((1/2 : ℝ) • ang g)) (tx (-1) (ang g))
    (fun i => tx 0 (cart g i)))

variable (g h : SO)

theorem col_P_zero : (P g).col 0 = tx 1 (ang g) := rfl

theorem col_P_one : (P g).col 1 = tx (-1/2) ((1/2 : ℝ) • ang g) := rfl

theorem col_P_eye (i : Tang) : (P g).col (eye i) = tx 0 (cart g i) := rfl

theorem Q_zero : Q g 0 = tx (1/2) ((1/2 : ℝ) • ang g) := rfl

theorem Q_one : Q g 1 = tx (-1) (ang g) := rfl

theorem Q_eye (i : Tang) : Q g (eye i) = tx 0 (cart g i) := rfl

theorem cart_ang (i : Tang) : cart g i ⬝ᵥ ang g = 0 := congrFun (SO.down_ang g) i

theorem cart_mul (i : Tang) : cart (g * h) i = g.1 *ᵥ cart h i := rfl

theorem tx_dot_tx (t u : ℝ) (x y : V 3) :
    tx t x ⬝ᵥ tx u y = t * u + x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_succ (n := 3), tx_zero, tx_succ]

theorem qp_left (k : SO) :
    Q (k * g) * P (k * h) = Q g * P h := by
  ext a b
  change Q _ _ ⬝ᵥ (P _).col _ = Q _ _ ⬝ᵥ (P _).col _
  cases a using frame_cases <;> cases b using frame_cases <;>
    simp only [Q_zero, Q_one, Q_eye, col_P_zero, col_P_one, col_P_eye,
      cart_mul, SO.ang_mul, tx_dot_tx, smul_dotProduct, dotProduct_smul, SO.dot]

theorem qp_rel {g h : SO} (e : ang g = ang h) :
    Q g * P h = angBlock (SO.rel g h) := by
  let M := SO.rel g h
  have ez : angBlock M 0 = pack4 1 0 0 := rfl
  have eo : angBlock M 1 = pack4 0 1 0 := rfl
  have ea (i : Tang) : angBlock M (eye i) = pack4 0 0 (M i) := blocks_succ_succ ..
  have ey a b v j : pack4 a b v (eye j) = v j := rfl
  have s i : ang h ⬝ᵥ cart h i = 0 := (dotProduct_comm ..).trans (cart_ang h i)
  have t i : cart g i ⬝ᵥ ang h = 0 := e ▸ cart_ang g i
  ext a b
  change Q g a ⬝ᵥ (P h).col b = angBlock M a b
  cases a using frame_cases <;> cases b using frame_cases <;>
    simp only [Q_zero, Q_one, Q_eye, col_P_zero, col_P_one, col_P_eye,
      tx_dot_tx, smul_dotProduct, dotProduct_smul, smul_eq_mul, e, SO.dot_ang,
      s, t, ez, eo, ea, ey, pack4_zero, pack4_one, Pi.zero_apply,
      mul_zero, zero_mul, add_zero, zero_add]
  all_goals first | rfl | norm_num

theorem qp : Q g * P g = 1 := by rw [qp_rel rfl, SO.rel_self, angBlock_one]

theorem pq : P g * Q g = 1 := mul_eq_one_comm.mp (qp g)

/-! ### Minkowski contractions -/

def sign (a : Ix) : ℝ := if a.val = 0 then -1 else 1

@[simp] theorem sign_zero : sign 0 = -1 := rfl

@[simp] theorem sign_succ (i : Fin 3) : sign i.succ = 1 := rfl

@[simp] theorem sign_sq (a : Ix) : sign a * sign a = 1 := by
  cases a using Fin.cases <;> simp

theorem sign_Q (a b : Ix) :
    sign b * Q g a b = (P g).col (swap a) b := by
  cases a using frame_cases <;> cases b using Fin.cases <;>
    simp [-Matrix.col_apply, Q_zero, Q_one, Q_eye, col_P_zero, col_P_one, col_P_eye, neg_div]

def nullMat : Mat 4 4 := Matrix.of fun a b => if a = swap b then 1 else 0

theorem q_eta :
    Q g * eta 4 * (Q g)ᵀ = nullMat := by
  ext a b
  rw [Matrix.mul_assoc, mul_apply]
  have e c : (eta 4 * (Q g)ᵀ) c b = P g c (swap b) := by
    rw [eta, diagonal_mul]; exact sign_Q ..
  simp_rw [e]
  rw [← mul_apply, qp, Matrix.one_apply]
  rfl

theorem null_apply (a b) : nullMat a b = if b = swap a then 1 else 0 := by
  have e : a = swap b ↔ b = swap a := ⟨fun h => by rw [h, swap_swap],
    fun h => by rw [h, swap_swap]⟩
  simp only [nullMat, of_apply, e]

theorem q_null :
    (Q g)ᵀ * nullMat * Q g = eta 4 := by
  have e : nullMat * Q g = (P g)ᵀ * eta 4 := by
    ext a b
    rw [mul_apply, eta, mul_diagonal, mul_comm]
    change _ = sign b * (P g).col a b
    simp only [null_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have s := sign_Q g (swap a) b
    rw [swap_swap] at s
    rw [← s, ← mul_assoc, sign_sq, one_mul]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, pq,
    transpose_one, Matrix.one_mul]

/-! ### Movement of Q -/

theorem poly_Q_entry (a b : Ix) : APoly 1 (fun g => Q g a b) := by
  cases a using frame_cases <;> cases b using Fin.cases <;>
    simp only [Q_zero, Q_one, Q_eye, tx_zero, tx_succ, Pi.smul_apply]
  · exact IsPoly.const _
  · exact (IsPoly.rot _ _).const_smul _
  · exact IsPoly.const _
  · exact IsPoly.rot _ _
  · exact IsPoly.const _
  · exact IsPoly.rot _ _

theorem poly_Q : APoly 1 Q := by
  -- Matrix
  exact IsPoly.pi fun a => IsPoly.pi fun b => poly_Q_entry a b

theorem continuous_Q : Continuous Q := poly_Q.continuous rotCoord_continuous

def coord (p : V 4) : V 4 := Q g *ᵥ p

variable (p : V 4)

theorem continuous_coord : Continuous (fun g => coord g p) :=
  continuous_Q.matrix_mulVec continuous_const

private theorem tx_dot (a) (x) : tx a x ⬝ᵥ p = a * p 0 + x ⬝ᵥ sp p :=
  by simpa only [tx_sp] using tx_dot_tx a (p 0) x (sp p)

theorem coord_zero : coord g p 0 = (p 0 + ang g ⬝ᵥ sp p) / 2 := by
  change Q g 0 ⬝ᵥ p = _
  rw [Q_zero, tx_dot, smul_dotProduct, smul_eq_mul]
  ring

theorem coord_one : coord g p 1 = -p 0 + ang g ⬝ᵥ sp p := by
  change Q g 1 ⬝ᵥ p = _
  rw [Q_one, tx_dot, neg_one_mul]

theorem coord_eye (i : Tang) : coord g p (eye i) = cart g i ⬝ᵥ sp p := by
  change Q g (eye i) ⬝ᵥ p = _
  rw [Q_eye, tx_dot, zero_mul, zero_add]

/-- Infinitesimal motion of column coordinates. -/
def tumble {R : Type} [Field R] (i : Tang) (v : Ix → R) : Ix → R :=
  row4 (v (eye i) / 2) (v (eye i))
    (fun j => if i = j then -(v 0 + v 1 / 2) else 0)

theorem deriv_coord (i : Tang) (a : Ix) :
    HasDerivAt (fun t => coord (g * swing i t) p a) (tumble i (coord g p) a) 0 := by
  have dot {x : ℝ → V 3} {x'} (h : HasDerivAt x x' 0) :
      HasDerivAt (fun t => x t ⬝ᵥ sp p) (x' ⬝ᵥ sp p) 0 :=
    HasDerivAt.fun_sum fun b _ => (hasDerivAt_pi.mp h b).mul_const _
  have d := dot (deriv_ang g i)
  cases a using frame_cases <;>
    simp only [tumble, row4_zero, row4_one, row4_eye, coord_zero, coord_one, coord_eye]
  · exact (d.const_add _).div_const _
  · exact d.const_add _
  · rename_i j
    have e := dot (deriv_cart g i j)
    convert e using 1
    split <;> simp [neg_dotProduct]
    ring

/-! ### Two positive quantities -/

def depth (p : V 4) : ℝ := -(p ⬝ᵥ (eta 4 *ᵥ p))

def beam (p : V 4) (g : SO) : ℝ := -coord g p 1

theorem beam_eq : beam p g = p 0 - ang g ⬝ᵥ sp p := by rw [beam, coord_one]; ring

theorem continuous_beam : Continuous (beam p) :=
  ((continuous_apply _).comp (continuous_coord p)).neg

theorem depth_sign : depth p = -∑ a, p a * (sign a * p a) := by
  simp only [depth, eta, dotProduct, mulVec_diagonal]; rfl

theorem depth_eq : depth p = p 0 ^ 2 - rad (sp p) ^ 2 := by
  rw [depth_sign, Fin.sum_univ_succ, rad_sq]
  simp only [sign_zero, sign_succ, one_mul]
  change -(_ + sp p ⬝ᵥ sp p) = _
  ring

theorem coord_depth :
    (∑ i, coord g p (eye i) ^ 2) = 2 * coord g p 0 * beam p g - depth p := by
  have e : -depth p = ∑ a, coord g p a * coord g p (swap a) := by
    rw [depth, neg_neg, ← q_null g, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
    have mul (v : V 4) a : (nullMat *ᵥ v) a = v (swap a) := by
      simp [mulVec, dotProduct, null_apply, ite_mul]
    simp only [dotProduct, mul]; rfl
  simp only [frame_sum, swap_zero, swap_one, swap_eye] at e
  simp only [sq, beam]
  linear_combination -e

theorem island_open : IsOpen island :=
  isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply _)

theorem depth_pos {p} (hp : p ∈ island) : 0 < depth p := by
  rw [depth_eq]
  exact sub_pos.mpr (pow_lt_pow_left₀ hp (rad_nonneg _) (by decide))

theorem beam_pos {p} (hp : p ∈ island) : 0 < beam p g := by
  rw [beam_eq]
  exact sub_pos.mpr ((dotProduct_le ..).trans_lt (by rw [SO.rad_ang, one_mul]; exact hp))

theorem island_smul {p} (hp : p ∈ island) {a : ℝ} (ha : 0 < a) :
    a • p ∈ island := by
  change rad (a • sp p) < a * p 0
  rw [rad_smul, abs_of_pos ha]
  exact mul_lt_mul_of_pos_left hp ha

/-! ## Framed fields -/

abbrev Row (m : ℕ) := Ix → Gas m
abbrev Cloth (m : ℕ) := Ix → Row m

def tap {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X] (i : ι) :
    (ι → X) →L[ℂ] X := .proj i

/-- Cartesian value on second tensor slot. -/
def second (g : SO) (b : Ix) : Row m →L[ℂ] ℂ :=
  ∑ a, (Q g a b : ℂ) • (Angular.eval (b := gasFiber) (m := m) g).comp (tap a)

theorem second_apply (u : Row m) (b : Ix) :
    second g b u = ∑ a, u a g * (Q g a b : ℂ) := by
  rw [second, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem continuous_second (u : Row m) (b : Ix) :
    Continuous (fun g => second g b u) := by
  simp_rw [second_apply]
  exact continuous_finsetSum _ fun a _ =>
    ((u a).poly.continuous rotCoord_continuous).mul ((poly_Q_entry _ _).ofReal.continuous
      rotCoord_continuous)

/-- Horizontal derivative corrected for motion of the second basis. -/
def horiz (i : Tang) : Row m →L[ℂ] Row m :=
  ContinuousLinearMap.pi fun a =>
    (delta i).comp (tap a) + row4 (-tap (eye i))
      ((-1/2 : ℂ) • tap (eye i))
      (fun j => if i = j then ((1/2 : ℂ) • tap 0 + tap 1) else 0) a

theorem horiz_zero (i : Tang) (u : Row m) :
    horiz i u 0 = delta i (u 0) + -u (eye i) := rfl

theorem horiz_one (i : Tang) (u : Row m) :
    horiz i u 1 = delta i (u 1) + (-1/2 : ℂ) • u (eye i) := rfl

theorem horiz_eye (i j : Tang) (u : Row m) :
    horiz i u (eye j) = delta i (u (eye j)) +
      if i = j then ((1/2 : ℂ) • u 0 + u 1) else 0 := by
  rw [horiz, ContinuousLinearMap.pi_apply, row4_eye]
  split <;> rfl

theorem gas_ite (R : Prop) [Decidable R] (x y : Gas m) (g : SO) :
    Angular.val (if R then x else y) g = if R then x g else y g := by split <;> rfl

theorem deriv_second (i : Tang) (u : Row m) (b : Ix) :
    HasDerivAt (fun t => second (g * swing i t) b u) (second g b (horiz i u)) 0 := by
  have d a : HasDerivAt (fun t => (Q (g * swing i t) a b : ℂ))
      (tumble i (fun l => Q g l b) a : ℝ) 0 := by
    have e := deriv_coord g (Pi.single b 1) i a
    simp only [coord, mulVec_single_one] at e
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 e
  simp only [second_apply]
  convert! HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (deriv_delta i (u a) g).mul (d a)) using 1
  simp only [swing_zero, mul_one, frame_sum, tumble, row4_zero, row4_one, row4_eye,
    horiz_zero, horiz_one, horiz_eye,
    Angular.add_apply, Angular.neg_apply, Angular.smul_apply, Finset.sum_add_distrib, add_mul]

  simp only [gas_ite, ite_mul, apply_ite, Angular.zero_apply, zero_mul, Complex.ofReal_zero,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Angular.add_apply, Angular.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-! ## Pullback and trace reversal -/

abbrev M4 := CMat 4 4

def pullC (A : Mat 4 4) : M4 →L[ℂ] M4 :=
  let T := complexMat A
  LinearMap.toContinuousLinearMap
    { toFun := fun H => Tᵀ * H * T
      map_add' := by intros; rw [mul_add, add_mul]
      map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc]; rfl }

theorem pullC_apply (A : Mat 4 4) (H : M4) :
    pullC A H = (complexMat A)ᵀ * H * complexMat A := rfl

theorem pullC_symm (A : Mat 4 4) {H : M4} (h : H.IsSymm) : (pullC A H).IsSymm := by
  rw [pullC_apply, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, h,
    Matrix.mul_assoc]

theorem pullC_pullC (A B : Mat 4 4) (H : M4) : pullC A (pullC B H) = pullC (B * A) H := by
  simp only [pullC_apply, complexMat_mul, transpose_mul, Matrix.mul_assoc]

theorem pullC_one (H : M4) : pullC 1 H = H := by
  simp [pullC_apply, complexMat_one]

theorem realMat_pullC (A : Mat 4 4) (H : M4) (i : Fin 2) :
    realMat i (pullC A H) = pull (realMat i H) A := by
  rw [pullC_apply, realMat_mul_right, ← complexMat_transpose, realMat_mul_left]
  rfl

/-- Trace reversal (for the self-inverse metrics here). -/
def mirror (A : Mat 4 4) : M4 →L[ℂ] M4 :=
  let T := complexMat A
  LinearMap.toContinuousLinearMap
    { toFun := fun H => H - ((T * H).trace / 2) • T
      map_add' := by intros; rw [mul_add, trace_add, add_div, add_smul, sub_add_sub_comm]
      map_smul' := by
        intros; rw [mul_smul_comm, trace_smul, smul_div_assoc, smul_assoc, ← smul_sub]; rfl }

theorem mirror_apply (A : Mat 4 4) (H : M4) :
    mirror A H = H - ((complexMat A * H).trace / 2) • complexMat A := rfl

theorem emirror_symm {H : M4} (h : H.IsSymm) : (mirror (eta 4) H).IsSymm := by
  have e : (complexMat (eta 4)).IsSymm := by
    rw [Matrix.IsSymm, ← complexMat_transpose, eta, diagonal_transpose]
  exact h.sub (e.smul _)

theorem mirror_q (H : M4) :
    mirror (eta 4) (pullC (Q g) H) = pullC (Q g) (mirror nullMat H) := by
  have tr : (complexMat (eta 4) * pullC (Q g) H).trace = (complexMat nullMat * H).trace := by
    rw [pullC_apply, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc _ _ H,
      ← complexMat_transpose, ← complexMat_mul, ← complexMat_mul, q_eta]
  rw [mirror_apply, tr, mirror_apply, map_sub, map_smul, pullC_apply _ (complexMat _),
    ← complexMat_transpose, ← complexMat_mul, ← complexMat_mul, q_null]

theorem trace_null (H : M4) :
    (complexMat nullMat * H).trace = ∑ a, H (swap a) a := by
  simp [trace, mul_apply, null_apply, apply_ite Complex.ofReal, ite_mul]

theorem mirror_null (H : M4) (a b) :
    mirror nullMat H a b =
      H a b - if b = swap a then (∑ c, H (swap c) c) / 2 else 0 := by
  simp [mirror_apply, trace_null, null_apply, apply_ite Complex.ofReal, mul_ite]

theorem trace_eta (H : M4) :
    (complexMat (eta 4) * H).trace = ∑ a, (sign a : ℂ) * H a a := by
  change (complexMat (diagonal sign) * H).trace = _
  simp [trace, mul_apply, diagonal_apply, apply_ite Complex.ofReal, ite_mul]

def read (g : SO) : Cloth m →L[ℂ] M4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => Matrix.of fun a b => B a b g
      map_add' := fun _ _ => Matrix.ext fun _ _ => Angular.add_apply ..
      map_smul' := fun _ _ => Matrix.ext fun _ _ => Angular.smul_apply .. }

theorem read_apply (B : Cloth m) (a b) : read g B a b = B a b g := rfl

def raw (g : SO) : Cloth m →L[ℂ] M4 := (pullC (Q g)).comp (read g)

/-- The Cartesian amplitude (without trace reversal; `raw` is the reverse). -/
def dress (g : SO) : Cloth m →L[ℂ] M4 := (mirror (eta 4)).comp (raw g)

def Symmetric (B : Cloth m) : Prop := ∀ g, (read g B).IsSymm

theorem raw_symm {B : Cloth m} (h : Symmetric B) : (raw g B).IsSymm :=
  pullC_symm _ (h _)

theorem dress_symm {B : Cloth m} (h : Symmetric B) : (dress g B).IsSymm :=
  emirror_symm (raw_symm g h)

variable (B : Cloth m)

theorem dress_eq : dress g B = pullC (Q g) (mirror nullMat (read g B)) := mirror_q ..

theorem raw_apply (a b) : raw g B a b = ∑ j, (Q g j a : ℂ) * second g b (B j) := by
  change pullC _ (read _ B) a b = _
  rw [pullC_apply, Matrix.mul_assoc, mul_apply]
  simp_rw [second_apply]
  rfl

theorem poly_read : APoly m (fun g => read g B) :=
  IsPoly.pi fun a => IsPoly.pi fun b => (B a b).poly

theorem poly_raw : APoly (1+m+1) (fun g => raw g B) := by
  have q : APoly 1 (fun g => complexMat (Q g)) :=
    IsPoly.pi fun _ => IsPoly.pi fun _ => (poly_Q_entry ..).ofReal
  have t : APoly 1 (fun g => (complexMat (Q g))ᵀ) :=
    IsPoly.pi fun _ => IsPoly.pi fun _ => (poly_Q_entry ..).ofReal
  exact (t.bilinear (poly_read B) (LinearMap.mul ..)).bilinear q (LinearMap.mul ..)

theorem poly_dress : APoly (1+m+1) (fun g => dress g B) :=
  (poly_raw B).map ((mirror _).restrictScalars ℝ).toLinearMap

theorem continuous_dress : Continuous (fun g => dress g B) :=
  (poly_dress B).continuous rotCoord_continuous

end

/-!
## The transverse extension

We use a Poisson integral for homogeneous waves to set *arbitrary*
metric data on vectors tangent to the null cone. To make a Lorenz-gauge
solution we choose the **rest** of the cone data suitably (non-geometric:
frame-dependent choices allowed). All complex angular components are taken
relative to the moving null basis, making polynomial truncation transparent.

In this part `s` denotes the complex number "homogeneity degree plus one".
A cone datum is written `B`, a `Cloth`; the input into the metric Poisson
integral is built by trace-reversing B and passing to Cartesian components
(`dress`). To get Lorenz gauge, we want `flux s B = 0`. This formula is
motivated by a divergence calculation and integration by parts (next file).

Extension measured against a particular set of four free functions y (a
`Row`) yields a *triangular* correction formula for the flux. To keep all
families entire, we clear denominators as we go; this amounts to multiplying
all data by an overall scalar nonzero on our closed half-plane.
-/

section

open Filter Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo Aligned
sb_fix_matrix

variable {m : ℕ}

def lap : Row m →L[ℂ] Row m :=
  ∑ i, (horiz i).comp (horiz i)

def divang : Cloth m →L[ℂ] Row m :=
  ∑ i, (horiz i).comp (tap (eye i))

theorem lap_apply (v : Row m) : lap v = ∑ i, horiz i (horiz i v) := by
  rw [lap, _root_.sum_apply]
  rfl

theorem divang_apply (B : Cloth m) : divang B = ∑ i, horiz i (B (eye i)) := by
  rw [divang, _root_.sum_apply]
  rfl

/-- Divergence defect in cone data. Its vanishing says
`lap V − s V = 2 s (divang B + s (B 1))`, where V is `B 0`. -/
def flux (s : ℂ) : Cloth m →L[ℂ] Row m :=
  (2*s) • (divang + s • tap 1) - (lap.comp (tap 0) - s • tap 0)

theorem flux_apply (s : ℂ) (B : Cloth m) :
    flux s B = (2*s) • (divang B + s • B 1) - (lap (B 0) - s • B 0) := rfl

/-- Desired tangential data (in EF units at the cone-section t=r=1/2), and
four transverse functions. -/
abbrev Kit (m : ℕ) := Polar m × Row m

open ContinuousLinearMap (fst snd)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def row4L (x y : E →L[ℂ] F) (a : Tang → E →L[ℂ] F) : E →L[ℂ] (Ix → F) :=
  ContinuousLinearMap.pi (row4 x y a)

theorem row4L_apply (x y : E →L[ℂ] F) (a : Tang → E →L[ℂ] F) (e) :
    row4L x y a e = row4 (x e) (y e) (fun i => a i e) := by
  funext l
  cases l using frame_cases <;> rfl

end

/-- Build data from a kit. On the cone at t=r=1/2 a normalized EF frame has
time leg the negative of our first null leg, hence `Z` entering with reversed
sign. In the trace reverse (which we store), the angular trace data ride in
the cross-null component. -/
def knit : Kit m →L[ℂ] Cloth m :=
  let u : Kit m →L[ℂ] Polar m := fst ..
  let d : Kit m →L[ℂ] Data m := (fst ..).comp u
  let v := (snd ..).comp d
  let a := (2:ℂ) • c0.comp ((fst ..).comp v)
  let b := (-2:ℂ) • c0.comp ((fst ..).comp d)
  let z i := - (c1 i).comp ((snd ..).comp v)
  let y l : Kit m →L[ℂ] Gas m := (tap l).comp (snd ..)
  let t i j := (c2 i j).comp ((snd ..).comp u) + (if i = j then 1 else 0 : ℂ) • y 0
  row4L (row4L a b z) (row4L b (y 1) (fun i => y (eye i)))
    (fun i => row4L (z i) (y (eye i)) (t i))

theorem knit_apply (k : Kit m) :
    let a := (2:ℂ) • c0 k.1.1.2.1
    let b := (-2:ℂ) • c0 k.1.1.1
    let z i := -c1 i k.1.1.2.2
    let t i j := c2 i j k.1.2 + (if i = j then 1 else 0 : ℂ) • k.2 0
    knit k = row4 (row4 a b z) (row4 b (k.2 1) (fun i => k.2 (eye i)))
      (fun i => row4 (z i) (k.2 (eye i)) (t i)) := by
  simp only [knit, row4L_apply]
  rfl

theorem knit_symm_row (k : Kit m) (l a : Ix) : knit k l a = knit k a l := by
  rw [knit_apply]
  cases l using frame_cases <;> cases a using frame_cases
    <;> simp only [row4_zero, row4_one, row4_eye]
  rename_i i j
  simp only [eq_comm (a := i), add_left_inj]
  exact Angular.ext _ _ fun g => by rw [c2_eval, c2_eval, (k.1.2.symm g).apply]

theorem knit_symm (k : Kit m) : Symmetric (knit k) :=
  fun g => Matrix.IsSymm.ext fun a b => by rw [read_apply, read_apply, knit_symm_row]

theorem knit_a_trace (k : Kit m) :
    ∑ i, knit k (eye i) (eye i) = k.2 0 + k.2 0 := by
  simp only [knit_apply, row4_eye, ite_true, one_smul, Fin.sum_univ_two]
  rw [add_add_add_comm]
  suffices c2 0 0 k.1.2 + c2 1 1 k.1.2 = 0 by rw [this, zero_add]
  exact Angular.ext _ _ fun g => by simpa [Matrix.trace_fin_two] using k.1.2.trace g

/-- Four components tangent to the null cone: half angular trace, double
null component, null-angular components, trace-free angular part. -/
def tangent (g : SO) (u : Polar m) : PointRow × CMat 2 2 :=
  ((2 * u.1.1 g, 2 * u.1.2.1 g, - u.1.2.2 g), u.2 g)

theorem knit_tangent (k : Kit m) (g : SO) :
    (slots (mirror nullMat (read g (knit k)))).2 = tangent g k.1 := by
  let H := mirror nullMat (read g (knit k))
  let f := k.1.1.1 g
  have tr : (∑ a, read g (knit k) (swap a) a) = -2*f + -2*f + (k.2 0 g + k.2 0 g) := by
    rw [frame_sum]
    simp only [swap_zero, swap_one, swap_eye, read_apply]
    have e : (∑ i, knit k (eye i) (eye i) g) = k.2 0 g + k.2 0 g := by
      simpa only [map_add, map_sum] using! congrArg (Angular.eval g) (knit_a_trace k)
    rw [e]
    simp only [knit_apply, row4_zero, row4_one, Angular.smul_apply, c0_eval]
    rfl
  have s : sliceA H = k.1.2 g + (2 * f) • 1 := by
    apply Matrix.ext
    intro i j
    change mirror _ _ (eye i) (eye j) = _
    rw [mirror_null, tr, read_apply, knit_apply]
    simp only [swap_eye, eye_eq, row4_eye, Angular.add_apply, Angular.smul_apply, smul_eq_mul,
      c2_eval, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm (a := i)]
    split <;> ring

  have t : (sliceA H).trace / 2 = 2 * f := by
    rw [s, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, k.1.2.trace, zero_add,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring
  change (slots H).2 = _
  rw [slots_alt, t, s, add_sub_cancel_right]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · change mirror _ _ 0 0 = 2 * _
    rw [mirror_null, swap_zero, ite_eq_right (by decide), sub_zero, read_apply, knit_apply]
    simp only [row4_zero, Angular.smul_apply, c0_eval, smul_eq_mul]
  · funext i
    change mirror _ _ 0 (eye i) = - _
    rw [mirror_null, swap_zero, ite_eq_right (eye_ne_one _), sub_zero, read_apply, knit_apply]
    simp only [row4_zero, row4_eye, Angular.neg_apply, c1_eval]

theorem dress_tangent (k : Kit m) {g h : SO} (e : SO.ang g = SO.ang h) :
    (slots (pullC (P h) (dress g (knit k)))).2 = tangent h k.1 := by
  rw [dress_eq, pullC_pullC, qp_rel e, pullC_apply]
  change (slots ((rel4 g h).transpose * _ * rel4 g h)).2 = _
  rw [slots_frame e]
  simp only [slotsFrame, knit_tangent, tangent, rowFrame]
  rw [Matrix.mulVec_neg, k.1.2.frame e, k.1.1.1.frame e, k.1.1.2.1.frame e, k.1.1.2.2.frame e]

def error (s : ℂ) : Kit m →L[ℂ] Row m := (flux s).comp knit

/-! ## Triangular correction -/

theorem pure_row0 (k : Kit m) (h : k.1.1 = 0) : knit k 0 = 0 := by
  funext a
  cases a using frame_cases <;> simp [knit_apply, h]

variable (s : ℂ)

theorem pure_error (k : Kit m) (h : k.1.1 = 0) :
    error s k = (2*s) • (divang (knit k) + s • knit k 1) := by
  change flux s (knit k) = _
  rw [flux_apply, pure_row0 k h, map_zero, smul_zero, sub_zero, sub_zero]

theorem pure_zero (k : Kit m) (h : k.1.1 = 0) :
    error s k 0 = (2*s * -2) • k.2 0 := by
  have bz a : knit k a 0 = 0 := by rw [knit_symm_row, pure_row0 k h]; rfl
  simp only [pure_error s k h, divang_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
    horiz_zero, bz, map_zero, zero_add, smul_zero, add_zero, Finset.sum_neg_distrib, knit_a_trace]
  module

theorem pure_eye (y : Row m) (h : y 0 = 0) (j : Tang) :
    error s (0, y) (eye j) = (2*s * (s+1)) • y (eye j) := by
  rw [pure_error _ _ rfl]
  simp only [divang_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, horiz_eye]
  simp [knit_apply, h]
  module

theorem pure_one (y : Row m) (h : y 0 = 0) (h' : ∀ i, y (eye i) = 0) :
    error s (0, y) 1 = (2*s * s) • y 1 := by
  rw [pure_error _ _ rfl]
  simp only [divang_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, horiz_one]
  simp [knit_apply, h, h', mul_smul]

def mend (s t : ℂ) : Kit m →L[ℂ] Kit m :=
  t • ContinuousLinearMap.id ℂ _ - (ContinuousLinearMap.inr ..).comp (error s)

theorem mend_fst (t) (k : Kit m) : (mend s t k).1 = t • k.1 :=
  sub_zero _

theorem mend_error (t) (k : Kit m) :
    error s (mend s t k) = t • error s k - error s (0, error s k) := by
  simp [mend]

def factor (s : ℂ) := (2*s*s) * ((2*s*(s+1)) * (2*s*(-2)))

/-- Extension algorithm in three triangular steps. -/
@[no_expose] def weave (s : ℂ) : Polar m →L[ℂ] Kit m :=
  (mend s (2*s*s)).comp ((mend s (2*s*(s+1))).comp
    ((mend s (2*s*(-2))).comp (ContinuousLinearMap.inl ..)))

theorem weave_fst (u : Polar m) : (weave s u).1 = factor s • u := by
  simp only [weave, ContinuousLinearMap.comp_apply, mend_fst, factor, smul_smul]
  rfl

theorem weave_error (u : Polar m) : error s (weave s u) = 0 := by
  simp only [weave, ContinuousLinearMap.comp_apply]
  generalize (ContinuousLinearMap.inl ℂ (Polar m) (Row m)) u = k
  have zz (t : ℂ) (k : Kit m) :
      error s (mend s t k) 0 = t • error s k 0 - (2*s*(-2)) • error s k 0 := by
    rw [mend_error, Pi.sub_apply, pure_zero _ _ rfl]
    rfl
  have hb : error s (mend s (2*s*(-2)) k) 0 = 0 := by rw [zz, sub_self]
  generalize mend s (2*s*(-2)) k = b at hb ⊢
  have hc : error s (mend s (2*s*(s+1)) b) 0 = 0 := by
    rw [zz, hb, smul_zero, smul_zero, sub_self]
  have hce i : error s (mend s (2*s*(s+1)) b) (eye i) = 0 := by
    rw [mend_error, Pi.sub_apply, Pi.smul_apply, pure_eye _ _ hb, sub_self]
  generalize mend s (2*s*(s+1)) b = c at hc hce ⊢
  funext a
  rw [Pi.zero_apply]
  cases a using frame_cases with
  | n => rw [zz, hc, smul_zero, smul_zero, sub_self]
  | w => rw [mend_error, Pi.sub_apply, Pi.smul_apply, pure_one _ _ hc hce, sub_self]
  | l i =>
    rw [mend_error, Pi.sub_apply, Pi.smul_apply, pure_eye _ _ hc, hce, smul_zero, smul_zero,
      sub_self]

theorem weave_diff : Differentiable ℂ (weave (m := m)) := by
  have f : Differentiable ℂ (flux (m := m)) := by
    unfold flux; fun_prop
  have e : Differentiable ℂ (error (m := m)) :=
    f.clm_comp (differentiable_const _)
  have h {t : ℂ → ℂ} (ht : Differentiable ℂ t) :
      Differentiable ℂ (fun z => mend (m := m) z (t z)) := by
    unfold mend
    exact (ht.smul (differentiable_const _)).sub ((differentiable_const _).clm_comp e)
  unfold weave
  exact (h (by fun_prop)).clm_comp ((h (by fun_prop)).clm_comp
    ((h (by fun_prop)).clm_comp (differentiable_const _)))

theorem factor_ge {s : ℂ} (hs : 1 ≤ s.re) : 1 ≤ ‖factor s‖ := by
  have a := hs.trans (Complex.re_le_norm _)
  have b : 1 ≤ ‖s + 1‖ :=
    (show 1 ≤ (s+1).re by simp; linarith only [hs]).trans (Complex.re_le_norm _)
  simp only [factor, norm_mul, norm_neg, Complex.norm_ofNat]
  repeat' first | exact a | exact b | apply one_le_mul_of_one_le_of_one_le | norm_num

/-- High-frequency limit on the pure-spin columns (no scalar/covector cone
data). Once we have normalized so *all* extension coefficients converge,
the transverse ones have to tend to zero. -/
theorem high_kit {k : ℕ → Kit m} {v : Kit m} {s : ℕ → ℂ}
    (hs : ∀ n, s n ≠ 0) (hs' : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0))
    (h : ∀ n, (k n).1.1 = 0) (he : ∀ n, error (s n) (k n) = 0)
    (hk : Tendsto k atTop (𝓝 v)) : v.2 = 0 := by
  have y n : (k n).2 0 = 0 := by
    have e := pure_zero (s n) (k n) (h n)
    rw [he, Pi.zero_apply] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by simp [hs])
  have y0 : v.2 0 = 0 :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hk.snd_nhds 0)
      (tendsto_const_nhds.congr (fun n => (y n).symm))
  have c n :
      (s n)⁻¹ • divang (knit (k n)) + knit (k n) 1 = 0 := by
    have e := he n
    rw [pure_error _ _ (h n), smul_eq_zero] at e
    have e := e.resolve_left (by simp [hs])
    apply_fun ((s n)⁻¹ • ·) at e
    rwa [smul_add, inv_smul_smul₀ (hs n), smul_zero] at e
  have ht := knit.continuous.continuousAt.tendsto.comp hk
  have z := tendsto_nhds_unique ((hs'.smul (divang.continuous.continuousAt.tendsto.comp ht)).add
    (tendsto_pi_nhds.mp ht 1)) (tendsto_const_nhds.congr fun n => (c n).symm)
  rw [zero_smul, zero_add, knit_apply, row4_one] at z
  funext a
  cases a using frame_cases with
  | n => exact y0
  | w => exact congrFun z 1
  | l i => exact congrFun z (eye i)

end

open Filter Matrix Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo
sb_fix_matrix

/-! ## Minkowski panel geometry -/

def spanX (y : ℝ) := -2/y

def changeEF (y : ℝ) : Mat 4 4 :=
  blocks (y/2) 0 (-y-2) (spanX y) 1

open Sphere.SO (ang up)

theorem P_pack (g : SO) (s y) (w) :
    P g *ᵥ pack4 s y w =
      tx (s - y/2) ((s+y/2) • ang g + up g *ᵥ w) := by
  funext a
  change ∑ j, (P g).col j a * pack4 s y w j = _
  rw [frame_sum, col_P_zero, col_P_one, pack4_zero, pack4_one]
  have e i : pack4 s y w (eye i) = w i := rfl
  cases a using Fin.cases
  · simp only [tx_zero, col_P_eye, zero_mul, Finset.sum_const_zero]; ring
  · rename_i i
    simp only [col_P_eye, e, tx_succ, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    change _ + (up g *ᵥ w) i = _
    ring

theorem garden_smooth (s y : ℝ) (hy : y ≠ 0) (n : V 3) :
    ContDiffAt ℝ ∞ (Function.uncurry garden.point) ((s,y),n) := by
  refine contDiffAt_pi.mpr fun a => ?_
  cases a using Fin.cases <;>
    simp only [Function.uncurry, garden, tx_zero, tx_succ, Pi.smul_apply, smul_eq_mul] <;>
      fun_prop (disch := simp [hy])

private theorem on_line {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Z} {p v : X} {q : Z}
    (hd : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun t : ℝ => f (p + t • v)) q 0) :
    fderiv ℝ f p v = q := by
  have d : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have e : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  exact (e.comp_hasDerivAt _ d).unique h

private theorem deriv_time (s v y b : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => Real.exp (-(s+t*v)) * (1+1/(y+t*b)))
      (Real.exp (-s)/(-y) * ((y+1)*v + b/y)) 0 := by
  have d (a c : ℝ) : HasDerivAt (fun t => a+t*c) c 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' 0).mul_const c).const_add a
  convert! (d s v).neg.exp.mul
    (((hasDerivAt_const _ (1:ℝ)).div (d y b) (by simpa)).const_add 1) using 1
  simp only [Pi.neg_apply, Pi.div_apply, zero_mul, add_zero]
  field_simp
  ring

private theorem deriv_space (s v y b n u : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => Real.exp (-(s+t*v))/(-(y+t*b)) * (n+t*u))
      (Real.exp (-s)/(-y) * ((-v - b/y) * n + u)) 0 := by
  have d (a c : ℝ) : HasDerivAt (fun t => a+t*c) c 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' 0).mul_const c).const_add a
  convert! ((d s v).neg.exp.div (d y b).neg (by simpa)).mul (d n u) using 1
  simp only [Pi.neg_apply, Pi.div_apply, zero_mul, add_zero]
  field_simp
  ring

theorem garden_frame (s y : ℝ) (hy : y ≠ 0) (g : SO) :
    garden.frame (s,y) g = (Real.exp (-s)/(-y)) • (P g * changeEF y) := by
  have d := (garden_smooth s y hy (ang g)).differentiableAt (by simp)
  apply ext_mulVec_pack4
  intro v b w
  rw [Panel.frame_mulVec d, smul_mulVec, ← mulVec_mulVec, changeEF, blocks_mulVec,
    one_mulVec, P_pack, spanX, zero_mul, add_zero]
  apply on_line d
  refine hasDerivAt_pi.mpr fun a => ?_
  cases a using Fin.cases with
  | zero =>
    rw [show y/2*v - ((-y-2)*v + -2/y*b)/2 = (y+1)*v + b/y from by ring]
    exact deriv_time s v y b hy
  | succ i =>
    rw [show y/2*v + ((-y-2)*v + -2/y*b)/2 = -v - b/y from by ring]
    exact deriv_space s v y b (ang g i) ((up g *ᵥ w) i) hy

theorem null_blocks : nullMat = blocks 0 1 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem P_eta (g : SO) : pull (eta 4) (P g) = nullMat := by
  rw [← show pull nullMat (Q g) = _ from q_null g, ← pull_mul, qp, pull_one]

theorem ef_null (y : ℝ) (hy : y ≠ 0) : pull nullMat (changeEF y) = baseMat (qFlat y) := by
  rw [null_blocks, changeEF, spanX, pull, transpose_blocks, blocks_mul, blocks_mul,
    transpose_one, Matrix.one_mul, Matrix.one_mul, baseMat, qFlat]
  congr 1 <;> field_simp <;> ring

theorem garden_read (s y : ℝ) (hy : y ≠ 0) (g : SO) :
    garden.read (fun _ => eta 4) (s,y) g = (Real.exp (-s)/(-y))^2 • baseMat (qFlat y) := by
  rw [Panel.read, garden_frame s y hy, pull_smul, pull_mul, P_eta, ef_null y hy]

theorem garden_regular (s y : ℝ) (hy : y ≠ 0) (g : SO) :
    garden.RegularAt ∞ (s,y) g := by
  refine ⟨garden_smooth s y hy _, fun h => ?_⟩
  have d := congrArg Matrix.det (garden_read s y hy g)
  rw [Panel.read, det_pull, h, zero_pow (by decide), zero_mul, det_smul] at d
  exact (mul_ne_zero (by simp [hy, Real.exp_ne_zero]) (det_baseMat_ne _)) d.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
