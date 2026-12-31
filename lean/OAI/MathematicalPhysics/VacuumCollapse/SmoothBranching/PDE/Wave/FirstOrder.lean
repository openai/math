module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.ReductionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.GalerkinAPI
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Symmetric first-order reduction

We prove the interface of `ReductionAPI`; see there for what it achieves.
This is an ingredient of the quasilinear wave wellposedness technology.
The reduction is elementary but we explain it since the choice of variables
affects data norms throughout that theory.

* Choose a frame of differential operators Tⱼ (linear combinations of the
  partial derivatives). Index 0 is the distinguished time index, i = 1,2,3
  are spatial indices. We arrange that Tᵢ is purely spatial, and
  T₀ = ∂₀ + spatial. Here is how the frame depends on the parameter p
  and displacement u: write G = g(p,u)⁻¹ and c = 1 / G₀₀. Then
  `c G = T₀⊗T₀ − ∑ᵢ Tᵢ⊗Tᵢ`. This is possible smoothly by Cholesky since
  the time slices are spacelike.
* Introduce the frame components of the gradient, wⱼ = Tⱼ u. Going between
  coordinate and frame components is called encoding/decoding. Use the system:

      T₀ u = w₀
      T₀ w₀ − ∑ᵢ Tᵢ wᵢ − low = c (F + r)
      T₀ wᵢ − Tᵢ w₀ − low = 0.

  Here F is the wave RHS (written using decoded components), r a desired
  residual. "low" means the terms arising if one substitutes wⱼ = Tⱼ u
  and hits a T-coefficient with a derivative. So the last line comes from
  symmetry of the Hessian; the preceding line from the target PDE. All
  low terms are computed using decoded gradient and the gradient of p.
  In short if wⱼ = Tⱼ u, the residual of this system is a lift of the
  wave residual error; see lemma `resid`.
* The system has symmetric principal coefficient matrices as is visually
  evident above. We implement the principal part as the constant operator
  "flux" applied to the frame derivatives of (u,w).
* Conversely if the system holds with spatially compatible decoded initial
  data, then wⱼ = Tⱼ u and hence u solves the wave PDE. Indeed, comparing
  the last equation with what it would be with the "correct" w-vector,
  we get (schematically, since w₀ is already correct)
  T₀ (wᵢ − Tᵢ u) = low − low(correct). Now use transport uniqueness
  with locally Lipschitz RHS and zero initial discrepancy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.FirstOrder

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Wave P E)

/-! ### A frame for the principal symbol -/

def G (z : P × E) := (W.g z)⁻¹

-- Normalize the wave equation to leading coefficient 1.

def c (z : P × E) := (G W z 0 0)⁻¹

-- Spatial coefficients.

def b (z : P × E) (i : Fin 3) := c W z * G W z 0 i.succ

def q (z : P × E) : Mat 3 3 :=
  Matrix.of fun i j => b W z i * b W z j - c W z * G W z i.succ j.succ

/-- Frame of row vectors T₀ = (1,b), Tᵢ = (0,σᵢ). -/
def T (z : P × E) : Mat 4 4 :=
  Matrix.of (Fin.cons (Fin.cons 1 (b W z)) fun i => Fin.cons 0 (cholesky (q W z) i))

lemma T₀ (z : P × E) : T W z 0 0 = 1 := rfl

lemma Tᵢ (z : P × E) (i : Fin 3) : T W z i.succ 0 = 0 := by simp [T]

variable {z : P × E}

lemma G₀₀ (hz : z ∈ W.dom) : G W z 0 0 ≠ 0 := (W.sliced z hz).inv_neg.ne

lemma q_posDef (hz : z ∈ W.dom) : (q W z).PosDef := by
  have h := W.sliced z hz
  have hpos : (sliceMetric (W.g z)).PosDef := h.sliceMetric_posDef
  have hq : q W z = (-c W z) • (sliceMetric (W.g z))⁻¹ := by
    ext i j
    have hschur : (sliceMetric (W.g z))⁻¹ i j =
      G W z i.succ j.succ - G W z 0 i.succ * G W z 0 j.succ / G W z 0 0 :=
      h.inv_sliceMetric_apply i j
    simp only [q, Matrix.of_apply, b, Matrix.smul_apply, smul_eq_mul, hschur, c]
    ring
  rw [hq]
  exact hpos.inv.smul (neg_pos.mpr (inv_neg''.mpr h.inv_neg))

lemma T_det (hz : z ∈ W.dom) : (T W z).det ≠ 0 := by
  have : (T W z).submatrix Fin.succ Fin.succ = cholesky (q W z) := by
    ext i j
    simp [T]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simpa [T₀, Tᵢ, this] using (isUnit_det_cholesky (q_posDef W hz)).ne_zero

lemma T_gram (hz : z ∈ W.dom) (a b' : Fin 4) :
    T W z 0 a * T W z 0 b' - ∑ i : Fin 3, T W z i.succ a * T W z i.succ b' =
      c W z * G W z a b' := by
  have hs : (G W z).IsSymm := (W.sliced z hz).isSymm.inv
  cases a using Fin.cases with
  | zero =>
    simp only [T₀, Tᵢ, one_mul, zero_mul, Finset.sum_const_zero, sub_zero]
    cases b' using Fin.cases <;> simp [T, b, c, G₀₀ W hz]
  | succ i =>
    cases b' using Fin.cases with
    | zero =>
      rw [hs.apply 0]
      simp [T, b]
    | succ j =>
      have h := congrFun (congrFun (cholesky_spec (q_posDef W hz)) i) j
      rw [Matrix.mul_apply] at h
      simp only [Matrix.transpose_apply] at h
      simp [T, h]
      exact sub_sub_cancel _ _

lemma cd_G (hz : z ∈ W.dom) (i j) : ContDiffAt ℝ ∞ (fun y => G W y i j) z := by
  have hg := W.smooth_g.contDiffAt (W.open_dom.mem_nhds hz)
  exact (hg.matrix_inv (W.sliced z hz).det_ne).matrix_elem i j

lemma cd_c (hz : z ∈ W.dom) : ContDiffAt ℝ ∞ (c W) z :=
  (cd_G W hz 0 0).inv (G₀₀ W hz)

lemma cd_T (hz : z ∈ W.dom) : ContDiffAt ℝ ∞ (T W) z := by
  have hb (i) : ContDiffAt ℝ ∞ (fun y => b W y i) z :=
    (cd_c W hz).mul (cd_G W hz 0 i.succ)
  have hq : ContDiffAt ℝ ∞ (q W) z := contDiffAt_matrix.mpr fun i j =>
    ((hb i).mul (hb j)).sub ((cd_c W hz).mul (cd_G W hz i.succ j.succ))
  have hσ := (contDiffAt_cholesky (q_posDef W hz)).comp z hq
  refine contDiffAt_matrix.mpr fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [T, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  · exact contDiffAt_const
  · exact hb _
  · exact contDiffAt_const
  · exact contDiffAt_matrix.mp hσ _ _

/-! ### Encoding of derivative data -/

def act (M : Mat 4 4) (Z : Fin 4 → E) (i : Fin 4) : E :=
  ∑ a, M i a • Z a

open scoped Matrix.Module in
lemma act_inv {M N : Mat 4 4} (h : M * N = 1) (Z : Fin 4 → E) : act M (act N Z) = Z := by
  change M • N • Z = Z
  rw [← mul_smul, h, one_smul]

lemma cd_act {m : P → Mat 4 4} {u : P → Fin 4 → E} {x : P} {k : ℕ∞ω}
    (hm : ContDiffAt ℝ k m x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => act (m y) (u y)) x :=
  contDiffAt_pi.mpr fun i => ContDiffAt.sum fun a _ =>
    (contDiffAt_matrix.mp hm i a).smul (contDiffAt_pi.mp hu a)

def enc (X : (P × E) × (Fin 4 → E)) := act (T W X.1) X.2

def dec (X : (P × E) × (Fin 4 → E)) := act (T W X.1)⁻¹ X.2

lemma dec_enc (hz : z ∈ W.dom) (d) : dec W (z, enc W (z, d)) = d :=
  act_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (T_det W hz))) d

lemma enc_dec (hz : z ∈ W.dom) (w) : enc W (z, dec W (z, w)) = w :=
  act_inv (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (T_det W hz))) w

lemma cd_enc {X} (hx : X.1 ∈ W.dom) : ContDiffAt ℝ ∞ (enc W) X :=
  cd_act ((cd_T W hx).comp X contDiffAt_fst) contDiffAt_snd

lemma cd_dec {X} (hx : X.1 ∈ W.dom) : ContDiffAt ℝ ∞ (dec W) X := by
  have hT : ContDiffAt ℝ ∞ (fun y => (T W y)⁻¹) X.1 :=
    (cd_T W hx).matrix_inv (T_det W hx)
  exact cd_act (hT.comp X contDiffAt_fst) contDiffAt_snd

/-! ### Flux algebra

Here are the constant symmetric matrices that will multiply the frame derivatives
in the system. We combine them in one map `flux`.
-/

open ContinuousLinearMap

def read (i : Fin 4) : State E →L[ℝ] E := ContinuousLinearMap.proj i ∘L snd ℝ _ _

def ins (i : Fin 4) : E →L[ℝ] State E := inr ℝ _ _ ∘L single ℝ (fun _ => E) i

def boost (i : Fin 3) : State E →L[ℝ] State E :=
  (ins 0 ∘L read i.succ) + (ins i.succ ∘L read 0)

def flux : (Fin 4 → State E) →L[ℝ] State E :=
  let pr : Fin 4 → (Fin 4 → State E) →L[ℝ] State E := ContinuousLinearMap.proj
  pr 0 - ∑ i : Fin 3, boost i ∘L pr i.succ

lemma ins_val (i) (v : E) : ins i v = (0, Pi.single i v) := rfl

lemma boost_val (i) (v : State E) :
    boost i v = ins 0 (v.2 i.succ) + ins i.succ (v.2 0) := rfl

lemma flux_val (Z : Fin 4 → State E) :
    flux Z = Z 0 - ∑ i : Fin 3, boost i (Z i.succ) := by
  simp only [flux, sub_apply, sum_apply]
  rfl

lemma flux_fst (Z : Fin 4 → State E) : (flux Z).1 = (Z 0).1 := by
  simp [flux_val, boost_val, ins_val, Prod.fst_sum]

/-- On a Hessian, there is only the trace term (in the time slot). -/
lemma flux_hessian (Z : Fin 4 → Fin 4 → E) (h : ∀ i j, Z i j = Z j i) :
    flux (fun i => (0, Z i)) = ins 0 (Z 0 0 - ∑ i : Fin 3, Z i.succ i.succ) := by
  refine Prod.ext (by rw [flux_fst]; rfl) ?_
  rw [flux_val]
  funext j
  cases j using Fin.cases <;>
    simp [Prod.snd_sum, boost_val, ins_val, Pi.single_apply]
  exact sub_eq_zero.mpr (h _ _)

/-- Collect the coefficient of one coordinate derivative. -/
def col (M : Mat 4 4) (a : Fin 4) : State E →L[ℝ] State E :=
  M 0 a • .id ℝ _ - ∑ i : Fin 3, M i.succ a • boost i

lemma col_zero (z : P × E) :
    col (E := E) (T W z) 0 = .id ℝ _ := by
  simp [col, T₀, Tᵢ]

lemma flux_act (M : Mat 4 4) (Z : Fin 4 → State E) :
    flux (act M Z) = ∑ a, col M a (Z a) := by
  simp only [flux_val, act, map_sum, map_smul, col, sub_apply, smul_apply, id_apply,
    sum_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-! ### The symmetric system -/

def lift (z : P × E) : E →L[ℝ] State E := c W z • ins 0

lemma lift_val (z : P × E) (v) :
    lift W z v = ins 0 (c W z • v) := by
  rw [map_smul]
  rfl

lemma lift_inj (hz : z ∈ W.dom) : Function.Injective (lift W z) := by
  intro v w h
  apply smul_right_injective E (show c W z ≠ 0 from inv_ne_zero (G₀₀ W hz))
  simpa [lift_val, ins_val] using congrArg (fun x => x.2 0) h

lemma cd_lift (hz : z ∈ W.dom) : ContDiffAt ℝ ∞ (lift W) z :=
  (cd_c W hz).smul contDiffAt_const

abbrev Args (P E : Type) := (State P × E) × State E

/-- Parameter and displacement -/
def base (X : Args P E) := (X.1.1.1, X.2.1)

/-- Decoded gradient -/
def d (X : Args P E) := dec W (base X, X.2.2)

/-- The lower order terms of coordinate derivatives of the state:
the derivative of the displacement (i.e. decoded gradient) and
the contribution from differentiating T. -/
def low (X : Args P E) (a : Fin 4) : State E :=
  (d W X a,
    act (fderiv ℝ (T W) (base X) (X.1.1.2 a, d W X a)) (d W X))

def coeff (k : Fin 3) (X : Args P E) : State E →L[ℝ] State E :=
  -col (T W (base X)) k.succ

def force (X : Args P E) : State E :=
  flux (act (T W (base X)) (low W X)) +
    lift W (base X) (W.F (base X, d W X) + X.1.2)

lemma cd_base (X : Args P E) : ContDiffAt ℝ ∞ base X :=
  contDiffAt_fst.fst.fst.prodMk contDiffAt_snd.fst

variable {X : Args P E}

lemma cd_coeff (k) (hx : base X ∈ W.dom) : ContDiffAt ℝ ∞ (coeff W k) X := by
  have h := contDiffAt_matrix.mp ((cd_T W hx).comp X (cd_base X))
  exact ContDiffAt.neg <| ((h 0 k.succ).smul contDiffAt_const).sub <|
    ContDiffAt.sum fun i _ => (h i.succ k.succ).smul contDiffAt_const

lemma cd_d (hx : base X ∈ W.dom) : ContDiffAt ℝ ∞ (d W) X :=
  (cd_dec W (X := (base X, X.2.2)) hx).comp X ((cd_base X).prodMk contDiffAt_snd.snd)

lemma cd_low (hx : base X ∈ W.dom) : ContDiffAt ℝ ∞ (low W) X := by
  have hT := ((cd_T W hx).fderiv_right (m := ∞) (by simp)).comp X (cd_base X)
  have hp : ContDiffAt ℝ ∞ (fun Y => Y.1.1.2) X := contDiffAt_fst.fst.snd
  have hd := cd_d W hx
  refine contDiffAt_pi.mpr fun a => ?_
  have ha := contDiffAt_pi.mp hd a
  exact ha.prodMk (cd_act (hT.clm_apply ((contDiffAt_pi.mp hp a).prodMk ha)) hd)

lemma cd_force (hx : base X ∈ W.dom) : ContDiffAt ℝ ∞ (force W) X := by
  have hF : ContDiffAt ℝ ∞ W.F (base X, d W X) :=
    W.smooth_F.contDiffAt ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  have h := cd_base X
  exact ContDiffAt.add
    ((flux (E := E)).contDiff.contDiffAt.comp X (cd_act ((cd_T W hx).comp X h) (cd_low W hx)))
    (((cd_lift W hx).comp X h).clm_apply
      ((hF.comp X (h.prodMk (cd_d W hx))).add contDiffAt_fst.snd))

lemma force_fst (hx : base X ∈ W.dom) : (force W X).1 = X.2.2 0 := by
  rw [force, lift_val, ins_val, Prod.fst_add, flux_fst, add_zero]
  simp only [act, Prod.fst_sum, Prod.smul_fst, low]
  exact congrFun (enc_dec W hx X.2.2) 0

lemma exists_energy [FiniteDimensional ℝ E] :
    ∃ B : State E →L[ℝ] State E →L[ℝ] ℝ, IsEnergy B ∧ ∀ i, IsSym B (boost i) := by
  obtain ⟨b, hb⟩ := exists_isEnergy E
  let L := Fin.consEquivL ℝ (fun _ : Fin 5 => E)
  let B := (piEnergy (Fin 5) b).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  have hB (v w : State E) : B v w = b v.1 w.1 + ∑ i, b (v.2 i) (w.2 i) := by
    change piEnergy (Fin 5) b (L v) (L w) = _
    rw [piEnergy_apply, Fin.sum_univ_succ]
    simp [L, Fin.consEquivL_apply]
  refine ⟨B, (hb.pi _).comp (A := L.toContinuousLinearMap) L.injective, ?_⟩
  intro i v w
  have left (j u) : B (ins j u) w = b u (w.2 j) := by
    simp [hB, ins_val, Pi.single_apply, apply_ite, ite_apply]
  have right (j u) : B v (ins j u) = b (v.2 j) u := by
    simp [hB, ins_val, Pi.single_apply, apply_ite]
  rw [boost_val, map_add, add_apply, left, left, boost_val, map_add, right, right, add_comm]

lemma coeff_sym {B : State E →L[ℝ] State E →L[ℝ] ℝ} (h : ∀ i, IsSym B (boost i)) (k) :
    IsSym B (coeff W k X) := by
  intro v w
  simp only [coeff, col, neg_apply, sub_apply, sum_apply, smul_apply, id_apply, map_neg,
    map_sub, map_sum, map_smul]
  simp_rw [show ∀ i, B (boost i v) w = _ from fun i => h i v w]

def S [FiniteDimensional ℝ E] : SymSystem (State P × E) (State E) where
  dom := base ⁻¹' W.dom
  A := coeff W
  F := force W
  open_dom := W.open_dom.preimage (continuous_iff_continuousAt.mpr fun X =>
    (cd_base X).continuousAt)
  smooth_A i _ hx := (cd_coeff W i hx).contDiffWithinAt
  smooth_F _ hx := (cd_force W hx).contDiffWithinAt
  sym := by
    obtain ⟨B, hb, h⟩ := exists_energy (E := E)
    exact ⟨B, hb, fun k _ _ => coeff_sym W h k⟩

lemma act_sub (M : Mat 4 4) (v w : Fin 4 → E) :
    act M (v - w) = act M v - act M w := by
  funext i
  simp only [act, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

variable {p : V 4 → P} {u : V 4 → E} (r : V 4 → E) {x : V 4}

/-! ### Residual identity -/

lemma resid_val [FiniteDimensional ℝ E] (p : V 4 → State P × E)
    (v : V 4 → State E) (x : V 4) :
    (S W).resid p v x = flux (act (T W (base (p x, v x))) (grad v x)) -
      force W (p x, v x) := by
  rw [flux_act, Fin.sum_univ_succ, col_zero]
  simp only [SymSystem.resid, S, coeff, grad, id_apply, neg_apply, Finset.sum_neg_distrib,
    sub_neg_eq_add]

/-- Here we use the T Gram identity to compute the trace of a Hessian in our frame. -/
lemma principal (hz : z ∈ W.dom) (H : Fin 4 → Fin 4 → E)
    (h : ∀ i j, H i j = H j i) :
    flux (act (T W z) (fun a => (0, act (T W z) (H a)))) =
      lift W z (∑ a, ∑ b, G W z a b • H a b) := by
  let Z (i j) := ∑ a, ∑ b, (T W z i a * T W z j b) • H a b
  have hs (i j) : Z i j = Z j i := by
    dsimp [Z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, h]
  have hz' : act (T W z) (fun a => ((0 : E), act (T W z) (H a))) =
      fun i => (0, Z i) := by
    ext i j <;> simp [act, Prod.fst_sum, Prod.snd_sum, Finset.smul_sum, Z, mul_smul]
  have htrace : ∑ i : Fin 3, Z i.succ i.succ =
      ∑ a, ∑ b, (∑ i : Fin 3, T W z i.succ a * T W z i.succ b) • H a b := by
    dsimp [Z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_smul]
  rw [hz', flux_hessian Z hs, htrace, lift_val]
  simp only [Z, ← Finset.sum_sub_distrib, ← sub_smul, T_gram W hz, Finset.smul_sum, ← mul_smul]

def jet (p : V 4 → P) (u : V 4 → E) (x : V 4) : State E :=
  (u x, enc W ((p x, u x), grad u x))

lemma cd_jet (hp : ContDiffAt ℝ 1 p x) (hu : ContDiffAt ℝ 2 u x)
    (hx : (p x, u x) ∈ W.dom) : ContDiffAt ℝ 1 (jet W p u) x := by
  have henc := cd_enc W (X := ((p x, u x), grad u x)) hx
  have h1 : ContDiffAt ℝ 1 u x := hu.of_le (by simp)
  have hg : ContDiffAt ℝ 1 (grad u) x := hu.grad (by norm_num)
  have hj := (henc.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).comp x ((hp.prodMk h1).prodMk hg)
  exact h1.prodMk hj

lemma d_jet (hx : (p x, u x) ∈ W.dom) :
    d W (pack p r x, jet W p u x) = grad u x := dec_enc W hx _

lemma pd_act {m : V 4 → Mat 4 4} {v : V 4 → Fin 4 → E}
    (hm : ContDiffAt ℝ 1 m x) (hv : ContDiffAt ℝ 1 v x) (a) :
    pd a (fun y => act (m y) (v y)) x =
      act (pd a m x) (v x) + act (m x) (pd a v x) := by
  have hd := (cd_act hm hv).differentiableAt one_ne_zero
  have dm := hm.differentiableAt one_ne_zero
  have dv := hv.differentiableAt one_ne_zero
  have dv' := differentiableAt_pi.mp dv
  funext i
  rw [← pd_apply hd i]
  simp only [act, Pi.add_apply]
  rw [pd_fun_sum (fun b _ => (dm.matrix_elem i b).fun_smul (dv' b)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pd_fun_smul (dm.matrix_elem i b) (dv' b), pd_matrix_elem dm, pd_apply dv]

lemma grad_jet (hp : ContDiffAt ℝ 1 p x) (hu : ContDiffAt ℝ 2 u x)
    (hx : (p x, u x) ∈ W.dom) :
    grad (jet W p u) x - low W (pack p r x, jet W p u x) =
      fun a => (0, act (T W (p x, u x)) (fun b => pd a (pd b u) x)) := by
  let z y := (p y, u y)
  let m := T W ∘ z
  have hu' : ContDiffAt ℝ 1 u x := hu.of_le (by simp)
  have hz : ContDiffAt ℝ 1 z x := hp.prodMk hu'
  have ht : ContDiffAt ℝ 1 (T W) (z x) := (cd_T W hx).of_le (by simp)
  have hm : ContDiffAt ℝ 1 m x := ht.comp x hz
  have hg : ContDiffAt ℝ 1 (grad u) x := hu.grad (by norm_num)
  funext a
  rw [Pi.sub_apply, low, d_jet W r hx]
  have du := hu'.differentiableAt one_ne_zero
  have dm : pd a m x = fderiv ℝ (T W) (z x) (pd a p x, pd a u x) := by
    rw [pd_comp (ht.differentiableAt one_ne_zero) (hz.differentiableAt one_ne_zero)]
    rw [pd_prodMk (hp.differentiableAt one_ne_zero) du]
  have dg : pd a (grad u) x = fun b => pd a (pd b u) x :=
    funext fun b => (pd_apply (hg.differentiableAt one_ne_zero) b).symm
  change pd a (fun y => (u y, act (m y) (grad u y))) x -
    (pd a u x, act (fderiv ℝ (T W) (z x) (pd a p x, pd a u x)) (grad u x)) = _
  rw [pd_prodMk du ((cd_act hm hg).differentiableAt one_ne_zero), pd_act hm hg, dg, dm,
      Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
  rfl

lemma resid [FiniteDimensional ℝ E] (hp : ContDiffAt ℝ 1 p x)
    (hu : ContDiffAt ℝ 2 u x) (hx : (p x, u x) ∈ W.dom) :
    (S W).resid (pack p r) (jet W p u) x =
      lift W (p x, u x) (W.resid p u x - r x) := by
  have hb : base (pack p r x, jet W p u x) = (p x, u x) := rfl
  have hs : ∀ a b, pd a (pd b u) x = pd b (pd a u) x := pd_comm hu
  rw [resid_val, force, hb, d_jet W r hx, ← sub_sub, ← map_sub, ← act_sub,
      grad_jet W r hp hu hx, principal W hx _ hs, ← map_sub, ← sub_sub]
  rfl

/-! ### Transport uniqueness -/

lemma local_bound {v w : V 4 → E} {F : P × E → E}
    (hp : ContinuousAt p x) (hv : ContinuousAt v x) (hw : ContinuousAt w x)
    (h : ContDiffAt ℝ 1 F (p x, v x)) (k : ContDiffAt ℝ 1 F (p x, w x)) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖F (p y, v y) - F (p y, w y)‖ ≤ C * ‖v y - w y‖ := by
  simp only [← dist_eq_norm_sub]
  have h1 := hp.prodMk hv
  have h2 := hp.prodMk hw
  by_cases e : v x = w x
  · obtain ⟨C, t, ht, hl⟩ := h.exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    filter_upwards [h1.eventually_mem ht, h2.eventually_mem (e ▸ ht)] with y hy hy'
    simpa [Prod.dist_eq] using hl.dist_le_mul _ hy _ hy'
  · obtain ⟨C, hC⟩ := exists_gt (dist (F (p x, v x)) (F (p x, w x)) / dist (v x) (w x))
    have hc := (h.continuousAt.comp_of_eq h1 rfl).dist (k.continuousAt.comp_of_eq h2 rfl)
    rw [div_lt_iff₀ (dist_pos.mpr e)] at hC
    exact ⟨C, (hc.eventually_lt (continuousAt_const.mul (hv.dist hw)) hC).mono fun _ => le_of_lt⟩

variable {a b τ : ℝ}

lemma transport_eq [GalerkinAPI] [FiniteDimensional ℝ E] (hτ : τ ∈ Ioo a b)
    {v w : V 4 → E} {m : V 4 → Mat 4 4} (F : P × E → E)
    (hp : ∀ x ∈ slab (Ioo a b), ContinuousAt p x)
    (hv : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 1 v x)
    (hw : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 1 w x)
    (hm : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 1 m x)
    (ht : ∀ x, m x 0 0 = 1)
    (pv : PerOn (Ioo a b) v) (pw : PerOn (Ioo a b) w) (pm : PerOn (Ioo a b) m)
    (fv : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 1 F (p x, v x))
    (fw : ∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 1 F (p x, w x))
    (h : ∀ x ∈ slab (Ioo a b),
      act (m x) (grad (v - w) x) 0 = F (p x, v x) - F (p x, w x))
    (hi : ∀ x : V 4, x 0 = τ → v x = w x) :
    EqOn v w (slab (Ioo a b)) := by
  suffices EqOn (v - w) 0 (slab (Ioo a b)) from fun _ hx => sub_eq_zero.mp (this hx)
  obtain ⟨B, hB⟩ := exists_isEnergy E
  let A (i : Fin 3) x : E →L[ℝ] E := (-m x 0 i.succ) • .id ℝ _
  refine GalerkinAPI.zero_of_energy hτ B hB A _ ?_ ?_ ?_ (pv.sub pw) ?_ ?_ ?_
  · intro i x hx
    exact (((hm x hx).matrix_elem 0 i.succ).neg.smul contDiffAt_const).contDiffWithinAt
  · exact fun x hx => ((hv x hx).sub (hw x hx)).contDiffWithinAt
  · intro t ht i
    exact pm.comp (fun M => (-M 0 i.succ) • ContinuousLinearMap.id ℝ E) t ht
  · intro x hx i a b
    simp only [A, smul_apply, id_apply, map_smul]
  · intro x hx
    obtain ⟨C, hC⟩ := local_bound (hp x hx) (hv x hx).continuousAt (hw x hx).continuousAt
      (fv x hx) (fw x hx)
    refine ⟨C, ?_⟩
    filter_upwards [hC, (isOpen_slab isOpen_Ioo).eventually_mem hx] with y hy hy'
    rw [← h y hy', act, Fin.sum_univ_succ, ht, one_smul] at hy
    simp only [A, smul_apply, id_apply, neg_smul, neg_apply,
      Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hy
  · funext y
    exact sub_eq_zero.mpr (hi (tx τ y) rfl)

/-! ### Recovery
Compare a system solution v with the jet w of its displacement.
The time derivative component (in the frame) is correct by the
displacement equation. The constraint violation v-w is transported:
in the other derivative components, boost terms only differentiate the
time derivative component and so don't affect the difference.
-/

def spatial : State E →L[ℝ] State E :=
  .id ℝ _ - ins 0 ∘L read 0

lemma spatial_val (v : State E) : spatial v = v - ins 0 (v.2 0) := rfl

lemma spatial_ins (v : E) : spatial (ins 0 v) = 0 := by
  simp [spatial_val, ins_val]

lemma spatial_flux (Z : Fin 4 → State E) (h : ∀ i, (Z i).2 0 = 0) :
    spatial (flux Z) = Z 0 := by
  have : spatial (Z 0) = Z 0 := by rw [spatial_val, h, map_zero, sub_zero]
  simp only [flux_val, map_sub, this, map_sum, boost_val, h, map_zero,
    add_zero, spatial_ins, Finset.sum_const_zero, sub_zero]

variable [FiniteDimensional ℝ E] {v : V 4 → State E}

lemma time_correct (hv : ContDiffAt ℝ 2 v x) (hx : (p x, (v x).1) ∈ W.dom)
    (hs : (S W).resid (pack p r) v x = 0) :
    (v x).2 0 = (jet W p (fun y => (v y).1) x).2 0 := by
  have hpd (a) : (grad v x a).1 = grad (fun y => (v y).1) x a :=
    (pd_fst (hv.differentiableAt (by simp))).symm
  have hb : base (pack p r x, v x) ∈ W.dom := hx
  rw [resid_val, sub_eq_zero] at hs
  have := congrArg Prod.fst hs.symm
  rw [force_fst W hb, flux_fst] at this
  simp only [act, Prod.fst_sum, Prod.smul_fst, hpd] at this
  exact this

lemma error_transport {q : V 4 → State P × E} {w : V 4 → State E}
    (hv : ContDiffAt ℝ 1 v x) (hw : ContDiffAt ℝ 1 w x)
    (hu : (v x).1 = (w x).1)
    (ht : ∀ᶠ y in 𝓝 x, (v y).2 0 = (w y).2 0)
    (sv : spatial ((S W).resid q v x) = 0) (sw : spatial ((S W).resid q w x) = 0) :
    act (T W (base (q x, v x))) (grad (v - w) x) 0 =
      spatial (force W (q x, v x)) - spatial (force W (q x, w x)) := by
  have hb : base (q x, v x) = base (q x, w x) := Prod.ext rfl hu
  have hd : grad (v - w) x = grad v x - grad w x :=
    funext fun _ => pd_sub (hv.differentiableAt one_ne_zero) (hw.differentiableAt one_ne_zero)
  have hz (i) : (act (T W (base (q x, v x))) (grad (v - w) x) i).2 0 = 0 := by
    have hpd (a) : (grad (v - w) x a).2 0 = 0 := by
      have he : (fun y => read 0 ((v - w) y)) =ᶠ[𝓝 x] 0 :=
        ht.mono fun _ hy => sub_eq_zero.mpr hy
      change read 0 (pd a (v - w) x) = 0
      have dv : DifferentiableAt ℝ (v - w) x := (hv.sub hw).differentiableAt one_ne_zero
      rw [← pd_clm_comp _ dv, he.pd_eq, pd_zero]
    simp [act, Prod.snd_sum, hpd]
  rw [resid_val, map_sub, sub_eq_zero] at sv sw
  rw [← spatial_flux _ hz, hd, act_sub, map_sub, map_sub, sv, hb, sw]

omit [FiniteDimensional ℝ E] in
lemma correct_of_spatial (hx : (p x, (v x).1) ∈ W.dom)
    (ht : (v x).2 0 = (jet W p (fun y => (v y).1) x).2 0)
    (hd : ∀ i : Fin 3, dec W ((p x, (v x).1), (v x).2) i.succ =
        pd i.succ (fun y => (v y).1) x) :
    v x = jet W p (fun y => (v y).1) x := by
  refine Prod.ext rfl ?_
  funext i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i =>
    rw [← enc_dec W hx (v x).2]
    simp only [jet, enc, act, Fin.sum_univ_succ, Tᵢ, zero_smul, hd, grad]

omit [FiniteDimensional ℝ E] in
lemma cd_spatial_force (hx : base X ∈ W.dom) :
    ContDiffAt ℝ 1 (spatial ∘ force W) X :=
  (spatial (E := E)).contDiff.contDiffAt.comp X ((cd_force W hx).of_le (by simp))

def reduction [GalerkinAPI] : Reduction W where
  S := S W
  dom _ _ := Iff.rfl
  enc := enc W
  dec := dec W
  enc_smooth _ hx := (cd_enc W hx.1).contDiffWithinAt
  dec_smooth _ hx := (cd_dec W hx.1).contDiffWithinAt
  dec_enc _ := dec_enc W
  enc_dec _ := enc_dec W
  lift := lift W
  lift_smooth _ hx := (cd_lift W hx).contDiffWithinAt
  resid r _ hp := resid W r hp
  recover := by
    intro a b τ hτ p r v hp0 hv0 pp pv hr hdom hd hres
    let D := slab (Ioo a b)
    have hD : IsOpen D := isOpen_slab isOpen_Ioo
    have hp x (hx : x ∈ D) := hp0.contDiffAt (hD.mem_nhds hx)
    have hv x (hx : x ∈ D) := hv0.contDiffAt (hD.mem_nhds hx)
    let u x := (v x).1
    let w := jet W p u
    let m x := T W (p x, u x)
    have hu x (hx : x ∈ D) : ContDiffAt ℝ 2 u x := (hv x hx).fst
    have hw x (hx : x ∈ D) : ContDiffAt ℝ 1 w x :=
      cd_jet W (hp x hx) (hu x hx) (hdom x hx)
    have ht x (hx : x ∈ D) : (v x).2 0 = (w x).2 0 :=
      time_correct W r (hv x hx) (hdom x hx) (hres hx)
    have sw x (hx : x ∈ D) :
        (S W).resid (pack p r) w x = lift W (p x, u x) (W.resid p u x - r x) :=
      resid W r (hp x hx) (hu x hx) (hdom x hx)
    have h1 : (1 : ℕ∞ω) ≤ 2 := by simp
    have pu : PerOn (Ioo a b) u := pv.comp Prod.fst
    have he : EqOn v w D := by
      refine transport_eq hτ (p := pack p r) (m := m) (spatial ∘ force W)
        ?_ (fun x hx => (hv x hx).of_le h1) hw ?_ (fun _ => T₀ W _) pv ?_ ?_ ?_ ?_ ?_ ?_
      · intro x hx
        exact ((hp x hx).continuousAt.prodMk
          ((hp x hx).grad (k := 0) (by simp)).continuousAt).prodMk
            (hr.continuousAt (hD.mem_nhds hx))
      · intro x hx
        have hm := ((cd_T W (hdom x hx)).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).comp x
          ((hp x hx).prodMk ((hu x hx).of_le h1))
        exact hm
      · have pg : PerOn (Ioo a b) (grad u) := PerOn.pi (pu.pd isOpen_Ioo)
        exact pu.prodMk (((pp.prodMk pu).prodMk pg).comp (enc W))
      · exact (pp.prodMk pu).comp (T W)
      · intro x hx
        exact cd_spatial_force W (X := (pack p r x, v x)) (hdom x hx)
      · intro x hx
        exact cd_spatial_force W (X := (pack p r x, w x)) (hdom x hx)
      · intro x hx
        refine error_transport W (q := pack p r) ((hv x hx).of_le h1) (hw x hx) rfl
          (eventually_of_mem (hD.mem_nhds hx) (fun y hy => ht y hy)) ?_ ?_
        · rw [hres hx, Pi.zero_apply, map_zero]
        · rw [sw x hx, lift_val, spatial_ins]
      · intro x h0
        have hx : x ∈ D := show x 0 ∈ Ioo a b from h0.symm ▸ hτ
        exact correct_of_spatial W (hdom x hx) (ht x hx) (hd x h0)
    constructor
    · intro x hx
      have h : (v x).2 = (w x).2 := congrArg Prod.snd (he hx)
      dsimp only
      rw [h]
      exact dec_enc W (hdom x hx) _
    intro x hx
    apply sub_eq_zero.mp
    apply lift_inj W (hdom x hx)
    have : (S W).resid (pack p r) w x = (S W).resid (pack p r) v x := by
      rw [resid_val, resid_val, he hx,
        grad_congr (he.eventuallyEq_of_mem (hD.mem_nhds hx))]
    rw [map_zero]
    exact (sw x hx).symm.trans (this.trans (hres hx))

public theorem reductionAPI [GalerkinAPI] : ReductionAPI where
  exists_reduction W := ⟨reduction W⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Wave.FirstOrder.reductionAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.FirstOrder
