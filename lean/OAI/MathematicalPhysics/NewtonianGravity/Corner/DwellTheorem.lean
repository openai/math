module

public import OAI.MathematicalPhysics.NewtonianGravity.Corner.Solver
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
namespace OAI.MathematicalPhysics.NewtonianGravity.Corner

variable {P S U : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
local notation "X" => S × U

/-- Estimates on the step. -/
structure NearLinear (k : ℕ∞ω) (F : P → X → X) (A : S →L[ℝ] S) (B : U ≃L[ℝ] U)
    (Ω : Set P) (r q ε : ℝ) : Prop where
  hk : 1 ≤ k
  isOpen : IsOpen Ω
  r_pos : 0 < r
  hA : ‖A‖ < q
  hB : ‖B.symm.toContinuousLinearMap‖ < q
  hq : q < 1
  he : 0 < ε
  smooth : ∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ k (Function.uncurry F) (p, x)
  small : ∀ p ∈ Ω, ‖F p 0‖ < (1 - q) * r
  value : ∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r → ‖F p x - A.prodMap B x‖ ≤ (1 - q) * ε
  deriv : ∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r →
    ‖fderiv ℝ (F p) x - A.prodMap B‖ ≤
      min ((1 - q) * ε) (q - max ‖A‖ ‖B.symm.toContinuousLinearMap‖)

/-- A smooth family of solutions for the orbit problem on the compact corner. -/
structure Dwell (k : ℕ∞ω) (F : P → X → X) (A : S →L[ℝ] S) (B : U ≃L[ℝ] U)
    (Ω : Set P) (r q ε : ℝ) extends NearLinear k F A B Ω r q ε where
  sol : P × X → C(K, X)
  cd_sol : ∀ {p z}, p ∈ Ω → ‖z‖ < r → ContDiffAt ℝ k sol (p, z)
  norm_sol : ∀ {p z}, p ∈ Ω → ‖z‖ < r → ‖sol (p, z)‖ < r
  boundary : ∀ {p z}, p ∈ Ω → ‖z‖ < r → Boundary (sol (p, z)) z
  step : ∀ {p z}, p ∈ Ω → ‖z‖ < r → ∀ i j,
    F p (sol (p, z) (i, j + 1)) = sol (p, z) (i + 1, j)

variable {k : ℕ∞ω} {F : P → S × U → S × U} {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
  {Ω : Set P} {r q ε : ℝ}

/-- Linear model. -/
def linear (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) (i j : ℕ∞) : X →L[ℝ] X :=
  (decay A i).prodMap (decay B.symm.toContinuousLinearMap j)

/-- An orbit segment of length `n` in the open ball. -/
structure Segment {E : Type*} [Norm E] (f : E → E) (r : ℝ) (n : ℕ) (x : ℕ → E) : Prop where
  norm : ∀ i ≤ n, ‖x i‖ < r
  step : ∀ i < n, f (x i) = x (i + 1)

/-! ### Mixed predictor -/

theorem NearLinear.q_pos (d : NearLinear k F A B Ω r q ε) : 0 < q :=
  lt_of_le_of_lt (norm_nonneg _) d.hA

variable {p : P}

-- Notation for the mixed step: model term and correction operator on the error.
private def model (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) : X × X →L[ℝ] X :=
  (A.comp (.fst ℝ S U)).prodMap (B.symm.toContinuousLinearMap.comp (.snd ℝ S U))

private def twist (B : U ≃L[ℝ] U) : X →L[ℝ] X :=
  (ContinuousLinearMap.id ℝ S).prodMap (-B.symm.toContinuousLinearMap)

private def predict (F : P → X → X) (A : S →L[ℝ] S) (B : U ≃L[ℝ] U)
    (p : P) (z : X × X) : X :=
  model A B z + twist B (F p z.1 - A.prodMap B z.1)

variable (A B) in
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem predict_iff {x y : X} :
    predict F A B p (x, y) = (y.1, x.2) ↔ F p x = y := by
  have e : predict F A B p (x, y) =
      ((F p x).1, x.2 + B.symm (y.2 - (F p x).2)) := by
    refine Prod.ext ?_ ?_
    · exact add_sub_cancel _ _
    · change B.symm y.2 + -B.symm ((F p x).2 - B x.2) = x.2 + B.symm _
      rw [map_sub, map_sub, B.symm_apply_apply, neg_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_left_comm]
  rw [e, Prod.mk.injEq, add_eq_left, map_eq_zero_iff _ B.symm.injective, sub_eq_zero]
  rw [eq_comm (a := y.2), ← Prod.ext_iff]

private theorem norm_model (A : S →L[ℝ] S) (B : U ≃L[ℝ] U) :
    ‖model A B‖ ≤ max ‖A‖ ‖B.symm.toContinuousLinearMap‖ :=
  (model A B).opNorm_le_bound ((norm_nonneg _).trans (le_max_left ..)) fun z =>
    mk_norm_le.mpr
      ⟨A.le_of_opNorm_le_of_le (le_max_left ..) ((norm_fst_le z.1).trans (norm_fst_le z)),
       B.symm.toContinuousLinearMap.le_of_opNorm_le_of_le (le_max_right ..)
        ((norm_snd_le z.2).trans (norm_snd_le z))⟩

namespace NearLinear
variable (d : NearLinear k F A B Ω r q ε)
include d

private theorem twist_bound (x : X) : ‖twist B x‖ ≤ ‖x‖ := by
  refine mk_norm_le.mpr ⟨norm_fst_le x, ?_⟩
  change ‖ - B.symm x.2‖ ≤ _
  rw [norm_neg]
  exact (B.symm.toContinuousLinearMap.le_opNorm_of_le (norm_snd_le x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (d.hB.trans d.hq).le)

theorem k_ne : k ≠ 0 := (zero_lt_one.trans_le d.hk).ne'

private theorem predict_error (p : P) (z : X × X) :
    ‖predict F A B p z - model A B z‖ ≤ ‖F p z.1 - A.prodMap B z.1‖ := by
  rw [predict, add_sub_cancel_left]
  exact d.twist_bound _

open Metric

private theorem predict_lip (hp : p ∈ Ω)
    {b : ℝ} (hb : min ((1 - q) * ε) (q - max ‖A‖ ‖B.symm.toContinuousLinearMap‖) ≤ b)
    {w v : X × X} (hw : ‖w‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖predict F A B p w - predict F A B p v - model A B (w - v)‖ ≤ b * ‖w - v‖ := by
  have h {x : X} (hx : ‖x‖ ≤ r) := (d.deriv p hp x hx).trans hb
  have hw' := (norm_fst_le _).trans hw
  have hb0 := (norm_nonneg _).trans (h hw')
  unfold predict
  rw [add_sub_add_comm, ← (model A B).map_sub, add_sub_cancel_left,
    ← (twist (S := S) B).map_sub, sub_sub_sub_comm, ← (A.prodMap B.toContinuousLinearMap).map_sub]
  apply (d.twist_bound _).trans
  apply ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (cd_slice (d.smooth p hp x (mem_closedBall_zero_iff.mp hx))).differentiableAt d.k_ne)
    (fun _ hx => h (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_zero_iff.mpr ((norm_fst_le _).trans hv)) (mem_closedBall_zero_iff.mpr hw')).trans
  exact mul_le_mul_of_nonneg_left (norm_fst_le (w - v)) hb0

private theorem ok (hp : p ∈ Ω) : StepOK k q r (predict F A B) p where
  smooth z hz := by
    have hf := (d.smooth p hp z.1 ((norm_fst_le _).trans hz)).comp
      (f := fun c => (c.1, c.2.1)) (p, z) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    have hlin := (A.prodMap B.toContinuousLinearMap).contDiff (n := k)
    have hm := (model A B).contDiff (n := k)
    have ht := (twist (S := S) B).contDiff (n := k)
    exact (hm.contDiffAt.comp (p, z) contDiffAt_snd).add (ht.contDiffAt.comp (p, z)
      (hf.sub (hlin.contDiffAt.comp (p, z) contDiffAt_snd.fst)))
  lip {w v} hw hv := by
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add
      (d.predict_lip hp (min_le_right ..) hw hv)
      ((model A B).le_of_opNorm_le (norm_model ..) _)).trans_eq ?_)
    rw [← add_mul, sub_add_cancel]
  small := by
    have h := d.predict_error p 0
    rw [Prod.fst_zero, ContinuousLinearMap.map_zero, sub_zero,
      ContinuousLinearMap.map_zero, sub_zero] at h
    exact h.trans_lt (d.small p hp)

/-! ### Comparison and existence -/

/-- Two segments compare with exponential decay in the two directions. -/
theorem compare (hp : p ∈ Ω)
    {n : ℕ} {x y : ℕ → X}
    (hx : Segment (F p) r n x) (hy : Segment (F p) r n y) {i : ℕ} (hi : i ≤ n) :
    ‖x i - y i‖ ≤ max (q ^ i * ‖(x 0).1 - (y 0).1‖)
      (q ^ (n - i) * ‖(x n).2 - (y n).2‖) := by
  have hn {w : ℕ → X} (hw : Segment (F p) r n w) (j) (hj : j < n) :
      ‖(w j, w (j + 1))‖ ≤ r :=
    mk_norm_le.mpr ⟨(hw.norm _ hj.le).le, (hw.norm _ hj).le⟩
  refine Cone.compare d.q_pos.le d.hq
    (fun j => ‖(x j).1 - (y j).1‖) (fun j => ‖(x j).2 - (y j).2‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun j hj => ?_) hi
  exact Cone.of_step ((predict_iff A B).mpr (hx.step _ hj)) ((predict_iff A B).mpr (hy.step _ hj))
    ((d.ok hp).lip (hn hx j hj) (hn hy j hj))

/-- Existence by the solver for contractive steps. -/
theorem dwell [CompleteSpace P] [CompleteSpace S] [CompleteSpace U] :
    Nonempty (Dwell k F A B Ω r q ε) := by
  let h := (ContinuousLinearMap.const ℝ K).comp (.fst ℝ P X)
  obtain ⟨f, hf⟩ := exists_sol (G := predict F A B) (h := h) (z := Prod.snd) (r := fun _ => r)
    d.hk d.q_pos.le d.hq (d.isOpen.prod (isOpen_ball (x := (0 : X)) (ε := r)))
    (fun _ _ => h.contDiff.contDiffAt) (fun _ _ => contDiffAt_snd)
    (fun _ _ => continuousAt_const) (fun _ ht => mem_ball_zero_iff.mp ht.2)
    (fun _ ht _ => d.ok ht.1)
  have hf' := fun {p : P} {z : X} (hp : p ∈ Ω) (hz : ‖z‖ < r) =>
    hf (p, z) ⟨hp, mem_ball_zero_iff.mpr hz⟩
  exact ⟨{
    toNearLinear := d
    sol := f
    cd_sol := fun hp hz => (hf' hp hz).1
    norm_sol := fun hp hz => (hf' hp hz).2.norm_lt
    boundary := fun hp hz => (hf' hp hz).2.boundary
    step := fun hp hz i j => (predict_iff A B).mp ((hf' hp hz).2.step i j)
  }⟩

/-! ### Comparison with the linear model -/

private theorem linear_solution (z : X) :
    ∃ y : C(K, X), (∀ i j, y (i, j) = linear A B i j z) ∧ Boundary y z ∧
      ∀ i j, model A B (y (i, j + 1), y (i + 1, j)) = ((y (i + 1, j)).1, (y (i, j + 1)).2) := by
  have hc : Continuous (fun a : K => linear A B a.1 a.2 z) :=
    Continuous.prodMk
      (((continuous_decay (d.hA.trans d.hq)).comp continuous_fst).clm_apply
        (continuous_const (y := z.1)))
      (((continuous_decay (d.hB.trans d.hq)).comp continuous_snd).clm_apply
        (continuous_const (y := z.2)))
  refine ⟨⟨_, hc⟩, fun _ _ => rfl, ⟨fun j => ?_, fun i => ?_⟩, fun i j => Prod.ext ?_ ?_⟩
  · change decay A 0 z.1 = _
    rw [decay_zero]
    rfl
  · change decay B.symm.toContinuousLinearMap 0 z.2 = _
    rw [decay_zero]
    rfl
  · change A (decay A i z.1) = decay A (i + 1) z.1
    rw [decay_succ]
    rfl
  · change B.symm (decay B.symm.toContinuousLinearMap j z.2) =
      decay B.symm.toContinuousLinearMap (j + 1) z.2
    rw [decay_succ]
    rfl

-- A residual bound comparing any corner function to the linear solution.
private theorem close_model {x : C(K, X)} {z : X} (hb : Boundary x z)
    {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j,
      ‖((x (i + 1, j)).1, (x (i, j + 1)).2) - model A B (x (i, j + 1), x (i + 1, j))‖ ≤ (1 - q) * e)
    (i j : ℕ∞) :
    ‖x (i, j) - linear A B i j z‖ ≤ e := by
  obtain ⟨y, hy, hby, hsy⟩ := d.linear_solution z
  have hm : ‖model A B‖ ≤ q := (norm_model A B).trans (max_le d.hA.le d.hB.le)
  have hq := sub_pos.mpr d.hq
  have hxy : ‖x - y‖ ≤ (1 - q) * e + q * ‖x - y‖ := by
    refine (hb.sub hby).norm_le ?_ fun k l => ?_
    · rw [sub_self, norm_zero]
      exact add_nonneg (mul_nonneg hq.le he) (mul_nonneg d.q_pos.le (norm_nonneg _))
    · change ‖((x (k + 1, l)).1, (x (k, l + 1)).2) - ((y (k + 1, l)).1, (y (k, l + 1)).2)‖ ≤ _
      rw [← hsy]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (model A B (x (k, l + 1), x (k + 1, l))) _).trans
      rw [← (model A B).map_sub]
      exact add_le_add (h k l) ((model A B).le_of_opNorm_le_of_le hm (norm_pair (x - y) _ _))
  rw [← hy]
  refine ((x - y).norm_coe_le_norm _).trans ((mul_le_mul_iff_right₀ hq).mp ?_)
  rw [sub_mul, one_mul]
  exact sub_le_iff_le_add.mpr hxy

end NearLinear

namespace Dwell

variable (d : Dwell k F A B Ω r q ε)
variable {z : S × U} {s : S} {u : U}

/-! ### Estimates in the full corner -/

theorem cd_eval_sol (hp : p ∈ Ω) (hz : ‖z‖ < r) (i j : ℕ∞) :
    ContDiffAt ℝ k (fun t => d.sol t (i, j)) (p, z) :=
  cd_eval (d.cd_sol hp hz) _

theorem bound (hp : p ∈ Ω) (hz : ‖z‖ < r) (i j : ℕ∞) :
    ‖d.sol (p, z) (i, j)‖ < r :=
  lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ _) (d.norm_sol hp hz)

private theorem mixed (hp : p ∈ Ω) (hz : ‖z‖ < r) (i j : ℕ∞) :
    predict F A B p (d.sol (p, z) (i, j + 1), d.sol (p, z) (i + 1, j)) =
      ((d.sol (p, z) (i + 1, j)).1, (d.sol (p, z) (i, j + 1)).2) :=
  (predict_iff A B).mpr (d.step hp hz i j)

private theorem isSol (hp : p ∈ Ω) (hz : ‖z‖ < r) :
    Sol (predict F A B) (ContinuousMap.const K p) r z (d.sol (p, z)) where
  norm_lt := d.norm_sol hp hz
  boundary := d.boundary hp hz
  step := d.mixed hp hz
  lip := ⟨q, d.q_pos.le, d.hq, fun _ _ _ => (d.ok hp).lip⟩

theorem close (hp : p ∈ Ω) (hz : ‖z‖ < r) (i j : ℕ∞) :
    ‖d.sol (p, z) (i, j) - linear A B i j z‖ ≤ ε := by
  refine d.close_model (d.boundary hp hz) d.he.le (fun a b => ?_) i j
  rw [← d.mixed hp hz]
  exact (d.predict_error p _).trans (d.value p hp _ (d.bound hp hz _ _).le)

theorem norm_sol_le (hp : p ∈ Ω) (h0 : F p 0 = 0) (hz : ‖z‖ < r) :
    ‖d.sol (p, z)‖ ≤ ‖z‖ :=
  (d.isSol hp hz).norm_le fun _ => (predict_iff A B (x := 0) (y := 0)).mpr h0

theorem sol_zero (hp : p ∈ Ω) (h0 : F p 0 = 0) : d.sol (p, 0) = 0 := by
  apply norm_le_zero_iff.mp
  simpa only [norm_zero] using d.norm_sol_le hp h0 (z := 0) (by simpa using d.r_pos)

theorem top (hp : p ∈ Ω) (hz : ‖z‖ < r) (h0 : F p 0 = 0) :
    d.sol (p, z) (⊤, ⊤) = 0 := by
  let x := d.sol (p, z) (⊤, ⊤)
  have h : predict F A B p (x, x) = x := d.mixed hp hz ⊤ ⊤
  have hg : predict F A B p 0 = 0 := (predict_iff A B (x := 0) (y := 0)).mpr h0
  have hx : ‖(x, x)‖ ≤ r := (norm_pair _ _ _).trans (d.norm_sol hp hz).le
  have hl := (d.ok hp).lip hx (v := 0) (by simpa using d.r_pos.le)
  rw [h, hg, sub_zero, sub_zero, show ‖(x, x)‖ = ‖x‖ from max_self _] at hl
  by_contra hn
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) d.hq).not_ge hl

/-- Boundary-data finite differences compared with the linear model. -/
theorem close_sub {w : X} (hp : p ∈ Ω) (hz : ‖z‖ < r) (hw : ‖w‖ < r) (i j : ℕ∞) :
    ‖d.sol (p, z) (i, j) - d.sol (p, w) (i, j) - linear A B i j (z - w)‖ ≤ ε * ‖z - w‖ := by
  refine d.close_model ((d.boundary hp hz).sub (d.boundary hp hw))
    (mul_nonneg d.he.le (norm_nonneg _)) (fun a b => ?_) i j
  have hs := (d.isSol hp hz).norm_sub_le (d.isSol hp hw)
  have h := d.predict_lip hp (min_le_left ..)
    ((norm_pair _ (a, b + 1) (a + 1, b)).trans (d.norm_sol hp hz).le)
    ((norm_pair _ (a, b + 1) (a + 1, b)).trans (d.norm_sol hp hw).le)
  rw [d.mixed hp hz, d.mixed hp hw] at h
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left ((norm_pair _ _ _).trans hs)
    (mul_nonneg (sub_nonneg.mpr d.hq.le) d.he.le))

open Metric

/-- At zero the finite difference estimate refines to little-o if we are
at a fixed point with the model linearization. -/
theorem tangent (hp : p ∈ Ω) (h0 : F p 0 = 0)
    (hT : fderiv ℝ (F p) 0 = A.prodMap B) (i j : ℕ∞) :
    HasFDerivAt (fun z => d.sol (p, z) (i, j)) (linear A B i j) 0 := by
  have hf : HasFDerivAt (F p) (A.prodMap B.toContinuousLinearMap) 0 := by
    rw [← hT]
    exact ((cd_slice (d.smooth p hp 0 (norm_zero.trans_le d.r_pos.le))).differentiableAt
      d.k_ne).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro e he
  have he' := mul_pos (sub_pos.mpr d.hq) he
  obtain ⟨s, hs, hf⟩ := nhds_basis_ball.eventually_iff.mp (hf.isLittleO.def he')
  filter_upwards [ball_mem_nhds 0 d.r_pos, ball_mem_nhds 0 hs] with z hz hz'
  rw [d.sol_zero hp h0, ContinuousMap.zero_apply, sub_zero, sub_zero]
  have hz := mem_ball_zero_iff.mp hz
  refine d.close_model (d.boundary hp hz) (mul_nonneg he.le (norm_nonneg z))
    (fun a b => ?_) i j
  rw [← d.mixed hp hz, ← mul_assoc]
  have h := ((d.sol (p, z)).norm_coe_le_norm (a, b + 1)).trans (d.norm_sol_le hp h0 hz)
  have hh := hf (mem_ball_zero_iff.mpr (h.trans_lt (mem_ball_zero_iff.mp hz')))
  rw [h0, sub_zero, sub_zero] at hh
  exact (d.predict_error p _).trans (hh.trans (mul_le_mul_of_nonneg_left h he'.le))

include d in
private theorem params (hp : p ∈ Ω) (hz : ‖z‖ < r) :
    ∀ᶠ t in 𝓝 (p, z), t.1 ∈ Ω ∧ ‖t.2‖ < r :=
  (continuousAt_fst.eventually (d.isOpen.mem_nhds hp)).and
    (continuousAt_snd.norm.eventually (gt_mem_nhds hz))

section
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

theorem conv_sol (hp : p ∈ Ω) (hz : ‖z‖ < r)
    {ι : Type*} {a : ι → K} {b : K} {l : Filter ι} (ha : Tendsto a l (𝓝 b)) :
    CConv k l (p, z) (fun i t => d.sol t (a i)) (fun t => d.sol t b) :=
  cConv_eval ((d.params hp hz).mono fun _ h => d.cd_sol h.1 h.2) ha

end

/-! ### Finite segments -/

/-- Segment from `0` to `n`. -/
def path (n : ℕ) (p : P) (z : X) (i : ℕ) : X :=
  d.sol (p, z) (i, (n - i : ℕ))

theorem segment (hp : p ∈ Ω) (hz : ‖z‖ < r) (n : ℕ) :
    Segment (F p) r n (d.path n p z) where
  norm _ _ := d.bound hp hz _ _
  step i hi := by
    unfold path
    rw [show n - i = n - (i + 1) + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact d.step hp hz _ _

/-! ### Stable and unstable graphs -/

/-- Graph function for points staying forward in the ball (see `stable_iff`). -/
def stable (p : P) (s : S) : U :=
  (d.sol (p, s, 0) (0, ⊤)).2

/-- Graph function for points with a backward orbit in the ball. -/
def unstable (p : P) (u : U) : S :=
  (d.sol (p, 0, u) (⊤, 0)).1

/-- Any orbit staying inside the ball forwards must agree with the left-edge solution
of the same starting S component, independently of U boundary data. -/
theorem left_unique (hp : p ∈ Ω) (hz : ‖z‖ < r) {x : ℕ → X}
    (h : ∀ i, ‖x i‖ < r) (hs : ∀ i, F p (x i) = x (i + 1)) (h0 : (x 0).1 = z.1) (i : ℕ) :
    d.sol (p, z) (i, ⊤) = x i :=
  (d.isSol hp hz).left_unique (fun i => (h i).le)
    (fun i => (predict_iff A B).mpr (hs i)) h0 i

/-- Any backward orbit staying inside. -/
theorem right_unique (hp : p ∈ Ω) (hz : ‖z‖ < r) {x : ℕ → X}
    (h : ∀ i, ‖x i‖ < r) (hs : ∀ i, F p (x (i + 1)) = x i) (h0 : (x 0).2 = z.2) (i : ℕ) :
    d.sol (p, z) (⊤, i) = x i :=
  (d.isSol hp hz).right_unique (fun i => (h i).le)
    (fun i => (predict_iff A B).mpr (hs i)) h0 i

include d in
private theorem inl (hs : ‖s‖ < r) : ‖(s, (0 : U))‖ < r :=
  mk_norm_lt.mpr ⟨hs, norm_zero.trans_lt d.r_pos⟩

include d in
private theorem inr (hu : ‖u‖ < r) : ‖((0 : S), u)‖ < r :=
  mk_norm_lt.mpr ⟨norm_zero.trans_lt d.r_pos, hu⟩

theorem left_step (hp : p ∈ Ω) (hz : ‖z‖ < r) (i : ℕ) :
    F p (d.sol (p, z) (i, ⊤)) = d.sol (p, z) ((i + 1 : ℕ), ⊤) := by
  rw [Nat.cast_succ]
  exact d.step hp hz i ⊤

theorem right_step (hp : p ∈ Ω) (hz : ‖z‖ < r) (i : ℕ) :
    F p (d.sol (p, z) (⊤, (i + 1 : ℕ))) = d.sol (p, z) (⊤, i) := by
  rw [Nat.cast_succ]
  exact d.step hp hz ⊤ i

theorem left (hp : p ∈ Ω) (hz : ‖z‖ < r) :
    d.sol (p, z) (0, ⊤) = (z.1, d.stable p z.1) := by
  have hs := d.inl ((norm_fst_le _).trans_lt hz)
  refine Prod.ext ((d.boundary hp hz).fst _) ?_
  have h := congrArg Prod.snd (d.left_unique hp hs (x := fun i => d.sol (p, z) (i, ⊤))
    (fun _ => d.bound hp hz _ _) (d.left_step hp hz) ((d.boundary hp hz).fst _) 0).symm
  exact h

theorem right (hp : p ∈ Ω) (hz : ‖z‖ < r) :
    d.sol (p, z) (⊤, 0) = (d.unstable p z.2, z.2) := by
  have hu := d.inr ((norm_snd_le _).trans_lt hz)
  refine Prod.ext ?_ ((d.boundary hp hz).snd _)
  have h := congrArg Prod.fst (d.right_unique hp hu (x := fun i => d.sol (p, z) (⊤, i))
    (fun _ => d.bound hp hz _ _) (d.right_step hp hz) ((d.boundary hp hz).snd _) 0).symm
  exact h

theorem stable_iff (hp : p ∈ Ω) (hs : ‖z.1‖ < r) :
    z.2 = d.stable p z.1 ↔ ∀ n : ℕ, ‖(F p)^[n] z‖ < r := by
  have hz := d.inl hs
  constructor
  · intro h n
    have hn : (F p)^[n] z = d.sol (p, z.1, 0) (n, ⊤) := by
      induction n with
      | zero => exact Prod.ext ((d.boundary hp hz).fst _).symm h
      | succ n ih => rw [Function.iterate_succ_apply', ih, d.left_step hp hz]
    rw [hn]
    exact d.bound hp hz _ _
  · intro h
    have he := d.left_unique hp hz (x := fun n => (F p)^[n] z) h
      (fun n => (Function.iterate_succ_apply' _ _ _).symm) rfl 0
    have he' := congrArg Prod.snd he.symm
    exact he'

theorem unstable_iff (hp : p ∈ Ω) (hu : ‖z.2‖ < r) :
    z.1 = d.unstable p z.2 ↔
      ∃ x : ℕ → X, x 0 = z ∧ (∀ i, ‖x i‖ < r) ∧ (∀ i, F p (x (i + 1)) = x i) := by
  have hz := d.inr hu
  constructor
  · intro h
    exact ⟨fun i => d.sol (p, 0, z.2) (⊤, i),
      Prod.ext h.symm ((d.boundary hp hz).snd _),
      fun i => d.bound hp hz _ _, d.right_step hp hz⟩
  · rintro ⟨x, rfl, h, hs⟩
    have he := congrArg Prod.fst (d.right_unique hp hz h hs rfl 0).symm
    exact he

theorem cd_stable (hp : p ∈ Ω) (hs : ‖s‖ < r) :
    ContDiffAt ℝ k (Function.uncurry d.stable) (p, s) :=
  ((d.cd_eval_sol hp (d.inl hs) 0 ⊤).comp (f := fun a => (a.1, a.2, 0)) (p, s)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).snd

theorem cd_unstable (hp : p ∈ Ω) (hu : ‖u‖ < r) :
    ContDiffAt ℝ k (Function.uncurry d.unstable) (p, u) :=
  ((d.cd_eval_sol hp (d.inr hu) ⊤ 0).comp (f := fun a => (a.1, 0, a.2)) (p, u)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst

theorem stable_small (hp : p ∈ Ω) (hs : ‖s‖ < r) : ‖d.stable p s‖ ≤ ε := by
  rw [← sub_zero (d.stable p s)]
  exact (norm_snd_le _).trans (d.close hp (d.inl hs) 0 ⊤)

theorem unstable_small (hp : p ∈ Ω) (hu : ‖u‖ < r) : ‖d.unstable p u‖ ≤ ε := by
  rw [← sub_zero (d.unstable p u)]
  exact (norm_fst_le _).trans (d.close hp (d.inr hu) ⊤ 0)

private theorem slope {f : S → U} (he : 0 ≤ ε) (hs : ‖s‖ < r)
    (h : ∀ x y, ‖x‖ < r → ‖y‖ < r → ‖f x - f y‖ ≤ ε * ‖x - y‖) :
    ‖fderiv ℝ f s‖ ≤ ε :=
  norm_fderiv_le_of_lipschitzOn ℝ (C := ⟨ε, he⟩) (continuous_norm.continuousAt.eventually
    (gt_mem_nhds hs)) (lipschitzOnWith_iff_norm_sub_le.mpr fun _ hx _ hy => h _ _ hx hy)

theorem stable_slope (hp : p ∈ Ω) (hs : ‖s‖ < r) :
    ‖fderiv ℝ (d.stable p) s‖ ≤ ε := by
  refine slope d.he.le hs fun x y hx hy => ?_
  have h := (norm_snd_le _).trans (d.close_sub hp (d.inl hx) (d.inl hy) 0 ⊤)
  change ‖d.stable p x - d.stable p y - 0‖ ≤ _ at h
  rw [sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
  exact h

theorem unstable_slope (hp : p ∈ Ω) (hu : ‖u‖ < r) :
    ‖fderiv ℝ (d.unstable p) u‖ ≤ ε := by
  refine slope d.he.le hu fun x y hx hy => ?_
  have h := (norm_fst_le _).trans (d.close_sub hp (d.inr hx) (d.inr hy) ⊤ 0)
  change ‖d.unstable p x - d.unstable p y - 0‖ ≤ _ at h
  rw [sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
  exact h

theorem stable_zero (hp : p ∈ Ω) (h0 : F p 0 = 0) :
    d.stable p 0 = 0 := by
  change (d.sol (p, 0) (0, ⊤)).2 = _
  rw [d.sol_zero hp h0]
  rfl

theorem unstable_zero (hp : p ∈ Ω) (h0 : F p 0 = 0) :
    d.unstable p 0 = 0 := by
  change (d.sol (p, 0) (⊤, 0)).1 = _
  rw [d.sol_zero hp h0]
  rfl

theorem stable_tangent (hp : p ∈ Ω) (h0 : F p 0 = 0)
    (hT : fderiv ℝ (F p) 0 = A.prodMap B) :
    HasFDerivAt (d.stable p) (0 : S →L[ℝ] U) 0 :=
  ((d.tangent hp h0 hT 0 ⊤).comp (f := fun s => (s, 0)) 0 (hasFDerivAt_prodMk_left ..)).snd

theorem unstable_tangent (hp : p ∈ Ω) (h0 : F p 0 = 0)
    (hT : fderiv ℝ (F p) 0 = A.prodMap B) :
    HasFDerivAt (d.unstable p) (0 : U →L[ℝ] S) 0 :=
  ((d.tangent hp h0 hT ⊤ 0).comp (f := fun u => (0, u)) 0 (hasFDerivAt_prodMk_right ..)).fst

/-! ### Endpoint map -/

/-- Complementary endpoint data. See `path_zero`, `path_last`, `conv_ends`. -/
def ends (n : ℕ) (p : P) (z : X) : X :=
  ((d.sol (p, z) (n, 0)).1, (d.sol (p, z) (0, n)).2)

theorem path_zero (hp : p ∈ Ω) (hz : ‖z‖ < r) (n : ℕ) :
    d.path n p z 0 = (z.1, (d.ends n p z).2) := by
  rw [path, Nat.sub_zero, Nat.cast_zero]
  exact Prod.ext ((d.boundary hp hz).fst _) rfl

theorem path_last (hp : p ∈ Ω) (hz : ‖z‖ < r) (n : ℕ) :
    d.path n p z n = ((d.ends n p z).1, z.2) := by
  rw [path, Nat.sub_self, Nat.cast_zero]
  exact Prod.ext rfl ((d.boundary hp hz).snd _)

theorem path_unique (hp : p ∈ Ω) {n : ℕ} {x : ℕ → X} (hx : Segment (F p) r n x)
    {i : ℕ} (hi : i ≤ n) :
    d.path n p ((x 0).1, (x n).2) i = x i := by
  have hz := mk_norm_lt.mpr
    ⟨(norm_fst_le _).trans_lt (hx.norm _ (Nat.zero_le n)),
     (norm_snd_le _).trans_lt (hx.norm _ le_rfl)⟩
  have h := d.compare hp (d.segment hp hz n) hx hi
  rw [d.path_zero hp hz, d.path_last hp hz] at h
  simp only [sub_self, norm_zero, mul_zero, max_self] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem ends_eq (hp : p ∈ Ω) {n : ℕ} {x : ℕ → X} (hx : Segment (F p) r n x) :
    d.ends n p ((x 0).1, (x n).2) = ((x n).1, (x 0).2) := by
  have h0 := d.path_unique hp hx (Nat.zero_le _)
  have hn := d.path_unique hp hx le_rfl
  rw [path, Nat.sub_zero, Nat.cast_zero] at h0
  rw [path, Nat.sub_self, Nat.cast_zero] at hn
  rw [ends, hn, h0]

theorem cd_ends (hp : p ∈ Ω) (hz : ‖z‖ < r) (n : ℕ) :
    ContDiffAt ℝ k (Function.uncurry (d.ends n)) (p, z) :=
  (d.cd_eval_sol hp hz n 0).fst.prodMk (d.cd_eval_sol hp hz 0 n).snd

theorem ends_rate (hp : p ∈ Ω) (hz : ‖z‖ < r) (n : ℕ) :
    ‖d.ends n p z - (d.unstable p z.2, d.stable p z.1)‖ ≤ q ^ n * (2 * r) := by
  let l (i : ℕ) := d.sol (p, z) (i, ⊤)
  let u (i : ℕ) := d.sol (p, z) (⊤, (n - i : ℕ))
  have hl : Segment (F p) r n l :=
    ⟨fun _ _ => d.bound hp hz _ _, fun i _ => d.left_step hp hz i⟩
  have hu : Segment (F p) r n u := by
    refine ⟨fun _ _ => d.bound hp hz _ _, fun i hi => ?_⟩
    unfold u
    rw [show n - i = n - (i + 1) + 1 by omega, d.right_step hp hz]
  have hl0 : l 0 = (z.1, d.stable p z.1) := d.left hp hz
  have hun : u n = (d.unstable p z.2, z.2) := by
    unfold u
    rw [Nat.sub_self, Nat.cast_zero, d.right hp hz]
  have hseg := d.segment hp hz n
  have hb (x : ℕ → X) (hx : Segment (F p) r n x) (i) (hi : i ≤ n) :
      ‖d.path n p z i - x i‖ ≤ 2 * r :=
    (norm_sub_le ..).trans ((add_le_add (hseg.norm i hi).le (hx.norm i hi).le).trans
      (two_mul _).symm.le)
  have hqn := pow_nonneg d.q_pos.le n
  have hn : 0 ≤ q ^ n * (2 * r) := mul_nonneg hqn (mul_nonneg zero_le_two d.r_pos.le)
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have h := (norm_fst_le _).trans (d.compare hp hseg hu le_rfl)
    rw [d.path_last hp hz, hun, sub_self, norm_zero, mul_zero] at h
    exact h.trans (max_le (mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans (hb u hu 0 (Nat.zero_le _))) hqn) hn)
  · have h := (norm_snd_le _).trans (d.compare hp hseg hl (Nat.zero_le _))
    rw [d.path_zero hp hz, hl0, sub_self, norm_zero, mul_zero, Nat.sub_zero] at h
    exact h.trans (max_le hn (mul_le_mul_of_nonneg_left
      ((norm_snd_le _).trans (hb l hl n le_rfl)) hqn))

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

theorem conv_ends (hp : p ∈ Ω) (hz : ‖z‖ < r) :
    CConv k atTop (p, z) (fun n => Function.uncurry (d.ends n))
      (fun a => (d.unstable a.1 a.2.2, d.stable a.1 a.2.1)) := by
  have ht := ENat.tendsto_natCast_nhds_top
  have hr := d.conv_sol hp hz (b := (⊤, 0)) (ht.prodMk_nhds tendsto_const_nhds)
  have hl := d.conv_sol hp hz (b := (0, ⊤)) (tendsto_const_nhds.prodMk_nhds ht)
  refine (hr.fst.prodMk hl.snd).congr (.of_forall fun _ => rfl) ?_
  filter_upwards [d.params hp hz] with a ha
  rw [d.right ha.1 ha.2, d.left ha.1 ha.2]

end Dwell

/-! ### Existence -/

variable [CompleteSpace P] [CompleteSpace S] [CompleteSpace U]

variable (P) in
/-- Works for any sufficiently small perturbation (no fixed point assumption).
The threshold is independent even of the open parameter set and higher regularity. -/
theorem dwell_perturb (hA : ‖A‖ < q) (hB : ‖B.symm.toContinuousLinearMap‖ < q)
    (hq : q < 1) (hr : 0 < r) (he : 0 < ε) :
    ∃ δ > 0, ∀ {k : ℕ∞ω}, 1 ≤ k → ∀ {Ω : Set P}, IsOpen Ω → ∀ {F : P → X → X},
      (∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ k (Function.uncurry F) (p, x)) →
      (∀ p ∈ Ω, ∀ x, ‖x‖ ≤ r → CBound 1 (fun x => F p x - A.prodMap B x) x δ) →
      Nonempty (Dwell k F A B Ω r q ε) := by
  have hs := sub_pos.mpr hq
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (mul_pos hs hr)
    (lt_min (mul_pos hs he) (sub_pos.mpr (max_lt hA hB))))
  obtain ⟨hδr, hδd⟩ := lt_min_iff.mp hδ'
  refine ⟨δ, hδ, fun {k} hk {Ω} hΩ {F} hf hb =>
    NearLinear.dwell ⟨hk, hΩ, hr, hA, hB, hq, he, hf, ?_, ?_, ?_⟩⟩
  · intro p hp
    have h := (hb p hp 0 (norm_zero.trans_le hr.le)).norm_le
    rw [ContinuousLinearMap.map_zero, sub_zero] at h
    exact h.trans_lt hδr
  · exact fun p hp x hx => (hb p hp x hx).norm_le.trans (lt_min_iff.mp hδd).1.le
  · intro p hp x hx
    have hd := (cd_slice (hf p hp x hx)).differentiableAt (zero_lt_one.trans_le hk).ne'
    have h := (hb p hp x hx).norm_fderiv_le le_rfl
    rw [← (hd.hasFDerivAt.sub (A.prodMap B.toContinuousLinearMap).hasFDerivAt).fderiv]
    exact h.trans hδd.le

private theorem near_sub {D E : Type*} [TopologicalSpace D] [NormedAddCommGroup E]
    {x : D} {f g : D → E} {c : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x = g x) (hc : 0 < c) :
    ∀ᶠ y in 𝓝 x, ‖f y - g y‖ ≤ c :=
  (hf.sub hg).norm.eventually (ge_mem_nhds (by change ‖f x - g x‖ < _; rwa [h, sub_self, norm_zero]))

/-- Dwelling at a hyperbolic fixed point of one of the maps. -/
theorem dwell_local (hk : 1 ≤ k)
    (hA : ‖A‖ < q) (hB : ‖B.symm.toContinuousLinearMap‖ < q) (hq : q < 1)
    {p₀ : P} (hf : ∀ᶠ a in 𝓝 (p₀, 0), ContDiffAt ℝ k (Function.uncurry F) a)
    (h0 : F p₀ 0 = 0) (hT : fderiv ℝ (F p₀) 0 = A.prodMap B)
    {R : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ∃ r, 0 < r ∧ r < R ∧ ∃ Ω : Set P, p₀ ∈ Ω ∧ Nonempty (Dwell k F A B Ω r q ε) := by
  have hs := sub_pos.mpr hq
  let L := A.prodMap B.toContinuousLinearMap
  let c := min ((1 - q) * ε) (q - max ‖A‖ ‖B.symm.toContinuousLinearMap‖)
  have hc : 0 < c := lt_min (mul_pos hs he) (sub_pos.mpr (max_lt hA hB))
  have hv : ∀ᶠ t in 𝓝 (p₀, 0), ‖F t.1 t.2 - L t.2‖ ≤ (1 - q) * ε :=
    near_sub hf.self_of_nhds.continuousAt
      (L.continuous.continuousAt.comp continuousAt_snd)
      (h0.trans L.map_zero.symm) (mul_pos hs he)
  have hd : ∀ᶠ t in 𝓝 (p₀, 0), ‖fderiv ℝ (F t.1) t.2 - L‖ ≤ c :=
    near_sub (cont_partial hf.self_of_nhds hk) continuousAt_const hT hc
  obtain ⟨r, hr, hr', her⟩ := uniform_ball hR (hf.and (hv.and hd))
  have hb : ∀ᶠ p in 𝓝 p₀, ‖F p 0‖ < (1 - q) * r :=
    (hf.self_of_nhds.continuousAt.comp (x := p₀)
        (continuousAt_id.prodMk continuousAt_const)).norm.eventually
      (gt_mem_nhds (by change ‖F p₀ 0‖ < _; rw [h0, norm_zero]; exact mul_pos hs hr))
  obtain ⟨Ω, hsub, hΩ, hp⟩ := mem_nhds_iff.mp (hb.and her)
  exact ⟨r, hr, hr', Ω, hp, NearLinear.dwell ⟨hk, hΩ, hr, hA, hB, hq, he,
    fun _ ha x hx => ((hsub ha).2 x hx).1,
    fun _ ha => (hsub ha).1,
    fun _ ha x hx => ((hsub ha).2 x hx).2.1,
    fun _ ha x hx => ((hsub ha).2 x hx).2.2⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Corner
