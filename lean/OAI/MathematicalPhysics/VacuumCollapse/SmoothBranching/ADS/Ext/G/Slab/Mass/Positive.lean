module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Metric.Primitive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Momentum

/-!
# AF positivity

Finishes the AF positivity proof (reflecting exterior): pointwise
positivity calculation on the artificial fill, and assembly.

We use the polynomial flux `bridge` on the unit ball. Its divergence
plus the Hardy and bubble terms is the density `score` we must show
positive (up to L² errors; with coercivity). We calculate it first
and then give fairly elementary square estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Metric.UnitBall
open scoped TensorRing.Gen

/-! ## The derivative of G -/

/-- Tracefree-source part in the Hessian inversion. -/
def twist (F : Ten) : Ten :=
  fun k => Matrix.of fun i j => (F i j k + F j i k - F k i j) / 2

def reach (F : Ten) (x : X3) : M3 :=
  Matrix.of fun i j => ∑ k, x k * twist F k i j

def spinPart (x h : X3) : M3 :=
  Matrix.of fun i j => (x i * h j - x j * h i - (1 : M3) i j * (x ⬝ᵥ h)) / 2

def A (Y : X3 → X3) (x : X3) : M3 := reach (D (T₀ Y) x) x

section
variable {Y : X3 → X3} (k : Test Set.univ Y)
include k

theorem DG (x : X3) :
    Matrix.of (D (G₀ Y) x) = T₀ Y x + A Y x + spinPart x (D (s₀ Y) x) := by
  apply usingStencil Set.univ (G₀ Y)
  · unfold G₀ dotProduct; stencil [k, (stencil_s₀ k).test]
  intro l
  rw [l.eval trivial, curv_Y k]
  have e := join₀ Y x
  -- First-derivative symmetric part
  have p (i j) := congrFun (congrArg (fun B : M3 => B i) e) j
  ext i j
  m_simp [invert, A, reach, twist, spinPart]
  m_simp [shear] at p
  linear_combination (norm := tensor_ring!) -(p i j)

theorem div_G (x : X3) :
    div3 (G₀ Y) x = (x ⬝ᵥ d Y x) - 3 / 2 * (x ⬝ᵥ D (s₀ Y) x) := by
  change ∑ i, Matrix.of (D (G₀ Y) x) i i = _
  rw [DG k]
  m_simp [A, reach, twist, spinPart, ↓reduceIte]
  tensor_ring! [T_trace Y x, DT_trace k x, DT_contract (Y:=Y) x]

theorem stress_Z (x : X3) :
    mdot (T₀ Y x) (Matrix.of (D (Z Y) x)) = -(x ⬝ᵥ nail Y x) / 2 := by
  rw [show Z Y = _ from funext (Z_eq Y)]
  apply usingStencil Set.univ (fun x => Y x - fun j => ∑ i, x i * D Y x i j)
  · stencil [k]
  intro l
  rw [l.eval trivial, curv_Y k]
  m_simp [invert, nail]
  tensor_ring! [T_trace Y x, T_sym Y x, DT_sym k x]

end

/-! ## Divergence calculation -/

def Dcoef (x : X3) : ℝ :=
  (1 + Q)^2 - b x * (-1 + 3 * α + Q^2 * (2 + 6 * vv x))

def Bcoef (x : X3) : ℝ := 4 * α + Q^2 * (8 - 4 * vv x)

section
variable (Y : X3 → X3)

/-- Coefficient of all d errors in the divergence. -/
def offset (x : X3) : X3 :=
  P x • ((2:ℝ)⁻¹ • D (s₀ Y) x - d Y x) + (2 * κ) • H Y x -
    (2:ℝ)⁻¹ • D (m Y) x + (4 * r Y x) • x + v Y x

variable {Y} (k : Test Set.univ Y)
include k

private theorem stress_v (x : X3) :
    mdot (T₀ Y x) (Matrix.of (D (v Y) x)) =
      -(α * (D (s₀ Y) x ⬝ᵥ H Y x)) - Q^2 * (x ⬝ᵥ nail Y x) -
      γ * (G₀ Y x ⬝ᵥ H Y x) +
      γ * b x / 2 * mdot (T₀ Y x) (Matrix.of (D (G₀ Y) x)) := by
  apply usingStencil Set.univ (v Y)
  · unfold v
    stencil [(stencil_s₀ k).test, test_Z k, b_stencil, test_G₀ k]
  intro h
  rw [h.eval trivial]
  have e := stress_Z k x
  m_simp [] at e
  m_simp [H]
  tensor_ring! [e, T_trace Y x, T_sym Y x]

private theorem div_bridge_pre (x : X3) :
    div3 (bridge Y) x =
      -- d errors
      (d Y x ⬝ᵥ offset Y x) +
      -- peel and v contributions
      P x / 2 * tt (D (T₀ Y) x) -
      (κ + Q^2) * (x ⬝ᵥ nail Y x) -
      (κ + α) * (D (s₀ Y) x ⬝ᵥ H Y x) -
      γ * (G₀ Y x ⬝ᵥ H Y x) +
      γ * b x / 2 * mdot (T₀ Y x) (Matrix.of (D (G₀ Y) x)) +
      -- m w, s² x, 4r G
      3 * s₀ Y x ^ 2 +
      ((D (m Y) x ⬝ᵥ D (s₀ Y) x) +
        (2 * s₀ Y x - 6 * r Y x) * (x ⬝ᵥ D (s₀ Y) x) +
        4 * (G₀ Y x ⬝ᵥ D (r Y) x)) := by
  have p : Stencil Set.univ P false (fun x i => -(2 * κ * x i)) := by
    apply change_grad
    · unfold P; stencil [b_stencil]
    intros
    tensor_ring!
  apply usingStencil Set.univ (bridge Y)
  · unfold bridge Matrix.mulVec dotProduct
    stencil [p, test_peel k, (m_stencil k).test, test_w k, (stencil_s₀ k).test,
      (r_stencil k).test, test_G₀ k, (stencil_T₀ k).test, test_v k]
  intro l
  rw [div3, l.eval trivial]
  have e := stress_v k x
  have p := div_peel k x
  have w0 := div_w k x
  have g := div_G k x
  m_simp [div3, vv, H] at e p w0 g
  m_simp [offset, H, peel, w, ↓reduceIte]
  tensor_ring! [w0, p, g, e, T_sym Y x, DT_contract (Y:=Y) x]

private theorem middle (x : X3) :
    (D (m Y) x ⬝ᵥ D (s₀ Y) x) +
      (2 * s₀ Y x - 6 * r Y x) * (x ⬝ᵥ D (s₀ Y) x) +
      4 * (G₀ Y x ⬝ᵥ D (r Y) x) =
      Dcoef x * vv (D (s₀ Y) x) +
      Bcoef x * (G₀ Y x ⬝ᵥ D (s₀ Y) x) - 16 * Q^2 * vv (G₀ Y x) := by
  rw [(m_stencil k).eval trivial, (r_stencil k).eval trivial]
  m_simp [Dcoef, Bcoef, vv, b, α]
  tensor_ring!

private theorem mm_DG (x : X3) :
    mm (Matrix.of (D (G₀ Y) x)) =
      mm (T₀ Y x) + 2 * mdot (T₀ Y x) (A Y x) + mm (A Y x) +
      mm (spinPart x (D (s₀ Y) x)) -
      (x ⬝ᵥ D (s₀ Y) x) * (x ⬝ᵥ d Y x) := by
  have s (i j) : A Y x i j = A Y x j i := by
    m_simp [A, reach, twist]
    tensor_ring! [DT_sym k x]
  have t : ∑ i, A Y x i i = ∑ i, x i * d Y x i := by
    m_simp [A, reach, twist]
    tensor_ring! [DT_trace k x, DT_contract (Y:=Y) x]
  rw [DG k]
  m_simp [mm, spinPart]
  tensor_ring! [s, t, T_sym Y x, T_trace Y x]

private theorem mdot_DG (x : X3) :
    mdot (T₀ Y x) (Matrix.of (D (G₀ Y) x)) =
      mm (T₀ Y x) + mdot (T₀ Y x) (A Y x) := by
  rw [DG k]
  m_simp [mm, spinPart]
  tensor_ring! [T_sym Y x, T_trace Y x]

end

def debt (Y : X3 → X3) (x : X3) : ℝ :=
  (d Y x ⬝ᵥ offset Y x) +
  K * b x / 2 * (x ⬝ᵥ D (s₀ Y) x) * (x ⬝ᵥ d Y x)

/-- Expanded score, dropping the error against the approximate equation. -/
def form (x : X3) (s : ℝ) (T : M3) (F : Ten) (h G : X3) : ℝ :=
  let H := T.mulVec x
  let a := reach F x
  3 * s ^ 2 +
  P x / 2 * tt F +
  (6 / 5 - 23 / 40 * b x) * mm T - 2 * b x * mdot T a +
  Dcoef x * vv h +
  (K - 16 * Q^2) * vv G +
  Bcoef x * (G ⬝ᵥ h) - γ * (G ⬝ᵥ H) - (κ + α) * (h ⬝ᵥ H) -
  K * b x / 2 * (mm a + mm (spinPart x h))

theorem score_eq {Y} (k : Test Set.univ Y) (x : X3) :
    score Y x = form x (s₀ Y x) (T₀ Y x) (D (T₀ Y) x) (D (s₀ Y) x) (G₀ Y x) +
      debt Y x := by
  rw [score, div_bridge_pre k, middle k, mdot_DG k, mm_DG k]
  unfold form A debt H K κ γ
  dsimp only
  tensor_ring!

/-! ## Square estimates -/

private theorem twist_le (F : Ten) (s : ∀ k i j, F k i j = F k j i) :
    tt (twist F) ≤ tt F := by
  rw [← sub_nonneg]
  refine (div_nonneg (tt_nonneg (F + twist F)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  m_simp [tt, td, twist]
  tensor_ring! [s]

theorem reach_le (F : Ten) (s : ∀ k i j, F k i j = F k j i) (x : X3) :
    mm (reach F x) ≤ vv x * tt F := by
  have h (i j) : reach F x i j * reach F x i j ≤ vv x * vv (fun k => twist F k i j) := by
    have p := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun k => twist F k i j)
    simp only [sq] at p
    exact p
  calc
    _ ≤ ∑ i, ∑ j, vv x * vv (fun k => twist F k i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = vv x * tt (twist F) := by
      m_simp [vv, tt, td]
      tensor_ring!
    _ ≤ _ := mul_le_mul_of_nonneg_left (twist_le F s) (vv_nonneg _)

theorem spin_le (x h : X3) :
    mm (spinPart x h) ≤ 3 / 4 * vv x * vv h := by
  rw [← sub_nonneg]
  let a := Matrix.of fun i j => x i * h j - x j * h i
  refine (div_nonneg (mm_nonneg a) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  m_simp [a, mm, vv, spinPart]
  tensor_ring!

private theorem mix_A (T a : M3) (b : ℝ) :
    2 * b * mdot T a ≤ 3 / 5 * mm T + 5 / 3 * b^2 * mm a := by
  rw [← sub_nonneg]
  refine (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/5)
    (mm_nonneg (T - (5 / 3 * b) • a))).trans_eq ?_
  m_simp [mm]
  tensor_ring!

private theorem mix_G (G h H : X3) (B : ℝ) :
    -(5 / 34 * B^2 * vv h) + B / 2 * (h ⬝ᵥ H) - γ / 4 * vv H ≤
      γ * vv G + B * (G ⬝ᵥ h) - γ * (G ⬝ᵥ H) := by
  rw [← sub_nonneg]
  refine (mul_nonneg (by norm_num : (0:ℝ) ≤ 17/10)
    (vv_nonneg (G + (5 / 17 * B) • h - (2:ℝ)⁻¹ • H))).trans_eq ?_
  m_simp [vv, γ]
  tensor_ring!

private theorem mix_H (H h : X3) (c : ℝ) :
    -(5 / 2 * c^2 * vv h) - 1 / 10 * vv H ≤ c * (h ⬝ᵥ H) := by
  rw [← sub_nonneg]
  refine (div_nonneg (vv_nonneg (H + (5*c) • h)) (by norm_num : (0:ℝ) ≤ 10)).trans_eq ?_
  m_simp [vv]
  tensor_ring!

/-! ### Scalar margins -/

private theorem q_sq : 0.0717 ≤ Q^2 ∧ Q^2 ≤ 0.0718 := by
  obtain ⟨_, _⟩ := Q_window
  constructor <;> nlinarith

section
variable {x : X3} (hx : vv x ≤ 1)
include hx

private theorem F_margin :
    1/1000 ≤ P x / 2 - (K * b x / 2 + 5 / 3 * b x ^ 2) * vv x := by
  have e := mul_nonneg (sq_nonneg (1 - vv x - 2/3))
    (show 0 ≤ 1 - vv x + 1/3 by linarith)
  unfold P b K κ
  linarith only [e, q_sq.2, sq_nonneg (1 - vv x - 0.38), sub_nonneg.mpr hx,
    mul_le_mul_of_nonneg_right q_sq.2 (sub_nonneg.mpr hx)]

private theorem B_sq : Bcoef x ^ 2 ≤ (2.44 - 0.28 * vv x)^2 := by
  have n := vv_nonneg x
  obtain ⟨l, r⟩ := Q_window
  unfold Bcoef α
  gcongr
  · linarith only [l, q_sq.1, q_sq.2, mul_le_mul_of_nonneg_left hx (sq_nonneg Q)]
  · linarith only [r, q_sq.2, mul_le_mul_of_nonneg_right q_sq.1 n, n]

private theorem cross : (Bcoef x / 2 - κ - α)^2 ≤ 0.13 ^ 2 := by
  unfold Bcoef κ α
  obtain ⟨l, r⟩ := Q_window
  apply sq_le_sq'
  · linarith only [l, q_sq.1, mul_le_mul_of_nonneg_left hx (sq_nonneg Q)]
  · linarith only [r, q_sq.2, mul_nonneg (sq_nonneg Q) (vv_nonneg x)]

private theorem h_margin :
    1/1000 ≤ Dcoef x - K * b x / 2 * (3 / 4 * vv x) -
      5 / 34 * Bcoef x ^ 2 - 5 / 2 * (Bcoef x / 2 - κ - α)^2 := by
  have p : -1 + 3 * α + Q ^ 2 * (2 + 6 * vv x) ≤ 0.55 + 0.44 * vv x := by
    unfold α
    linarith only [Q_window.2, q_sq.1, mul_le_mul_of_nonneg_right q_sq.2 (vv_nonneg x), vv_nonneg x]
  unfold Dcoef b K
  linarith only [Q_window.1, q_sq.1, mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hx),
    B_sq hx, cross hx, sq_nonneg (vv x - 0.26), vv_nonneg x]

end

def sumSq (s : ℝ) (T : M3) (F : Ten) (h G : X3) : ℝ :=
  (s^2 + mm T + tt F + vv h + vv G) / 1000

theorem form_lower (x : X3) (s : ℝ) (T : M3) (F : Ten) (h G : X3)
    (hx : vv x ≤ 1) (sym : ∀ k i j, F k i j = F k j i) :
    sumSq s T F h G ≤ form x s T F h G := by
  have kv : 0 ≤ K * b x / 2 :=
    div_nonneg (mul_nonneg (by unfold K; positivity) (sub_nonneg.mpr hx)) (by norm_num)
  have I := mul_le_mul_of_nonneg_left (spin_le x h) kv
  have II := mix_A T (reach F x) (b x)
  have III := mul_le_mul_of_nonneg_left (reach_le F sym x)
    (add_nonneg kv (show 0 ≤ 5 / 3 * b x ^ 2 by positivity))
  have IV := mix_G G h (T.mulVec x) (Bcoef x)
  have V := mix_H (T.mulVec x) h (Bcoef x / 2 - κ - α)
  have VI := mul_le_mul_of_nonneg_left (mv_sq T x)
    (show 0 ≤ γ/4 + 1/10 by unfold γ; positivity)
  have tm : 1/1000 ≤ 6/5 - 23/40*b x - 3/5 - (γ/4 + 1/10)*vv x := by
    unfold b γ; linarith only [vv_nonneg x]
  have gm : 1/1000 ≤ K - 16*Q^2 - γ := by
    unfold K γ; linarith only [q_sq.2]
  have f := mul_le_mul_of_nonneg_right (F_margin hx) (tt_nonneg F)
  have p := mul_le_mul_of_nonneg_right (h_margin hx) (vv_nonneg h)
  have t := mul_le_mul_of_nonneg_right tm (mm_nonneg T)
  have g := mul_le_mul_of_nonneg_right gm (vv_nonneg G)
  dsimp only [form, sumSq]
  linear_combination I + II + III + IV + V + VI + f + p + t + g + (2999/1000) * sq_nonneg s

/-! ## Paying a unit spot -/

section
open scoped Ultra.Grow
variable {Y : Hy (X3 → X3)} {x : Hy X3} {t : Hy ℝ} (s : Spot Y x t)
include s

private theorem bound :
    (‖x‖ ≲ 1) ∧ (b x ≲ 1) ∧ (vv x ≲ 1) ∧ (‖H Y x‖ ≲ t) := by
  unfold b H
  ugrow [vv_size x, s.unit, mulVec_bound (T₀ Y x) x, s.size.1]

private theorem r_bound : r Y x ≲ t := by
  have e := Ev.of_forall (ell_eq Y x)
  unfold r
  ugrow [e, bound s, s.size, dotX.bound x (G₀ Y x), dotX.bound x (H Y x)]

private theorem dm_bound : ‖D (m Y) x‖ ≲ t := by
  have g := s.test.mono fun k => (r_stencil k).eval (Set.mem_univ x)
  have h : ‖D (r Y) x‖ ≲ t := by slab_bound [g, bound s, s.size]
  slab_bound [h, r_bound s, s.size, bound s,
    s.test.mono fun k => (m_stencil k).eval (Set.mem_univ x)]

private theorem debt_small : debt Y x ≺₀ t^2 := by
  have o : ‖offset Y x‖ ≲ t := by
    unfold offset v Z P
    vgrow [s.size, s.div, dm_bound s, r_bound s, bound s]
  unfold debt
  ugrow [dotX.bound (d Y x) (offset Y x), dotX.bound x (D (s₀ Y) x),
    dotX.bound x (d Y x), o, s.div, s.size.2.2.2.1, bound s]

theorem pay : Yield t (score Y x) (Meets Y x t) := by
  refine Yield.of_error
    (sumSq (s₀ Y x) (T₀ Y x) (D (T₀ Y) x) (D (s₀ Y) x) (G₀ Y x))
    _ ?_ (debt_small s) (Yield.of_nonneg ?_ ?_)
  · filter_upwards [s.test, s.unit] with i k u
    rw [score_eq k]
    gcongr
    exact form_lower _ _ _ _ _ _ u (DT_sym k _)
  · unfold sumSq
    ugrow [(mm_size (T₀ Y x)).2, (tt_size (D (T₀ Y) x)).2, (vv_size (D (s₀ Y) x)).2,
      (vv_size (G₀ Y x)).2]
  · intro h
    unfold sumSq at h
    unfold Meets
    ugrow [h, mm_size (T₀ Y x), tt_size (D (T₀ Y) x), vv_size (D (s₀ Y) x), vv_size (G₀ Y x)]

end

end Metric.UnitBall

theorem provide : Theory :=
  Frame.criterion fun h => Frame.restore h
    (Momentum.bill h)
    (Metric.audited (Metric.UnitBall.criterion Metric.UnitBall.pay) h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Slab.Mass.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass
