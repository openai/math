module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Data

/-!
# Momentum positivity on Schwarzschild

The momentum part of the AF test in the reflecting exterior construction.

In the exterior we subtract off the perturbation due to varying the
time slice by a gauge field. We do it by an explicit shift test and
completion of squares. The subtracted energy is a divergence, so we
must account very carefully for its flux at the artificial fill.
The sign argument there also removes possible harmonic modes in the fill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Momentum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped TensorRing.Gen Ultra.Grow

/-! ## Radial fields -/

def U (x : X3) : ℝ := (ψ x)⁻¹
/-- Static lapse. -/
def N (x : X3) : ℝ := 2 * U x - 1
/-- Minus radial log derivative of ψ on shell. -/
def d (x : X3) : ℝ := (1 - N x) * ρ x / 2
def W (x : X3) : ℝ := 1 - μ x ^ 2
def L (x : X3) : ℝ := U x ^ 4

theorem cancelU (x : X3) : ψ x * U x = 1 := mul_inv_cancel₀ (ψ_pos _).ne'

theorem W_bounds (x : X3) : 3/4 ≤ W x ∧ W x ≤ 1 := by
  unfold W
  constructor <;> nlinarith [μ_pos x, μ_le x]

theorem W_eq (x : X3) : W x = N x * ψ x ^ 2 := by
  rw [W, N, show μ x = ψ x - 1 by rw [ψ_eq]; ring]
  tensor_ring [cancelU x]

theorem d_eq (x : X3) : ψ x * d x = μ x * ρ x := by
  rw [d, N, show μ x = ψ x - 1 by rw [ψ_eq]; ring]
  tensor_ring [cancelU x]

theorem ψ_shell : Stencil shell ψ false (fun x i => -(ψ x * d x * n x i)) :=
  change_grad ψ_stencil (fun x _ i => by rw [d_eq]; m_simp [β]; ring)

theorem smooth_U : ContDiff ℝ ∞ U := smooth_ψ.inv (fun _ => (ψ_pos _).ne')
theorem smooth_N : ContDiff ℝ ∞ N := (contDiff_const.mul smooth_U).sub contDiff_const
theorem smooth_d : ContDiff ℝ ∞ d := ((contDiff_const.sub smooth_N).mul smooth_ρ).div_const _

theorem smooth_W : ContDiff ℝ ∞ W := contDiff_const.sub (smooth_μ.pow 2)
theorem smooth_L : ContDiff ℝ ∞ L := smooth_U.pow 4

theorem U_shell : Stencil shell U false (fun x i => U x * d x * n x i) :=
  change_grad (ψ_shell.inv (fun _ _ => (ψ_pos _).ne')) (fun x _ i => by
    rw [← inv_pow]
    change -(U x ^ 2) * _ = _
    tensor_ring [cancelU x])

theorem N_shell : Stencil shell N false (fun x i => d x * (1 + N x) * n x i) := by
  apply change_grad
  · unfold N; stencil [U_shell]
  intro x _ i
  rw [N]; ring

theorem d_shell : Stencil shell d false
    (fun x i => -(ρ x * (3 + N x) / 2 * d x * n x i)) := by
  apply change_grad
  · unfold d; stencil [N_shell, ρ_stencil]
  intro x _ i
  rw [d]
  tensor_ring

theorem L_shell : Stencil shell L false (fun x i => 4 * L x * d x * n x i) := by
  rw [show L = fun x => (U x ^ 2) ^ 2 from funext fun x => by rw [L]; ring]
  exact change_grad U_shell.square.square (fun _ _ _ => by ring)

theorem size (x : Hy X3) :
    (U x ≐ 1) ∧ (N x ≲ 1) ∧ (d x ≲ 1 / R x) ∧ (L x ≐ 1) ∧ (W x ≐ 1) := by
  have w : W x ≐ 1 := by ugrow [Ev.of_forall (W_bounds x)]
  unfold L d N U
  ugrow [geom x, radial x, w]

/-! ## Exterior formulas

We write `v` for the time gauging field,
`t=v/r`, `h=n·Dv`. The symmetric tensor `M` gives both the
correction we add in completing the momentum square and
the strain of our shift test.
-/

section
variable (v : X3 → ℝ)

def H (x : X3) : M3 := D (D v) x
def t (x : X3) : ℝ := ρ x * v x
def h (x : X3) : ℝ := n x ⬝ᵥ D v x
def J (x : X3) : X3 :=
  N x • D v x + ((N x - 1) * t v x / 2) • n x

def X₀ (x : X3) : X3 := (-2 * L x * U x) • J v x
/-- Shift test. -/
def X : X3 → X3 := switchOn (X₀ v)

def C (x : X3) : M3 :=
  Matrix.of fun i j => 3 * (n x i * D v x j + n x j * D v x i) -
    2 * h v x * (1 : M3) i j +
    t v x * (3 * n x i * n x j - (1 : M3) i j)

def M (x : X3) : M3 := H v x + d x • C v x

def A (x : X3) : M3 := (U x ^ 3) • M v x

/-- Leading part of divergence certificate. -/
def F₀ (x : X3) : X3 :=
  (H v x).mulVec (D v x) - lap v x • D v x

def B (x : X3) : X3 :=
  ((3 * N x - 1) * (D v x ⬝ᵥ D v x) +
    6 * N x * h v x * t v x + (N x - 1) * t v x ^ 2) • n x +
  ((1 + N x) * h v x - 2 * N x * t v x) • D v x

def F (x : X3) : X3 :=
  L x • (N x • F₀ v x + d x • B v x)

variable {x : X3}

set_option backward.isDefEq.respectTransparency.types false in
theorem tr_M (hx : x ∈ shell) : (M v x).trace = lap v x := by
  m_simp [M, H, lap, C, h, ↓reduceIte]
  tensor_ring! [n_sq hx]

end

section
variable {v : X3 → ℝ} (k : Test Set.univ v) {x : X3}
include k

theorem H_symm (x : X3) (i j) : H v x i j = H v x j i :=
  D_comm k.smooth.contDiffAt i j

theorem test_t : Test Set.univ (t v) := by unfold t; stencil [k, smooth_ρ]
theorem test_h : Test Set.univ (h v) := by unfold h dotProduct; stencil [k, smooth_n]
theorem test_J : Test Set.univ (J v) := by
  unfold J; stencil [k, test_t k, smooth_N, smooth_n]
theorem test_X₀ : Test Set.univ (X₀ v) := by
  unfold X₀; stencil [test_J k, smooth_U, smooth_L]
theorem test_X : Test shell (X v) := switch_test (test_X₀ k)

theorem t_shell : Stencil shell (t v) false
    (fun x i => ρ x * (D v x i - n x i * t v x)) := by
  apply change_grad
  · unfold t; stencil [k.smooth, ρ_stencil]
  intro z _ i; rw [t]; ring

theorem J_shell : Stencil shell (J v) false (fun x i j =>
    N x * H v x i j + d x * ((1 + N x) * n x i * D v x j - n x j * D v x i +
      ((5 + N x) / 2 * n x i * n x j - (1 : M3) i j) * t v x)) := by
  apply change_grad
  · unfold J; stencil [k.smooth, t_shell k, n_stencil, N_shell]
  intro z _ i
  ext j
  m_simp [d, H]
  tensor_ring!

theorem X₀_shell : Stencil shell (X₀ v) false (fun x i =>
    (-2 * L x * U x) • (D (J v) x i + (5 * d x * n x i) • J v x)) := by
  apply change_grad
  · unfold X₀; stencil [(test_J k).smooth, L_shell, U_shell]
  intro z _ i; ext j
  m_simp []
  ring

omit k in
private theorem log_ψ (w : X3) (hx : x ∈ shell) :
    (w ⬝ᵥ D ψ x) / ψ x = -(d x * (w ⬝ᵥ n x)) := by
  rw [ψ_shell.eval hx, div_eq_iff (ψ_pos x).ne']
  m_simp []
  tensor_ring!

/-- The strain of the shift gives the correction tensor. -/
theorem strain_X (hx : x ∈ far) :
    strainFlat ψ (X v) x = (-4 * L x * U x * N x) • M v x := by
  have s := far_sub hx
  have e : X v =ᶠ[𝓝 x] X₀ v := switch_far _ hx
  rw [strainFlat, D_congr e, e.self_of_nhds, log_ψ _ s,
    (X₀_shell k).eval s, (J_shell k).eval s]
  ext i j
  m_simp [X₀, J, M, C, h]
  tensor_ring! [n_sq s, H_symm k x]

end

/-! ### Divergence identity -/

section
variable {v : X3 → ℝ} (k : Test Set.univ v) {x : X3}
include k

theorem test_F₀ : Test Set.univ (F₀ v) := by
  unfold F₀ lap H Matrix.mulVec dotProduct
  stencil [k]

theorem div_F₀ (x : X3) :
    div3 (F₀ v) x = mdot (H v x) (H v x) - (lap v x)^2 := by
  apply usingStencil Set.univ (F₀ v)
  · unfold F₀ lap H Matrix.mulVec dotProduct
    stencil [k]
  intro s
  rw [div3, s.eval trivial]
  m_simp [lap, H]
  tensor_ring! [D_last k.fine x, fun i j l => congrFun (D_comm (x := x) k.der.smooth.contDiffAt i j) l]

theorem test_B : Test Set.univ (B v) := by
  unfold B dotProduct
  stencil [k, test_t k, test_h k, smooth_N, smooth_n]

theorem test_F : Test Set.univ (F v) := by
  unfold F
  stencil [test_B k, test_F₀ k, smooth_N, smooth_L, smooth_d]

private theorem balance (hx : x ∈ shell) :
    div3 (B v) x +
      (4 * d x - ρ x * (3 + N x) / 2) * (n x ⬝ᵥ B v x) +
      (5 * N x + 1) * (n x ⬝ᵥ F₀ v x) =
    N x * (2 * mdot (H v x) (C v x) + d x * mdot (C v x) (C v x)) := by
  apply usingStencil shell (B v)
  · unfold B h dotProduct
    stencil [k.smooth, n_stencil, N_shell, t_shell k]
  intro s
  rw [div3, s.eval hx]
  m_simp [B, F₀, H, lap, h, C, d, ↓reduceIte]
  tensor_ring! [n_sq hx, D_comm (x := x) k.smooth.contDiffAt]

private theorem div_F_aux (hx : x ∈ shell) :
    div3 (F v) x = L x * N x * (mdot (M v x) (M v x) - lap v x ^ 2) := by
  calc
    _ = L x * (N x * div3 (F₀ v) x +
        d x * (div3 (B v) x +
          (4 * d x - ρ x * (3 + N x) / 2) * (n x ⬝ᵥ B v x) +
          (5 * N x + 1) * (n x ⬝ᵥ F₀ v x))) := by
      apply usingStencil shell (F v)
      · unfold F
        stencil [N_shell, L_shell, d_shell, (test_B k).smooth, (test_F₀ k).smooth]
      intro s
      rw [div3, s.eval hx]
      m_simp [div3]
      tensor_ring!
    _ = _ := by
      rw [balance k hx, div_F₀ k]
      m_simp [M]
      tensor_ring!

def deWitt (P : M3) : ℝ := mdot P P - P.trace ^ 2

/-- Divergence certificate for the subtracted energy. -/
theorem div_F (hx : x ∈ shell) :
    div3 (F v) x = W x * deWitt (A v x) := by
  rw [div_F_aux k hx, W_eq, L, deWitt, A, Matrix.trace_smul, tr_M v hx]
  m_simp []
  tensor_ring! [cancelU x]

end

/-! ### Exterior completion of squares -/

def flip (P : M3) : M3 := P - (P.trace / 2) • (1 : M3)

def corrected (a : Frame) (x : X3) : M3 :=
  flip (a.p x) + A a.v x

def kin (a : Frame) (x : X3) : ℝ :=
  2 * W x * (mdot (a.p x) (a.p x) - (a.p x).trace ^ 2 / 2)

def work (a : Frame) (x : X3) : ℝ :=
  ψ x ^ 4 * mdot (a.p x) (strainFlat ψ (X a.v) x)

def density (a : Frame) (x : X3) : ℝ := kin a x - work a x

section
variable {a : Frame} (g : a.Good) {x : X3}

theorem trace_corrected (hx : x ∈ shell) :
    (corrected a x).trace =
      U x ^ 3 * (lap a.v x - ψ x ^ 3 * (a.p x).trace / 2) := by
  rw [corrected, Matrix.trace_add, A, Matrix.trace_smul, tr_M _ hx]
  m_simp [flip, ↓reduceIte]
  tensor_ring! [cancelU x]

include g

theorem completion (hx : x ∈ far) :
    density a x + 2 * div3 (F a.v) x = 2 * W x * deWitt (corrected a x) := by
  rw [div_F g.v (far_sub hx), density, kin, work, strain_X g.v hx, W_eq, L]
  m_simp [deWitt, corrected, flip, A, ↓reduceIte]
  tensor_ring! [cancelU x]

theorem base_cap : Cap (density a) (a.momentValue (X a.v)) := by
  have p : Test Set.univ a.p := g.p.mono (Set.subset_univ _)
  have test_kin : Test Set.univ (kin a) := by
    unfold kin
    m_simp []
    stencil [p, smooth_W]
  have test_work : Test Set.univ (work a) := by
    have i : ContDiff ℝ ∞ (fun x => (ψ x)⁻¹) := smooth_U
    unfold work
    m_simp [strainFlat, div_eq_mul_inv]
    stencil [p, (test_X g.v).mono (Set.subset_univ _), smooth_ψ, i, smooth_ψ.pow 4]
  have e : kinetic a.u = ∫ x, kin a x := by
    unfold kinetic
    refine integral_congr_ae (.of_forall fun z => ?_)
    change 2 * _ * (mdot (a.p z) (a.p z) - (a.p z).trace ^ 2 / 2) = _
    rw [kin, W]
    by_cases hz : z ∈ far
    · rw [μ_q (far_sub hz)]
    · simp [g.p.eq_zero hz, mdot]
  rw [Frame.momentValue, e]
  change Cap _ ((∫ x, kin a x) - ∫ x, work a x)
  rw [←integral_sub test_kin.integrable test_work.integrable]
  exact Cap.of_integrable (test_kin.sub' test_work).integrable

end

/-! ## Filling the flux

The exterior divergence alone cannot be discarded: its inner
normal flux costs a boundary term. We extend a lower radial flux
as a (different) current in the fill. The cost involving the
undifferentiated gauge field `v` is paid for using bubble Poincaré. -/

def Ne := 2 * (1 + Q)⁻¹ - 1
def Le := ((1 + Q)⁻¹)^4
def de := (1 - Ne) * edge⁻¹ / 2
def c₁ := 4 * Ne * de * edge⁻¹
def c₂ := de * (1 - Ne) * edge⁻¹ ^ 3

theorem Le_pos : 0 < Le := by
  have : 0 < Q := by linarith [Q_window.1]
  unfold Le
  positivity

private theorem windows : 0.577 ≤ Ne ∧ 0 ≤ de ∧
    0.13 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₂ ≤ 0.008 := by
  obtain ⟨ql, qu⟩ := Q_window
  have p : 0 < Q := by linarith
  have n₁ : 0.577 ≤ Ne := by unfold Ne; field_simp; linarith
  have n₂ : Ne ≤ 0.578 := by unfold Ne; field_simp; linarith
  have np : 0 ≤ Ne := by linarith
  have r : 0 ≤ 1 - Ne := by linarith
  rw [Q] at ql qu
  have el : 0.535 ≤ edge⁻¹ := by linarith
  have eu : edge⁻¹ ≤ 0.536 := by linarith
  have dl : 0.112 ≤ de := by
    unfold de
    nlinarith only [n₂, el]
  have du : de ≤ 0.114 := by
    unfold de
    nlinarith only [n₁, r, eu]
  have ep := edge_pos
  have dp : 0 ≤ de := (by norm_num : (0:ℝ) ≤ 0.112).trans dl
  unfold c₁ c₂
  refine ⟨n₁, dp, ?_, by positivity, ?_⟩
  · apply le_trans (b := 4 * 0.577 * 0.112 * 0.535) (by norm_num)
    gcongr
  · apply le_trans (b := 0.114 * (1 - 0.577) * 0.536 ^ 3) _ (by norm_num)
    gcongr

def inner (v : X3 → ℝ) (x : X3) : X3 :=
  Le • (Ne • F₀ v x +
    (c₁ * v x) • D v x - (c₂ * v x ^ 2) • x)

section
variable (v : X3 → ℝ) {x : X3}

theorem interface (hx : rad x = edge) :
    x ⬝ᵥ inner v x ≤ x ⬝ᵥ F v x := by
  suffices s : n x ⬝ᵥ inner v x ≤ n x ⬝ᵥ F v x by
    rw [n, smul_dotProduct, smul_dotProduct] at s
    exact le_of_mul_le_mul_left s (ρ_pos _)
  have nr : ∑ i, n x i * x i = edge := by
    change n x ⬝ᵥ x = edge
    rw [n, smul_dotProduct, ←rad_sq, ρ_edge hx, hx, smul_eq_mul]
    field_simp [edge_pos.ne']
  have l : L x = Le := by rw [L, U, ψ_eq, μ_edge hx]; rfl
  have m : N x = Ne := by rw [N, U, ψ_eq, μ_edge hx]; rfl
  have d' : d x = de := by rw [d, m, ρ_edge hx]; rfl
  rw [←sub_nonneg]
  calc
    0 ≤ Le * de * ((3 * Ne - 1) * (D v x ⬝ᵥ D v x) + (1 + Ne) * h v x ^ 2) := by
      have a : 0 ≤ 3 * Ne - 1 := by linarith only [windows.1]
      have b : 0 ≤ 1 + Ne := by linarith only [windows.1]
      have g := dotX.nonneg (D v x)
      have lp := Le_pos
      have dp := windows.2.1
      positivity
    _ = _ := by
      m_simp [F, inner, B, c₁, c₂, h, t, l, m, d', ρ_edge hx]
      tensor_ring! [nr, n_sq (far_sub (outer_far hx.ge)), mul_inv_cancel₀ edge_pos.ne']

variable {v} (k : Test Set.univ v)
include k

theorem test_inner : Test Set.univ (inner v) := by
  unfold inner; stencil [test_F₀ k, k]

theorem div_inner (x : X3) :
    div3 (inner v) x =
      Le * (Ne * div3 (F₀ v) x + c₁ * ((D v x ⬝ᵥ D v x) + v x * lap v x) -
        c₂ * (3 * v x ^ 2 + 2 * v x * (x ⬝ᵥ D v x))) := by
  apply usingStencil Set.univ (inner v)
  · unfold inner; stencil [test_F₀ k, k]
  intro s
  rw [div3, s.eval trivial]
  m_simp [div3, lap, ↓reduceIte]
  tensor_ring!

end

/-- All errors against the interior approximate equation. -/
def loss (v : X3 → ℝ) (x : X3) : ℝ :=
  -Ne * lap v x ^ 2 + c₁ * v x * lap v x

def gain (v : X3 → ℝ) (x : X3) : ℝ :=
  mdot (H v x) (H v x) + (D v x ⬝ᵥ D v x) + v x ^ 2

private theorem mixed {x : X3} (xx : x ⬝ᵥ x ≤ 4) (g : X3) (u : ℝ) :
    2 * u * (x ⬝ᵥ g) ≤ u ^ 2 + 4 * (g ⬝ᵥ g) := by
  have p := dotX.nonneg (u • x - (4:ℝ) • g)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at p
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm g x] at p
  linarith [mul_le_mul_of_nonneg_left xx (sq_nonneg u)]

theorem lower {x : X3} (hx : x ∈ fill) {v} (k : Test Set.univ v) :
    Le * (gain v x / 200 + loss v x) ≤
      div3 (inner v) x + Le * (excess v x / 25) := by
  rw [div_inner k, div_F₀ k, ←mul_add]
  apply mul_le_mul_of_nonneg_left _ Le_pos.le
  have e : edge ^ 2 ≤ 4 := by nlinarith [edge_pos, edge_window.2]
  have xx := sub_nonneg.mp (bubble_nonneg hx)
  have b : bubble x ≤ 4 := (sub_le_self _ (dotX.nonneg x)).trans e
  obtain ⟨ne, _, p, r, s⟩ := windows
  have h := dotM.nonneg (H v x)
  have g := dotX.nonneg (D v x)
  have v2 := sq_nonneg (v x)
  have c : c₂ * (3 * v x ^ 2 + 2 * v x * (x ⬝ᵥ D v x)) ≤
      0.008 * (4 * v x ^ 2 + 4 * (D v x ⬝ᵥ D v x)) :=
    mul_le_mul_of_nonneg (by assumption) (by linarith only [mixed (xx.trans e) (D v x) (v x)])
      (by assumption) (by positivity)
  unfold gain loss excess
  linarith only [c, h, g, v2, mul_le_mul_of_nonneg_right ne h,
    mul_le_mul_of_nonneg_right p g, mul_le_mul_of_nonneg_right b g]

/-! ## The momentum audit -/

open Mass.Frame Ultra.Frame

def audited (a : Frame) (x : X3) : ℝ :=
  density a x + 2 * split (div3 (inner a.v)) (div3 (F a.v)) x +
    (2 * Le / 25) * fill.indicator (excess a.v) x

theorem cap {a : Frame} (g : a.OK) :
    Cap (audited a) (a.momentValue (X a.v)) := by
  have f := Cap.current (test_inner g.v).fine (test_F g.v) (fun _ => interface a.v)
  have b := Cap.bubble g.v.fine g.mean_v
  have l := Le_pos
  exact ((base_cap g.toGood).plus (f.scale_zero (by norm_num))).plus
    (b.scale_zero (by positivity))

theorem audited_lower {x : X3} (hx : x ∈ fill) {a : Frame} (g : a.OK) :
    Le * gain a.v x / 100 + (density a x + 2 * Le * loss a.v x) ≤ audited a x := by
  rw [audited, split_in _ _ hx, Set.indicator_of_mem hx]
  linear_combination 2 * lower hx g.v

theorem audited_outer {x : X3} (hx : x ∉ fill) {a : Frame} (g : a.OK) :
    audited a x =
      2 * W x * mdot (corrected a x) (corrected a x) -
        2 * W x * (corrected a x).trace ^ 2 := by
  rw [audited, split_out _ _ hx, Set.indicator_of_notMem hx, mul_zero, add_zero,
    completion g.toGood (outer_far (le_of_not_ge hx)), deWitt, mul_sub]

def Result (a : Hy Frame) (x : Hy X3) (r : Hy ℝ) : Prop :=
  (Ev (x ∈ fill) → LapseOut a x r) ∧
  (Ev (x ∉ fill) → (‖corrected a x‖ ≺₀ r))

variable {a : Hy Frame} {x : Hy X3} {r : Hy ℝ}

section
variable (s : Frame.Sample a x r)
include s

theorem shift_price : Price (X a.v) x r := by
  rcases caseEv (x ∈ shell) with hx|hx
  · apply switch_price (s.ok.mono fun k => test_X₀ k.v)
    have tb : t a.v x ≲ r * R x := by unfold t; ugrow [radial x, s.v]
    have jb : ‖J a.v x‖ ≲ r * R x := by
      unfold J
      slab_bound [size x, tb, s.v, radial x]
    have j := (s.ok.and hx).mono (fun k => (J_shell k.1.v).eval k.2)
    unfold H at j
    have dj : ‖D (J a.v) x‖ ≲ r := by
      slab_bound [j, size x, s.v, tb, radial x]
    constructor
    · unfold X₀; vgrow [size x, jb]
    · slab_bound [size x, jb, dj, radial x,
        (s.ok.and hx).mono (fun k => (X₀_shell k.1.v).eval k.2)]
  · have g := s.ok.mono (fun k => test_X k.v)
    unfold Price
    vgrow [(g.and hx).mono (fun k => k.1.eq_zero k.2),
      (g.and hx).mono (fun k => k.1.der.eq_zero k.2)]

private theorem inside_cost (hx : Ev (x ∈ fill)) :
    density a x + 2 * Le * loss a.v x ≺₀ r ^ 2 := by
  have p := (s.faint hx).2.2
  have f : lap a.v x ≺₀ r := by
    ugrow [s.lap, p, trace_bound (a.p x), geom x]
  have k : kin a x ≺₀ r ^ 2 := by
    unfold kin; ugrow [p, trace_bound (a.p x), dotM.size (a.p x), size x]
  have st : ‖strainFlat ψ (X a.v) x‖ ≲ r := by
    have m := shift_price s
    unfold Price at m
    unfold strainFlat dotProduct
    slab_bound [m, geom x]
  unfold density work loss
  ugrow [k, f, p, s.v, st, dotM.bound (a.p x) (strainFlat ψ (X a.v) x), geom x, fill_bound hx]

private theorem outside_cost (hx : Ev (x ∉ fill)) :
    2 * W x * (corrected a x).trace ^ 2 ≺₀ r ^ 2 := by
  ugrow [s.lap, size x,
    (out_far hx).mono fun k => trace_corrected (a := a) (far_sub k)]

omit s in
private theorem contra (hx : Ev (x ∈ fill)) (hy : Ev (x ∉ fill)) : False := by
  obtain ⟨_, i, j⟩ := (hx.and hy).exists
  exact j i

theorem yield_result : Yield r (audited a x) (Result a x r) := by
  rcases caseEv (x ∈ fill) with hx|hx
  · refine Yield.of_error _ _ ((hx.and s.ok).mono fun k => audited_lower k.1 k.2)
      (inside_cost s hx) (Yield.of_nonneg ?_ ?_)
    · refine .of_forall ?_
      intro i
      have p := Le_pos
      have h := dotM.nonneg (H a.v x)
      have g := dotX.nonneg (D a.v x)
      unfold gain; positivity
    · intro tiny
      refine ⟨fun _ => ?_, fun hy => (contra hx hy).elim⟩
      unfold gain H at tiny
      unfold LapseOut
      ugrow [tiny, Le_pos, dotM.size (D (D a.v) x), dotX.size (D a.v x),
        Ev.of_forall (dotM.nonneg (D (D a.v) x)), Ev.of_forall (dotX.nonneg (D a.v x))]
  · refine Yield.of_error _ _
      ((hx.and s.ok).mono (fun k => (audited_outer k.1 k.2).ge)) ?_
      (Yield.of_nonneg ?_ ?_)
    · ugrow [outside_cost s hx]
    · ugrow [Ev.of_forall (W_bounds x), Ev.of_forall (dotM.nonneg (corrected a x))]
    · intro tiny
      exact ⟨fun hy => (contra hy hx).elim, fun _ =>
        by ugrow [tiny, size x, dotM.size (corrected a x)]⟩

theorem rigid (k : Result a x r) (z : Dust a x r) :
    ‖a.p x‖ ≺₀ r := by
  rcases caseEv (x ∈ fill) with hx|hx
  · exact (s.faint hx).2.2
  have L : lap a.v x ≺₀ r := by unfold lap; slab_bound [z.v]
  have tr : (a.p x).trace ≺₀ r := by ugrow [L, s.lap, geom x]
  have c : ‖C a.v x‖ ≺₀ r * R x := by
    unfold C t h dotProduct
    slab_bound [z.v, radial x]
  have w := k.2 hx
  unfold corrected flip A M at w
  vgrow! [w, tr, c, size x, (show ‖H a.v x‖ ≺₀ r from z.v.2.2), geom x]

end

/-- Audit for the momentum part of the energy. -/
theorem bill (g : Prepared a) : MomentBill a := by
  refine ⟨X a.v, g.ok.mono (fun k => test_X k.v),
    g.pool.mono (fun _ _ => shift_price),
    Result a, ⟨audited a, g.ok.mono cap, g.pool.mono (fun _ _ => yield_result)⟩,
    fun p => ⟨p.mono (fun _ _ k => k.1), fun z => ?_⟩⟩
  pool_with [g.pool, p, z]
  exact fun _ _ => rigid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Momentum
