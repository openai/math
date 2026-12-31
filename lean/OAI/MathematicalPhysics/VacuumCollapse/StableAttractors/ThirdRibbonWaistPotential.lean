module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Channels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import Mathlib.Analysis.Calculus.DerivativeTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Waist potential: elementary consequences

Implementation file. Ordinary calculus and symbol tools; no dependence on
solver theorems.

* `Ribbon.Profile`: potential realizing screen amplitude; exact Laplacian and
  axis jet identities, exterior decay. Maximum principle for controlling
  symbols given Laplacian bounds.
* `Gauge`: fiberwise symbol tools including a masked FTC.
* `Ribbon.WaistGeom`: exact Fermi axis identities. In particular the scalar
  focusing contribution to TT transport vanishes at the waist because the
  physical wave operator annihilates u there. We also need vanishing
  transverse drift there and exact screen components near there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Est PD

open scoped Accelerate

namespace Ribbon.Profile
open StableAttractors.Extensions
open scoped EO
open _root_.Filter Set Topology

variable {N : ℕ}

/-! ## A harmonic potential with freely specifiable jets

We prescribe the harmonic jets on the core as a linear combination
of (real and imaginary) normalized complex monomials. We cut that
polynomial off radially. The Laplacian error needn't have a sign; add
a further radial solution to make the new Laplacian a negative smooth
square. Neither addition nor cutoff affects any gradient jets on the
core.

Later, exterior decay of the gradient lets us compare the actual solution
and this model by a scalar maximum principle.
-/

lemma r2_ge (y : X 2) : ‖y‖ ^ 2 ≤ r2 y := by
  rw [← Real.le_sqrt (norm_nonneg _) (by unfold r2; positivity),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i; rw [Real.le_sqrt (norm_nonneg _) (by unfold r2; positivity), Real.norm_eq_abs, sq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma r2_le (y : X 2) : r2 y ≤ 2 * ‖y‖ ^ 2 := by
  rw [two_mul]
  exact add_le_add (sq_le_sq.mpr (by simpa using norm_le_pi_norm y 0))
    (sq_le_sq.mpr (by simpa using norm_le_pi_norm y 1))

lemma r2_smul (a : ℝ) (y : X 2) : r2 (a • y) = a^2 * r2 y := by simp [r2]; ring

lemma orth_tp {O : Mat 2} (h : O.tp.mm O = Mat.one _) : O.mm O.tp = Mat.one _ := by
  rw [← Mat.inv_eq_left_inv h]; exact Mat.mm_inv (Mat.det_ne_of_left_inv h)

lemma r2_mv {O : Mat 2} (h : O.tp.mm O = Mat.one _) (y : X 2) : r2 (O.mv y) = r2 y := by
  have e (x : X 2) : r2 x = x ⬝ᵥ x := by simp [dotProduct, Fin.sum_univ_two, r2, pow_two]
  rw [e, e, ← Mat.dot_tp_mv, ← Mat.mm_mv, h]; simp

def part (k : Fin 2) : ℂ →L[ℝ] ℝ :=
  if k = 0 then Complex.reCLM else Complex.imCLM

lemma mode_eq (j k) : mode j k = fun y => cut y * part k (mon (j+1) y) := by
  funext y; unfold mode part; split <;> rfl

def unit (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

@[local est] lemma mon_reg (j : ℕ) (y : X 2) : CAt ⊤ (mon j) y := by
  unfold mon; simp only [div_eq_mul_inv]; est

lemma pd_mon (j : ℕ) (i : Fin 2) :
    pd i (mon (j+1)) = fun y => unit i * mon j y := by
  funext y
  unfold mon; simp only [div_eq_mul_inv]; pdiff
  rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
  rw [show ((axis (X 2) i 0 : ℝ) : ℂ) + (axis (X 2) i 1 : ℝ) * Complex.I = unit i by
    change (((Pi.single i 1 : X 2) 0 : ℝ) : ℂ) + ((Pi.single i 1 : X 2) 1 : ℝ) * Complex.I = _
    fin_cases i <;> norm_num [unit, Pi.single_apply]]
  have h : ((j+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_inv]
  linear_combination
    unit i * ((y 0 + y 1 * Complex.I)^j * (j.factorial : ℂ)⁻¹) * (mul_inv_cancel₀ h)

@[local est] lemma r2_reg (y) : CAt ⊤ r2 y := by unfold r2; est
@[local est] lemma tr_reg (t) : CAt ⊤ Real.smoothTransition t :=
  Real.smoothTransition.contDiff.contDiffAt
@[local est] lemma cut_reg (y) : CAt ⊤ cut y := by unfold cut; est
@[local est] lemma shell_reg (t) : CAt ⊤ shell t := by unfold shell; est

@[local est] lemma mode_reg (j k y) : CAt ⊤ (mode j k) y := by rw [mode_eq]; est
@[local est] lemma q_reg (j k y) : CAt ⊤ (q j k) y := by unfold q; est

lemma mode_inner (j k) {y} (hy : r2 y < 8) :
    mode j k =ᶠ[𝓝 y] (fun z => part k (mon (j+1) z)) := by
  filter_upwards [(r2_reg y).continuousAt.eventually (gt_mem_nhds hy)] with z (hz : r2 z < 8)
  rw [mode_eq]
  dsimp only [cut]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma pd_mode (j k i) {y} (hy : r2 y < 8) :
    pd i (mode j k) y = part k (unit i * mon j y) := by
  rw [pd_congr i (mode_inner j k hy)]
  pdiff
  rw [pd_mon]

lemma mode_outer (j k) {y} (hy : 9 < r2 y) :
    mode j k =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [(r2_reg y).continuousAt.eventually (lt_mem_nhds hy)] with z (hz : 9 < r2 z)
  rw [mode_eq]
  dsimp only [cut]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma q_inner (j k) {y} (hy : r2 y < 8) : q j k y = 0 := by
  have e (i) : pd i (mode j k) =ᶠ[𝓝 y] (fun z => part k (unit i * mon j z)) :=
    ((r2_reg y).continuousAt.eventually (gt_mem_nhds hy)).mono fun _ => pd_mode j k i
  rw [q, Fin.sum_univ_two, pd_congr 0 (e 0), pd_congr 1 (e 1)]
  pdiff
  cases j
  · rw [show mon 0 = (fun _ => 1) by funext; simp [mon]]
    pdiff; simp
  · rw [pd_mon, pd_mon]
    simp [unit, ← mul_assoc]

lemma q_outer (j k) {y} (hy : 9 < r2 y) : q j k y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  change pds [i, i] (mode j k) y = _
  rw [pds_congr _ (mode_outer j k hy)]; simp

lemma shell_inner {t} (ht : t ≤ 4) : shell t = 0 := by
  rw [shell, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma shell_outer {t} (ht : 16 ≤ t) : shell t = 0 := by
  rw [shell, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero]

lemma q_shell (j k) (y) (h : shell (r2 y) ≠ 1) : q j k y = 0 := by
  rcases lt_or_ge (r2 y) 8 with h₁ | h₁
  · exact q_inner _ _ h₁
  rcases lt_or_ge 9 (r2 y) with h₂ | h₂
  · exact q_outer _ _ h₂
  exact (h (by rw [shell, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul])).elim

def lapMode (v : Coeffs N) (y : X 2) :=
  ∑ j : Fin (N+1), ∑ k, v j k * q j k y

lemma q_bound (j k y) : q j k y ^ 2 ≤ ⨆ z, q j k z ^ 2 := by
  refine le_ciSup (f := fun z => q j k z ^ 2) ?_ y
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:X 2) 3).bddAbove_image
    (show Continuous (fun z => q j k z ^ 2) from continuous_iff_continuousAt.mpr fun z =>
      (q_reg j k z).continuousAt.pow 2).continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_or_gt ‖z‖ 3 with hz | hz
  · exact (hC ⟨z, by simpa using hz, rfl⟩).trans (le_max_left ..)
  · change q j k z ^ 2 ≤ _
    rw [q_outer j k (y := z) (by nlinarith [r2_ge z])]
    simp

lemma rad_lower (v : Coeffs N) (y) : 1 ≤ A v - lapMode v y := by
  rw [le_sub_iff_add_le, A, add_le_add_iff_left]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
    nlinarith [q_bound (j:ℕ) k y, sq_nonneg (v j k - q j k y)]

lemma intensity (v : Coeffs N) (y) :
    shape v y ^ 2 = shell (r2 y) ^ 2 * A v - lapMode v y := by
  change (shell (r2 y) * Real.sqrt (A v - lapMode v y)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (zero_le_one.trans (rad_lower ..))]
  by_cases h : shell (r2 y) = 1
  · rw [h]; ring
  rw [show lapMode v y = 0 by simp [lapMode, fun j k => q_shell j k y h]]
  ring

/-! ## Radial potential with Laplacian the squared shell

With `t` the radius **squared**, we integrate `4(t U')' = shell²`.
The solution is constant on the core, logarithmic in the exterior.
-/

def H (t : ℝ) := ∫ r in (0:ℝ)..t, shell r ^ 2
def h (t : ℝ) := H t / (4*t)
def U (t : ℝ) := ∫ r in (0:ℝ)..t, h r

open scoped _root_.ContDiff

private lemma primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let g := fun t => ∫ r in 0..t, f r
    ContDiff ℝ ∞ g ∧ pd () g = f := by
  obtain ⟨hs, hd⟩ := Shutter.primitive_smooth hf 0
  exact ⟨hs, funext fun t => (hd t).deriv⟩

lemma H_smooth : ContDiff ℝ ∞ H ∧ pd () H = fun t => shell t ^ 2 :=
  primitive <| (contDiff_iff_contDiffAt.mpr shell_reg).pow _

lemma h_inner {t} (ht : t ≤ 4) : h t = 0 := by
  rw [h, H, Shutter.left_tail (by norm_num) ht, zero_div]
  exact fun _ hx => by rw [shell_inner hx]; norm_num

@[local est] lemma h_reg (t) : CAt ⊤ h t := by
  rcases lt_or_ge t 4 with ht | ht
  · exact contDiffAt_const.congr_of_eventuallyEq <|
      (gt_mem_nhds ht).mono fun _ hr => h_inner (le_of_lt hr)
  · exact H_smooth.1.contDiffAt.div (contDiffAt_const.mul contDiffAt_id)
      (show 4*t ≠ 0 by linarith)

lemma h_eq (t) : 4 * (h t + t * pd () h t) = shell t ^ 2 := by
  have e : (fun x => 4*x*h x) = H := by
    funext x
    by_cases hx : x = 0
    · simp [hx, H]
    · unfold h; field_simp
  have d : pd () (fun x => 4*x*h x) t = shell t ^ 2 := by rw [e, H_smooth.2]
  pdiff at d
  rw [show axis ℝ () = 1 from rfl] at d
  linear_combination d

lemma h_outer {t} (ht : 16 ≤ t) : h t = H 16 / (4*t) := by
  have hc : Continuous (fun r => shell r ^ 2) :=
    continuous_iff_continuousAt.mpr fun r => (shell_reg _).continuousAt.pow _
  rw [h, H, Shutter.right_tail hc ht le_rfl, H]
  exact fun _ hx => by rw [shell_outer hx]; norm_num

lemma U_smooth : ContDiff ℝ ∞ U ∧ pd () U = h :=
  primitive (contDiff_iff_contDiffAt.mpr h_reg)

@[local est] lemma U_reg (t) : CAt ⊤ U t := U_smooth.1.contDiffAt

/-! ## The annular potential, solving Δ pot = − shape² -/

def pot (v : Coeffs N) (y : X 2) :=
  (∑ j : Fin (N+1), ∑ k, v j k * mode j k y) - A v * U (r2 y)

@[local est] lemma pot_reg (v : Coeffs N) (y) : CAt ⊤ (pot v) y := by unfold pot; est

lemma pd_r2 (y : X 2) (i) : pd i r2 y = 2 * y i := by
  unfold r2; pdiff
  rw [show axis (X 2) i = Pi.single i 1 from rfl]
  fin_cases i <;> simp

lemma pd_pot (v : Coeffs N) (i) :
    pd i (pot v) = fun y =>
      (∑ j : Fin (N+1), ∑ k, v j k * pd i (mode j k) y) - A v * (2 * y i * h (r2 y)) := by
  funext y; unfold pot; pdiff
  simp [U_smooth.2, pd_r2]

lemma lap_pot (v : Coeffs N) (y) :
    ∑ i : Fin 2, pd i (pd i (pot v)) y = -(shape v y ^ 2) := by
  simp only [pd_pot]
  pdiff
  rw [intensity, Finset.sum_sub_distrib, neg_sub]
  congr 1
  · rw [Finset.sum_comm]
    unfold lapMode
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, q]
  · rw [← h_eq, Fin.sum_univ_two]
    simp [pd_r2, r2]; ring

lemma outer (v : Coeffs N) (i) {y} (hy : 16 ≤ r2 y) :
    pd i (pot v) y = -(A v * H 16) * y i / (2*r2 y) := by
  have e (j k) : pd i (mode j k) y = 0 := by
    rw [pd_congr i (mode_outer j k (by linarith))]; pdiff; rfl
  rw [pd_pot]
  simp only [e, mul_zero, Finset.sum_const_zero, h_outer hy, zero_sub]
  ring

/-! ## Inner jets -/

def atom (j : ℕ) (k i : Fin 2) (y : X 2) := part k (unit i * mon j y)

lemma core (v : Coeffs N) (i) {y} (hy : r2 y ≤ 4) :
    pd i (pot v) y = ∑ j : Fin (N+1), ∑ k, v j k * atom j k i y := by
  rw [pd_pot]
  simp only [fun j k => pd_mode j k i (show r2 y < 8 by linarith), h_inner hy,
    mul_zero, sub_zero, atom]

@[local est] lemma atom_reg (j k i y) : CAt ⊤ (atom j k i) y := by unfold atom; est

lemma atom_zero (k i : Fin 2) :
    atom 0 k i = fun _ => if k = i then 1 else 0 := by
  funext y
  fin_cases k <;> fin_cases i <;> norm_num [atom, unit, part, mon]

lemma atom_jet (j k i) (n : ℕ) :
    pds (List.replicate n 0) (atom j k i) 0 = if j = n ∧ k = i then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [atom_zero]
    | succ j => simp [atom, mon]
  | succ n ih =>
    rw [List.replicate_succ', pds_append, pds_cons, pds_nil]
    cases j with
    | zero =>
      rw [atom_zero, show pd (0 : Fin 2) (fun _ : X 2 => if k = i then (1:ℝ) else 0) = fun _ => 0 by
        funext; pdiff; rfl]
      simp
    | succ j =>
      have e : pd 0 (atom (j+1) k i) = atom j k i := by
        funext y; unfold atom; pdiff
        rw [pd_mon]; simp [unit]
      rw [e, ih]; simp

private lemma cmul (w : List (Fin 2)) (c : ℝ) {f : X 2 → ℝ} {y : X 2}
    (hf : CAt w.length f y) :
    pds w (fun z => c * f z) y = c * pds w f y :=
  pds_clm (c • ContinuousLinearMap.id ℝ ℝ) w hf

lemma pot_jet (v : Coeffs N) (i) (n : Fin (N+1)) :
    pds (List.replicate n.val 0) (pd i (pot v)) 0 = v n i := by
  have e : pd i (pot v) =ᶠ[𝓝 0] fun y => ∑ j : Fin (N+1), ∑ k, v j k * atom j k i y :=
    ((r2_reg _).continuousAt.eventually (gt_mem_nhds (show r2 0 < 4 by norm_num [r2]))).mono
      fun _ h => core v i (le_of_lt h)
  rw [pds_congr _ e, pds_sum _ (by intros; est)]
  simp (disch := intros; est) only [pds_sum, cmul, atom_jet]
  simp [Fin.val_inj, ite_and]

/-! ## Scaling on transverse slices -/

def sheet (u t κ : ℝ) (y : X 2) : X 4 := ixt u (κ • y) t

variable {u t κ : ℝ} {y : X 2}

@[local est] lemma sheet_reg (u t κ y) : CAt ⊤ (sheet u t κ) y :=
  (contDiff_ixt contDiff_const (contDiff_id.const_smul κ) contDiff_const).contDiffAt

lemma pd_sheet (i) :
    pd i (sheet u t κ) y = κ • axis (X 4) (tx i) := by
  change pd i (fun z => ixtCLM ℝ (u, κ • z, t)) y = _
  pdiff
  rw [← ixt_axis_tx]
  change _ = κ • ixtCLM ℝ (0, axis (X 2) i, 0)
  rw [← map_smul]
  simp

variable {f : X 4 → ℝ}

lemma pds_sheet (w : List (Fin 2)) (hf : CAt w.length f (sheet u t κ y)) :
    pds w (fun z => f (sheet u t κ z)) y =
      κ ^ w.length * pds (w.map tx) f (sheet u t κ y) := by
  induction w generalizing y with
  | nil => simp
  | cons i w ih =>
    simp only [pds_cons, List.map_cons, List.length_cons]
    have e : pds w (fun z => f (sheet u t κ z)) =ᶠ[𝓝 y]
        (fun z => κ ^ w.length * pds (w.map tx) f (sheet u t κ z)) := by
      filter_upwards [(sheet_reg u t κ y).continuousAt.eventually (hf.eventually (by simp))]
        with z hz
      exact ih (CAt.lower hz (by simp))
    have a : CAt 1 (pds (w.map tx) f) (sheet u t κ y) := hf.pds _ (by simp [add_comm])
    rw [pd_congr i e]
    pdiff
    simp [pd_sheet, pow_succ, mul_assoc]

def coeff (a : Ann N) (u : ℝ) : Coeffs N := Fin.cons a.w (a.c u)

def dy (s : Span) (x : X 4) : X 2 := s.ℓ⁻¹ • xx x

/-- Physical potential model. Use `O := a.O` in original tube coordinates,
identity `O` in rotated tube coordinates. -/
def model (a : Ann N) (s : Span) (O : Mat 2) (x : X 4) : ℝ :=
  s.ℓ * Shutter.W s.r (x 0) * pot (coeff a (x 0)) (O.tp.mv (dy s x))

def lap (f : X 4 → ℝ) (x : X 4) : ℝ :=
  ∑ i, pd (tx i) (pd (tx i) f) x

variable {s : Span} {x : X 4} {a : Ann N} {O : Mat 2}

lemma model_turn (h : O.tp.mm O = Mat.one _) :
    model a s O (turn O x) = model a s (Mat.one _) x := by
  unfold model dy
  rw [xx_turn]
  simp only [Mat.mv_smul, Mat.tp_one, Mat.one_mv]
  rw [← Mat.mm_mv, h, Mat.one_mv]
  rfl

lemma sheet_dy (h : s.ℓ ≠ 0) : sheet (x 0) (x 3) s.ℓ (dy s x) = x := by
  rw [sheet, dy, smul_smul, mul_inv_cancel₀ h, one_smul, ixt_xx]

private def turned (v : Coeffs N) (O : Mat 2) (y : X 2) := pot v (O.tp.mv y)

@[local est] private lemma mv_reg (O : Mat 2) (y) : CAt ⊤ O.mv y := by unfold Mat.mv; est

@[local est] private lemma turned_reg (v : Coeffs N) (O : Mat 2) (y) : CAt ⊤ (turned v O) y := by
  unfold turned; est

private lemma pd_mv (O : Mat 2) (i) (y : X 2) : pd i O.tp.mv y = O i := by
  unfold Mat.mv; pdiff
  change O.tp.mv _ = _
  ext j; exact Mat.mv_axis_apply ..

private lemma turned_grad (v : Coeffs N) (i) :
    pd i (turned v O) = fun y => ∑ k, O i k * pd k (pot v) (O.tp.mv y) := by
  funext y; unfold turned; pdiff
  rw [pd_mv]; rfl

private lemma turned_lap (v : Coeffs N) (h : O.tp.mm O = Mat.one _) (y : X 2) :
    ∑ i, pd i (pd i (turned v O)) y = -(shape v (O.tp.mv y) ^ 2) := by
  simp only [turned_grad]
  pdiff
  have e (j k) : ∑ i, O i j * O i k = if j = k then 1 else 0 := congrFun (congrFun h j) k
  rw [← lap_pot, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pd_mv, show ∀ (i : Fin 2) (x : X 2), Axes.coord i x = x i from fun _ _ => rfl,
    smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, e]

private lemma model_slice (w : List (Fin 2)) (h : s.ℓ ≠ 0)
    (hf : CAt w.length (model a s O) x) :
    s.ℓ ^ w.length * pds (w.map tx) (model a s O) x =
      s.ℓ * Shutter.W s.r (x 0) * pds w (turned (coeff a (x 0)) O) (dy s x) := by
  have e := pds_sheet (u := x 0) (t := x 3) (κ := s.ℓ) (y := dy s x)
    (f := model a s O) w (by rw [sheet_dy h]; exact hf)
  rw [sheet_dy h] at e; rw [← e, ← cmul _ _ (by est)]
  congr 1
  funext y; simp [model, dy, sheet, ixt_zero, xx_ixt, smul_smul, h, turned]

lemma lap_model (h : 0 < s.ℓ) (hr : 0 < s.r) (hl : s.lam ≠ 0)
    (ho : a.O.tp.mm a.O = Mat.one _) (hf : CAt 2 (model a s a.O) x) :
    lap (model a s a.O) x = - (a.waist s (x 0) (xx x))^2 / s.lam^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.ne')
  rw [lap, Finset.mul_sum]
  have e i : s.ℓ ^ 2 * pd (tx i) (pd (tx i) (model a s a.O)) x =
      s.ℓ * Shutter.W s.r (x 0) * pd i (pd i (turned (coeff a (x 0)) a.O)) (dy s x) :=
    model_slice [i, i] h.ne' hf
  simp only [e, ← Finset.mul_sum]
  rw [turned_lap _ ho]
  simp only [Shutter.W, Ann.waist, Ann.normProfile, mul_pow, div_pow, Real.sq_sqrt h.le,
    Real.sq_sqrt hr.le, Ann.profile, dy, coeff]
  field_simp

private lemma mgrad (i) (h : s.ℓ ≠ 0) (hf : CAt 1 (model a s O) x) :
    pd (tx i) (model a s O) x =
      Shutter.W s.r (x 0) * pd i (turned (coeff a (x 0)) O) (dy s x) := by
  apply mul_left_cancel₀ h
  simpa [pds_cons, pds_nil, ← mul_assoc] using model_slice [i] h hf

lemma grad_outer (i) (h : s.ℓ ≠ 0) (ho : O.tp.mm O = Mat.one _)
    (hx : 16 ≤ r2 (dy s x)) (hf : CAt 1 (model a s O) x) :
    pd (tx i) (model a s O) x =
      Shutter.W s.r (x 0) * (-(A (coeff a (x 0)) * H 16) * dy s x i / (2*r2 (dy s x))) := by
  rw [mgrad i h hf, turned_grad]
  have e : r2 (O.tp.mv (dy s x)) = r2 (dy s x) := r2_mv (O := O.tp) (orth_tp ho) _
  simp only [fun v k => outer v k (e.symm ▸ hx), e]
  congr 1
  simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_left_comm (O i _), ← Finset.mul_sum]
  rw [show ∑ k, O i k * (O.tp.mv (dy s x)) k = dy s x i by
    change O.mv (O.tp.mv (dy s x)) i = _
    rw [← Mat.mm_mv, orth_tp ho, Mat.one_mv]]

private lemma turned_id (v : Coeffs N) : turned v (Mat.one _) = pot v := by
  funext y; simp [turned]

lemma grad_core (i) (h : s.ℓ ≠ 0) (hx : r2 (dy s x) ≤ 4)
    (hf : CAt 1 (model a s (Mat.one _)) x) :
    pd (tx i) (model a s (Mat.one _)) x =
      Shutter.W s.r (x 0) * (a.w i +
        ∑ j : Fin N, ∑ k, a.c (x 0) j k * atom (j.val+1) k i (dy s x)) := by
  rw [mgrad i h hf, turned_id, core _ i hx, Fin.sum_univ_succ]
  simp [coeff, atom_zero]

lemma jet_core (i) (h : s.ℓ ≠ 0) (hx : xx x = 0) (j : Fin (N+1))
    (hf : CAt (j.val+1) (model a s (Mat.one _)) x) :
    s.ℓ ^ j.val * pds (List.replicate j.val (tx 0))
      (pd (tx i) (model a s (Mat.one _))) x = Shutter.W s.r (x 0) * coeff a (x 0) j i := by
  apply mul_left_cancel₀ h
  have e := model_slice (a := a) (x := x) (O := Mat.one _) (List.replicate j.val 0 ++ [i]) h
    (by simpa using hf)
  rw [turned_id, show dy s x = 0 by simp [dy, hx], pds_append, pds_cons, pds_nil, pot_jet] at e
  simpa [pds_append, pds_cons, pds_nil, pow_succ', mul_assoc] using e

lemma time_free {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X 4 → E) (x) (he : ∀ t, f (ixt (x 0) (xx x) t) = f x) :
    pd 3 f x = 0 := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (h.along_path (hasDerivAt_ixt_t _ _ _) (ixt_xx x)).unique
      ((hasDerivAt_const _ (f x)).congr_of_eventuallyEq (.of_forall he))
  · unfold pd; rw [fderiv_zero_of_not_differentiableAt h]; rfl

lemma time_model : pd 3 (model a s O) = fun _ => 0 := by
  funext x; exact time_free _ _ (by simp [model, dy, ixt_zero, xx_ixt])

/-! ## A transverse maximum principle for symbol estimates -/

private lemma curv {g : X 2 → ℝ} {z : X 2} (hm : IsLocalMax g z) (hg : CAt 2 g z) (i) :
    pd i (pd i g) z ≤ 0 := by
  let l (t : ℝ) := z + t • axis (X 2) i
  have e : l 0 = z := by simp [l]
  have dl (t) : HasDerivAt l (axis (X 2) i) t := hasDerivAt_affine ..
  have h : CAt 2 g (l 0) := by rwa [e]
  have m : IsLocalMax (fun t => g (l t)) 0 :=
    (dl 0).continuousAt.eventually (show IsLocalMax g (l 0) by rwa [e])
  have c : ContinuousAt (fun t => g (l t)) 0 := h.continuousAt.comp (dl 0).continuousAt
  have d := pds_axes (A := l) (fun _ => i) (fun t => (dl t).differentiableAt)
    (fun t _ => (dl t).deriv) [(), ()] h
  change deriv (deriv (fun t => g (l t))) 0 = pd i (pd i g) (l 0) at d
  rw [← e, ← d]
  by_contra! h'
  have a := isLocalMin_of_deriv_deriv_pos h' m.deriv_eq_zero c
  have eq : (fun t => g (l t)) =ᶠ[𝓝 0] (fun _ => g (l 0)) :=
    m.mp (a.mono fun _ h1 h2 => le_antisymm h2 h1)
  rw [eq.deriv.deriv_eq] at h'
  simp at h'

private lemma tilted {g : X 2 → ℝ} {z : X 2} (hg : CAt 2 g z)
    {s d : ℝ} (hs : |s| = 1)
    (hm : IsLocalMax (fun x => s*g x + d*r2 x) z) :
    4*d ≤ |∑ i, pd i (pd i g) z| := by
  have q i : s * pd i (pd i g) z + d*2 ≤ 0 := by
    have h := curv hm (by est) i
    pdiff at h
    rw [show pd i r2 = fun x => 2 * x i from funext (fun x => pd_r2 x i)] at h
    pdiff at h
    simpa using h
  apply (show 4*d ≤ -(s * ∑ i, pd i (pd i g) z) by
    rw [Fin.sum_univ_two]
    linear_combination q 0 + q 1).trans
  simpa [abs_mul, hs] using neg_le_abs (s * ∑ i, pd i (pd i g) z)

-- Tilt the function (up to sign) by a parabola of height half the
-- target value. A boundary maximum lets us pay with boundary data;
-- at an interior maximum we pay with the Laplacian instead.

private lemma barrier {g : X 2 → ℝ} {y : X 2} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z, ‖z‖ ≤ r → CAt 2 g z) (hy : ‖y‖ ≤ r) :
    ∃ z : X 2, ‖z‖ ≤ r ∧
      ((‖z‖ = r ∧ |g y| ≤ 2 * |g z|) ∨ |g y| ≤ r^2 * |∑ i, pd i (pd i g) z|) := by
  obtain ⟨s, hs, he⟩ : ∃ s : ℝ, |s| = 1 ∧ s * g y = |g y| := by
    rcases le_total 0 (g y) with h | h
    · exact ⟨1, by simp, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos h]⟩
  let d := |g y| / (4*r^2)
  have dn : 0 ≤ d := by unfold d; positivity
  have de : 4 * d * r^2 = |g y| := by unfold d; field_simp
  let b (x : X 2) := s * g x + d * r2 x
  have hb (x) (hx : ‖x‖ ≤ r) : CAt 2 b x := by unfold b; est
  have ym : y ∈ Metric.closedBall (0:X 2) r := by simpa using hy
  obtain ⟨z, zm, hz⟩ := (isCompact_closedBall (0:X 2) r).exists_isMaxOn ⟨y, ym⟩
    (show ContinuousOn b _ from fun x hx =>
      (hb x (by simpa using hx)).continuousAt.continuousWithinAt)
  have zr : ‖z‖ ≤ r := by simpa using zm
  refine ⟨z, zr, ?_⟩
  rcases zr.eq_or_lt with ze | zi
  · left; refine ⟨ze, ?_⟩
    have yz : b y ≤ b z := hz ym
    unfold b at yz; rw [he] at yz
    have sz := le_abs_self (s * g z)
    rw [abs_mul, hs, one_mul] at sz
    have h := mul_le_mul_of_nonneg_left (r2_le z) dn
    rw [ze] at h
    linarith only [de, h, yz, sz, mul_nonneg dn ((sq_nonneg _).trans (r2_ge y))]
  right
  have m : IsLocalMax b z :=
    hz.isLocalMax (Metric.closedBall_mem_nhds_of_mem (by simpa using zi))
  rw [← de, mul_comm (4*d)]
  exact mul_le_mul_of_nonneg_left (tilted (hg z zr) hs m) (sq_nonneg _)

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

private lemma pds_lap (w : List (ι ⊕ Fin 4)) {p : P} {x : X 4}
    {f : P × X 4 → ℝ} (hf : CAt (w.length + 2) f (p, x)) :
    lap (fun z => pds w f (p, z)) x =
      pds w (fun z => lap (fun y => f (z.1, y)) z.2) (p, x) := by
  have e : (fun z => lap (fun y => f (z.1, y)) z.2) =ᶠ[𝓝 (p, x)]
      (fun z => ∑ i, pd (.inr (tx i)) (pd (.inr (tx i)) f) z) := by
    filter_upwards [(hf.lower (show 2 ≤ _ by enat_omega)).eventually (by decide)] with z hz
    exact Finset.sum_congr rfl fun i _ => pds_right [tx i, tx i] hz
  rw [pds_congr _ e, pds_sum _ (by intros; est)]
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  change pds [tx i, tx i] (fun z => pds w f (p, z)) x =
    pds w (pds [.inr (tx i), .inr (tx i)] f) (p, x)
  rw [pds_right _ (hf.pds w (by simp [add_comm])), ← pds_append, ← pds_append]
  apply pds_perm List.perm_append_comm
  exact hf.lower (by simp [add_assoc])

lemma lap_pd (i) (hf : CAt 3 f x) : lap (pd i f) x = pd i (lap f) x := by
  unfold lap
  pdiff
  refine Finset.sum_congr rfl fun j _ => ?_
  exact pds_perm (List.perm_append_comm (l₁ := [tx j, tx j]) (l₂ := [i])) hf

private lemma barrier_pds (w : List (ι ⊕ Fin 4)) {p : P}
    {f : P × X 4 → ℝ} {r u t : ℝ} {y : X 2}
    (hr : 0 < r) (hy : ‖y‖ ≤ r)
    (hf : ∀ z : X 2, ‖z‖ ≤ r → CAt (w.length + 2) f (p, ixt u z t)) :
    ∃ z : X 2, ‖z‖ ≤ r ∧
      ((‖z‖ = r ∧ |pds w f (p, ixt u y t)| ≤ 2 * |pds w f (p, ixt u z t)|) ∨
      |pds w f (p, ixt u y t)| ≤
        r^2 * |pds w (fun q => lap (fun x => f (q.1, x)) q.2) (p, ixt u z t)|) := by
  have he : (fun z => ixt u z t) = sheet u t 1 := by funext z; simp [sheet]
  simp only [show ∀ z, ixt u z t = sheet u t 1 z from congrFun he] at hf ⊢
  have hreg z (hz : ‖z‖ ≤ r) : CAt 2 (fun x => pds w f (p, x)) (sheet u t 1 z) :=
    ((hf z hz).pds w (by enat_omega)).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨z, hz, h⟩ := barrier (g := fun v => pds w f (p, sheet u t 1 v)) hr
    (fun z hz => (hreg z hz).chain ((sheet_reg _ _ _ _).lower le_top)) hy
  refine ⟨z, hz, h.imp_right fun h => ?_⟩
  rw [← pds_lap w (hf z hz)]
  refine h.trans (le_of_eq ?_)
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    simpa [pds_cons, pds_nil] using pds_sheet [i, i] (hreg z hz)

/-- To control all masked derivatives, control them on the boundary and
control their Laplacians in the disk (sup ball). -/
lemma maximum {G : Gauge} {f : ℋ (P × X 4 → ℝ)} {p : ℋ P} {c : ℋ (ι ⊕ Fin 4 → ℝ)}
    {m : Mask (ι ⊕ Fin 4)} {r u t a b : ℋ ℝ} {y : ℋ (X 2)}
    (hr : Ev (0 < r)) (hy : Ev (‖y‖ ≤ r))
    (hf : ∀ z : ℋ (X 2), Ev (‖z‖ ≤ r) → UCAt ⊤ f (p, ixt u z t))
    (hb : ∀ z : ℋ (X 2), Ev (‖z‖ = r) → G.Sym ⊤ f (p, ixt u z t) c a m)
    (hl : ∀ z : ℋ (X 2), Ev (‖z‖ ≤ r) →
      G.Sym ⊤ (fun q => lap (fun x => f (q.1, x)) q.2) (p, ixt u z t) c b m)
    (h : G.Dom (r^2*b) a) :
    G.Sym ⊤ f (p, ixt u y t) c a m := by
  refine ⟨hf y hy, fun w _ hw => ?_⟩
  have he : Ev (∀ z : X 2, ‖z‖ ≤ r → CAt (w.length+2) f (p, ixt u z t)) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    simpa using hf z hz (w.length+2) le_top
  have e := ((hr.and hy).and he).mono fun ⟨⟨hr', hy'⟩, he'⟩ => barrier_pds w hr' hy' he'
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp e
  obtain ⟨hz, hq⟩ := Ev.and_iff.mp hz
  rcases Ev.or_iff.mp hq with hq | hq
  · obtain ⟨zr, hq⟩ := Ev.and_iff.mp hq
    dominance only [hq, (hb z zr).bound w le_top hw]
  · dominance only [hq, (hl z hz).bound w le_top hw, h]

/-! ## Symbolically bounded profile -/

open Gauge

section
variable {G : Gauge} {p : ℋ P} {c : ℋ (ι → ℝ)} {m : Mask ι}
    {v : ℋ (P → Coeffs N)} {y : ℋ (P → X 2)}

lemma A_sym (hv : G.Sym ⊤ v p c 1 m) :
    G.Sym ⊤ (fun z => A (v z)) p c 1 m := by
  unfold A
  refine (Sym.fixed _).add (Sym.sum _ fun j _ => Sym.sum _ fun k _ => ?_)
  exact ((((hv.apply j).apply k).pow _).mono (by dominance)).add (.fixed _)

lemma shape_sym (hv : G.Sym ⊤ v p c 1 m) (hy : G.Sym ⊤ y p c 1 m)
    {r : ℝ} (hb : Ev (‖y p‖ ≤ r)) :
    G.Sym ⊤ (fun z => shape (v z) (y z)) p c 1 m := by
  have hs := Safe.of_compact (G := G) (isCompact_closedBall (0 : X 2) r) (x := y p)
    (by evt [hb]; simpa)
  have h : G.Sym ⊤ (fun z => A (v z) - lapMode (v z) (y z)) p c 1 m := by
    unfold lapMode
    refine (A_sym hv).sub (Sym.sum _ fun j _ => Sym.sum _ fun k _ => ?_)
    exact (((hv.apply j).apply k).mul (hy.smooth (fun _ _ => q_reg j k _) hs)).mono (by dominance)
  have ha : Ev (1 ≤ A (v p) - lapMode (v p) (y p)) := Ev.all (rad_lower ..)
  have hp : Ev (0 < A (v p) - lapMode (v p) (y p)) := ha.mono fun hz => zero_lt_one.trans_le hz
  refine ((hy.smooth (g := fun z => shell (r2 z)) (by intro z _; est) hs).mul
    (h.drift.sqrt (by dominance) hp)).mono ?_
  dominance only [hp, h.val]

lemma pot_joint : COn ⊤ (fun z : Coeffs N × X 2 => pot z.1 z.2) univ := by
  intro z _; unfold pot A; est
end

end Ribbon.Profile

/-! ## Symbol-calculus tools used throughout the waist proof -/

namespace Gauge
open Filter Set Topology

variable {G : Gauge} {D P E F ι κ μ : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D μ]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℋ P} {x : ℋ E} {z : ℋ D} {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)}
    {e : ℋ (μ → ℝ)} {m : Mask ι} {s t : ℋ ℝ}

lemma Sym.here {f : ℋ (P → F)} {p' : ℋ P} (hf : G.Sym ⊤ f p c s m) (h : Ev (p = p')) :
    G.Sym ⊤ f p' c s m := by
  refine ⟨fun n hn => ?_, fun w hw wm => (hf.bound w hw wm).congr ?_⟩
  · evt [hf.uc n hn, h] with hr he; rwa [← he]
  · evt [h]; rw [h]

omit [Axes P ι] [Axes E κ] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.UCAt.fib {f : ℋ (P × E → F)} (hf : UCAt ⊤ f (p, x)) (n : ℕ) :
    Ev (∀ᶠ z : P × E in 𝓝 (p, x), CAt n (fun y => f (z.1, y)) z.2) := by
  evt [hf n le_top] with h
  filter_upwards [h.eventually (by simp)] with z hz
  exact hz.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma Sym.fib {f : ℋ (P × E → F)} {o : Mask (ι ⊕ κ)} {b : ℋ (ι ⊕ κ → ℝ)}
    (hf : G.Sym ⊤ f (p, x) b s o) (n : ℕ) :
    Ev (∀ᶠ z : P × E in 𝓝 (p, x), CAt n (fun y => f (z.1, y)) z.2) :=
  hf.uc.fib n

lemma Sym.rpd {f : ℋ (P × E → F)}
    (hf : G.Sym ⊤ f (p, x) (Sum.elim c d) s m.left) (j : κ) :
    G.Sym ⊤ (fun z => StableAttractors.pd j (fun y => f (z.1, y)) z.2)
      (p, x) (Sum.elim c d) (s * d j) m.left :=
  hf.pd_fiber j le_top

/-- Like `Sym.fiber`, with the map first for inference. -/
lemma Fits.wire [Fintype ι] [Fintype κ] {f : ℋ (P × E → F)} {g : ℋ (P × D → E)}
    (hg : G.Fits ⊤ g (p, z) (Sum.elim c e) d m.left)
    (hf : G.Sym ⊤ f (p, g (p, z)) (Sum.elim c d) s m.left) :
    G.Sym ⊤ (fun y => f (y.1, g y)) (p, z) (Sum.elim c e) s m.left :=
  hf.fiber hg

lemma Fits.coordBound {f : ℋ (P → E)}
    (hf : G.Fits ⊤ f p c d m) (i : κ) (hi : G.Dom (1 : ℋ ℝ) (d i * s)) :
    G.Drift ⊤ (fun q => Axes.coord i (f q)) p c s m := by
  refine ⟨hf.uc.clm _, fun w hn hw wm => ?_⟩
  have b := hf.bound w i hn hw wm
  have eq : Ev (pds w (fun q => Axes.coord i (f q)) p = Axes.coord i (pds w f p)) :=
    (hf.uc _ hw).mono (fun h => pds_clm _ _ h)
  dominance only [hi, eq, b]

lemma Drift.fibreCoord (j : κ) (hj : G.Dom (1 : ℋ ℝ) (d j * s)) :
    G.Drift ⊤ (fun z => Axes.coord j z.2) (p, x) (Sum.elim c d) s m.left :=
  Fits.snd_proj.coordBound j hj

lemma Sym.fibreCoord (j : κ) (hj : G.Dom (1 : ℋ ℝ) (d j * s))
    (hx : G.Dom (Axes.coord j x) s) :
    G.Sym ⊤ (fun z => Axes.coord j z.2) (p, x) (Sum.elim c d) s m.left :=
  (Drift.fibreCoord j hj).sym hx

/-- FTC estimate comparing fiber maps. -/
lemma fibre_difference [Fintype ι] [Fintype κ] [Fintype μ]
    {f : ℋ (P × E → F)} {a b : ℋ (P × D → E)}
    (ha : G.Fits ⊤ a (p, z) (Sum.elim c e) d m.left)
    (hb : G.Fits ⊤ b (p, z) (Sum.elim c e) d m.left)
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Icc 0 1) →
      G.Sym ⊤ f (p, b (p, z) + u • (a (p, z) - b (p, z))) (Sum.elim c d) s m.left)
    (hd : ∀ i, ∃ r : ℋ ℝ,
      G.Sym ⊤ (fun y => Axes.coord i (a y - b y)) (p, z) (Sum.elim c e) r m.left ∧
      G.Dom (r * (s * d i)) t) :
    G.Sym ⊤ (fun y => f (y.1, a y) - f (y.1, b y)) (p, z) (Sum.elim c e) t m.left := by
  refine sym_difference (a := a) (b := b) (f := fun y x => f (y.1, x)) ?_ hb.uc ?_ ?_
  · intro u hu n _
    evt [(hf u hu).uc n le_top] with hh
    exact hh.comp (f := fun y : (P × D) × E => (y.1.1, y.2)) ((p, z), _)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  · intro n _
    evt [ha.uc n le_top, hb.uc n le_top] with ha hb; exact ha.sub hb
  · intro u hu i
    obtain ⟨r, hr, h⟩ := hd i
    have hu' : G.Dom u 1 :=
      .of_le (by evt [hu]; simpa [abs_of_nonneg hu.1] using hu.2)
    have hx := ha.line_mix hb hu'
    exact (hr.smul (hx.wire ((hf u hu).rpd i))).mono h

end Gauge

/-! ## Fermi-axis exact identities

`met` is the background metric in **unrotated** tube coordinates;
`M` converts vectors from these coordinates into frame components.
`djFrame` goes back, with a scaling by `d`. Recall coordinate 3
is the time along the beam; coordinate 0 is the optical label.
-/

namespace Ribbon.WaistGeom

open ER Filter Topology

variable {g : Tube} {s : Span} {x : X 4}

def weight (g : Tube) (x : X 4) := Real.exp (-2 * g.emb x 0)
def j (g : Tube) (s : Span) (x : X 4) := g.djFrame s x 0 0
def M (g : Tube) (x : X 4) := (g.frm x).inv.mm (jac g.emb x)
def met (g : Tube) := pullMetric g.emb g.base.g

structure Point (g : Tube) (s : Span) (x : X 4) : Prop where
  ok : ∀ᶠ y in 𝓝 x, Tube.PointOK s g y
  emb : CAt 2 g.emb x
  back : CAt 2 g.back (g.emb x)
  base : CAt 1 g.base.G (g.emb x)

namespace Point

variable (h : Point g s x)
include h

lemma germ : ∀ᶠ y in 𝓝 x, Point g s y := by
  filter_upwards [h.ok.eventually_nhds, h.emb.eventually (by decide),
    h.emb.continuousAt.eventually
      ((h.back.eventually (by decide)).and (h.base.eventually (by decide)))]
    with y h k l
  exact ⟨h, k, l.1, l.2⟩

lemma val : Tube.PointOK s g x := h.ok.self_of_nhds

lemma left : (g.jacBack x).mm (jac g.emb x) = Mat.one _ := by
  rw [Tube.jacBack, ← jac_comp (h.back.diff (by decide)) (h.emb.diff (by decide)),
    jac_congr (show g.back ∘ g.emb =ᶠ[𝓝 x] id from h.ok.mono fun _ h => h.back),
    jac_id]

lemma det : (jac g.emb x).det ≠ 0 := Mat.det_ne_of_left_inv h.left

omit h in
private lemma phys (B : Ambient) : B.g = tensor (physical (fun y => -y 0) B.G) := by
  funext y
  rw [Ambient.g, natural, show -2*y 0 = 2*(-y 0) by ring]; rfl

lemma metric : MetricAt 1 g.base.g (g.emb x) := by
  rw [phys]
  exact physical_metricAt h.base h.val.metric (by est)

lemma gm : MetricAt 1 (met g) x := h.metric.pull h.emb h.det

omit h in
lemma wt_inv : weight g x • (g.base.g (g.emb x)).inv = unpack (g.inv x) := by
  rw [phys, physical_inv, smul_smul, weight, show 2*(-g.emb x 0) = -2*g.emb x 0 by ring,
    mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]
  rfl

lemma A (i k) :
    g.A s x i k = s.d (x 3) * weight g x * (met g x).inv i k := by
  have e : weight g x • (met g x).inv = Mat.pull (unpack (g.inv x)) (g.jacBack x).tp := by
    rw [met, pullMetric, Mat.inv_pull, ← Mat.smul_pull, Mat.inv_eq_left_inv h.left, wt_inv]
  rw [Tube.A, mul_assoc]
  congr 1
  rw [show weight g x * (met g x).inv i k = _ from congrFun (congrFun e i) k,
    Mat.pull_apply, Mat.bil]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by unfold Mat.tp; ring

lemma djM : (g.djFrame s x).mm (M g x) = s.d (x 3) • Mat.one _ := by
  rw [Tube.djFrame, Tube.dj, M, Mat.mm_assoc, ← Mat.mm_assoc (g.frm x), Mat.mm_inv h.val.frame_det,
    Mat.one_mm, Mat.smul_mm, h.left]

omit h in
lemma M_axis {z} (h : Point g s (axisPt z)) (hc : Tube.CenterOK s g z) (i) :
    M g (axisPt z) 0 i = if i = 0 then s.d z.2 / j g s (axisPt z) else 0 := by
  have e := congrFun (congrFun h.djM 0) i
  rw [Mat.mm, sum_tx] at e
  simp only [hc.screen, hc.null, zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply,
    smul_eq_mul, Mat.one_apply] at e
  split
  · rename_i hi; subst i
    rw [ite_eq_left rfl, mul_one] at e
    exact (eq_div_iff (show j g s _ ≠ 0 from h.val.e_transv)).mpr ((mul_comm ..).trans e)
  · rename_i hi
    rw [ite_eq_right (Ne.symm hi), mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left h.val.e_transv

private lemma last_inv (hf : g.FermiPoint x) (i) :
    met g x 3 0 * (met g x).inv 0 i = if 3 = i then 1 else 0 := by
  have e := congrFun (congrFun (Mat.mm_inv h.gm.det) 3) i
  have ht (a) (ha : a ≠ 0) : met g x 3 a = 0 := hf.time a ha
  rw [Mat.mm, Finset.sum_eq_single 0] at e
  · exact e
  · intro b _ hb; rw [ht b hb, zero_mul]
  · simp

private lemma inv_zero (hf : g.FermiPoint x) (i) (hi : i ≠ 3) :
    (met g x).inv 0 i = 0 := by
  have a := h.last_inv hf i
  have b := h.last_inv hf 3
  rw [ite_eq_right (Ne.symm hi)] at a
  rw [ite_eq_left rfl] at b
  exact (mul_eq_zero.mp a).resolve_left (left_ne_zero_of_mul (ne_of_eq_of_ne b one_ne_zero))

lemma screen (hf : g.FermiPoint x) (i k) :
    g.A s x (tx i) (tx k) = if i = k then s.d (x 3) * weight g x else 0 := by
  have e := congrFun (congrFun (Mat.mm_inv h.gm.det) (tx i)) (tx k)
  have he (j) : met g x (tx i) (tx j) = if i = j then 1 else 0 := hf.screen _ _
  rw [Mat.mm, sum_tx, h.inv_zero hf _ (tx_ne_last _),
    show met g x (tx i) 3 = 0 from
      (h.gm.isMetric.symm _ _).trans (hf.time _ (tx_ne_zero i))] at e
  have he' : (met g x).inv (tx i) (tx k) = if i = k then 1 else 0 := by
    simpa [he, Mat.one_apply, tx_inj] using e
  rw [h.A, he']
  split <;> simp

lemma drift (hf : g.FermiPoint x) (ht : x 3 = 0) (i k) :
    pd (tx k) (fun y => g.A s y (tx i) 0) x = 0 := by
  rw [pd_congr _ (show _ =ᶠ[𝓝 x] fun y => s.d (y 3) * weight g y * (met g y).inv (tx i) 0 from
    h.germ.mono fun y h => h.A ..)]
  have hb : CAt 1 (fun y => s.d (y 3) * weight g y) x := by unfold weight Span.d; est [h.emb]
  have a := h.gm.inv.reg.diff1
  have b := differentiableAt_pi.mp a (tx i)
  have hz : (met g x).inv (tx i) 0 = 0 :=
    (h.gm.isMetric.inv.symm _ _).trans (h.inv_zero hf _ (tx_ne_last _))
  rw [pd_mul _ hb.diff1 (differentiableAt_pi.mp b 0), pd_apply _ b, pd_apply _ a, hz,
    pd_metric_inv h.gm]
  rw [Finset.sum_eq_zero]
  · ring
  intro j _
  by_cases hj : j = 0
  · rw [hj, hz, h.inv_zero hf 0 (by decide)]; ring
  · have e (c) : christ (met g) x c (tx k) j = 0 := hf.conn _ _ _ ht (tx_ne_zero _) hj
    rw [e, e]; ring

private lemma conn_time (hf : g.FermiPoint x) (hd : pd 0 (met g) x 3 3 = 0) :
    christ (met g) x 0 0 3 = 0 := by
  rw [pd_metric h.gm, Finset.sum_eq_single 0] at hd
  · rw [h.gm.isMetric.symm 0 3] at hd
    have hz : christ (met g) x 0 0 3 * met g x 3 0 = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_right (left_ne_zero_of_mul
      (ne_of_eq_of_ne (h.last_inv hf 3) (by norm_num)))
  · intro a _ ha
    rw [h.gm.isMetric.symm a 3, show met g x 3 a = 0 from hf.time _ ha]
    ring
  · simp

private lemma box_zero (hf : g.FermiPoint x) (ht : x 3 = 0)
    (hd : pd 0 (met g) x 3 3 = 0) :
    box g.base.g (fun y => g.back y 0) (g.emb x) = 0 := by
  rw [← box_pull h.metric (by est [h.back]) h.emb h.det,
    box_congr .rfl (show ((fun y => g.back y 0) ∘ g.emb) =ᶠ[𝓝 x] (fun z => z 0) from
      h.ok.mono fun _ ho => congrFun ho.back 0)]
  change box (met g) _ _ = 0
  have fact (j) : (met g x).inv 0 j * christ (met g) x 0 0 j = 0 := by
    by_cases hj : j = 3
    · rw [hj, h.conn_time hf hd, mul_zero]
    · rw [h.inv_zero hf j hj, zero_mul]
  unfold box Mat.trace hess
  pdiff
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [show ∀ k, axis (X 4) k = Pi.single k 1 from fun _ => rfl,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, zero_sub, mul_neg, neg_eq_zero]
  by_cases hi : i = 0
  · subst i; exact fact j
  by_cases hj : j = 0
  · subst j; rw [christ_symm h.gm _ i, h.gm.isMetric.inv.symm i]; exact fact i
  rw [show christ (met g) x 0 i j = 0 from hf.conn _ _ _ ht hi hj, mul_zero]

private lemma tr (hf : g.FermiPoint x) (ht : x 3 = 0) (k) :
    Raw.trConn (g.inv x) (g.base.a (g.emb x)) (g.base.frozen.C g.base.G (g.emb x)) k =
      ∑ i, ∑ j, unpack (g.inv x) i j * christ g.base.g (g.emb x) k i j := by
  have hz : Raw.z (g.base.frozen.a (g.emb x)) = grad4 (fun y => -y 0) (g.emb x) := by
    change Raw.z (g.base.a _) = _
    rw [hf.scale ht]
    ext i; unfold grad4; pdiff; simp [Pi.single_apply, eq_comm]
  have e := Frozen.trace_christ h.base h.val.metric (by est) hz k
  have e' := physical_inv (g := g.base.G) (x := g.emb x) (ell := 0)
  simp only [physical_zero, Pi.zero_apply, mul_zero, Real.exp_zero, inv_one, one_smul] at e'
  rw [Mat.trace, ← phys, e'] at e
  exact e.symm

private lemma zeroTrace (hf : g.FermiPoint x) (ht : x 3 = 0)
    (hd : pd 0 (met g) x 3 3 = 0) :
    g.wb s x 0 = dotProduct (g.dj s x 0)
      (Raw.trConn (g.inv x) (g.base.a (g.emb x)) (g.base.frozen.C g.base.G (g.emb x))) := by
  have hb : ∑ i, ∑ j, unpack (g.inv x) i j *
      hess g.base.g (fun y => g.back y 0) (g.emb x) i j = 0 := by
    rw [← wt_inv]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (h.box_zero hf ht hd)
  have p (k) : g.jacBack x 0 k = pd k (fun y => g.back y 0) (g.emb x) := by
    rw [pd_apply k (h.back.diff (by decide))]; rfl
  have q (i j) : pd i (pd j (fun y => g.back y 0)) (g.emb x) = hes4 g.back (g.emb x) i j 0 :=
    pds_clm (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ) [i, j] h.back
  simp only [hess, ← p, q, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hb
  simp only [Tube.wb, Raw.wave, dotProduct, Tube.dj, Pi.smul_apply, smul_eq_mul, h.tr hf ht]
  rw [hb]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

-- Focus with the physical connection:
-- ∂_u g_tt = 0 on the axis at the waist; this gives Γ^u_{ut} = 0
-- from metric compatibility. Hence □ u = 0, contracting with the
-- special inverse metric. Finally pull back and expand □ as the
-- contracted ordinary Hessian minus differentiation along the
-- contracted Christoffels (`zeroTrace`).

omit h in
lemma focus {u : ℝ} (h : Point g s (axisPt (u, 0)))
    (hf : ∀ᶠ v in 𝓝 u, g.FermiPoint (axisPt (v, 0))) :
    g.focus s (u, 0) = 0 := by
  let l (v : ℝ) := axisPt (v, 0)
  have dl : HasDerivAt l (axis (X 4) 0) u := hasDerivAt_ixt_u ..
  have hd : pd 0 (met g) (l u) 3 3 = 0 := by
    have hfd := h.gm.reg.diff1
    have b := differentiableAt_pi.mp hfd 3
    have d := differentiableAt_pi.mp b 3
    rw [← pd_apply 0 hfd, ← pd_apply 0 b]
    exact (d.hasFDerivAt.comp_hasDerivAt (f := l) u dl).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq (hf.mono fun v h => h.time 3 (by decide)))
  dsimp only [Tube.focus]
  rw [h.zeroTrace hf.self_of_nhds rfl hd, sub_self, zero_div]

end Point

/-- At focusing time use the imaginary part of the paraxial equation in mode +1.
With the geometric vanishing conditions this says the real amplitude
moves only in proportion to the imaginary amplitude (and its transverse
second derivatives). -/
lemma chief_time_re (H : Lead ℂ) (f : X 4 → ℂ)
    (hf : CAt 2 f x)
    (eqn : H.apply s (fun y => ph y.2 * f y.1) (x, 0) = 0)
    (hL : H.L (axisKey x) = 0)
    (hc : ∀ v, H.D (axisKey x) v = H.D (axisKey x) 1 * v)
    (hr : (H.D (axisKey x) 1).re = 0)
    (ha : H.a (axisKey x) ≠ 0)
    (hl : s.lam ≠ 0) :
    (pd 3 f x).re =
      (H.D (axisKey x) 1).im * (f x).im -
        s.lam / 2 * (∑ i, ∑ j, H.M (axisKey x) i j * (pd (tx i) (pd (tx j) f) x).im) +
        (H.N (axisKey x)).bil (xx x) (xx x) / (2*s.lam) * (f x).im := by
  let v (y : X 4 × ℝ) := ph y.2 * f y.1
  let u := pd (.inr ()) v
  have hv : CAt 2 v (x, 0) := by unfold v ph; est
  have hu : u =ᶠ[𝓝 (x, 0)] (fun y => Complex.I * v y) := by
    filter_upwards [hv.eventually (by decide)] with ⟨y, t⟩ hy
    refine (pds_right [()] (CAt.lower hy (by decide))).symm.trans ?_
    simp only [pds_cons, pds_nil, v, ph]
    pdiff
    simp only [axis_real, Complex.ofReal_one, mul_one]
    ring
  have vz (y : X 4) : v (y, 0) = f y := by simp [v, ph]
  have uz := hu.eq_of_nhds; rw [vz] at uz
  have ud (i) : pd i u (x, 0) = Complex.I * pd i v (x, 0) := by
    rw [pd_congr i hu]; pdiff; rfl
  have vz1 : pd (.inl 3) v (x, 0) = pd 3 f x :=
    (pds_left [3] (hv.lower (by decide))).symm.trans (by rw [funext vz]; rfl)
  have vz2 (i j : Fin 4) : pd (.inl i) (pd (.inl j) v) (x, 0) = pd i (pd j f) x :=
    (pds_left [i, j] hv).symm.trans (by rw [funext vz]; rfl)
  have uu : pd (.inr ()) u (x, 0) = -f x :=
    (ud _).trans (show Complex.I * u (x, 0) = _ by rw [uz]; simp [← mul_assoc])
  change H.apply s v _ = _ at eqn
  dsimp only [Lead.apply] at eqn
  change pd (.inr ()) v (x, 0) = _ at uz
  rw [uz, hL, uu, ud, vz1, hc] at eqn
  have e := congrArg Complex.im eqn
  simp only [Mat.zero_mv, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
    Complex.add_im, Complex.smul_im, Complex.im_sum, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, hr, zero_mul, one_mul, zero_add, zero_sub,
    Complex.neg_im, Complex.zero_im, vz2, smul_eq_mul] at e
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ha) hl)
  linear_combination (norm := (field_simp; ring)) e

/-! ### Germ dependence of axial coefficients -/

lemma axial_congr {z} (g' : Tube) (hc : ContinuousAt g.emb (axisPt z))
    (he : ∀ᶠ x in 𝓝 (axisPt z), g.emb x = g'.emb x ∧ g.frm x = g'.frm x)
    (hb : ∀ᶠ y in 𝓝 (g.emb (axisPt z)), g.back y = g'.back y ∧
      g.base.G y = g'.base.G y ∧ g.base.a y = g'.base.a y) (s : Span) :
    (g.ttLead s).M z = (g'.ttLead s).M z ∧
    (g.ttLead s).L z = (g'.ttLead s).L z ∧
    (g.ttLead s).N z = (g'.ttLead s).N z ∧
    (g.ttLead s).D z = (g'.ttLead s).D z := by
  have host : g.host =ᶠ[𝓝 (axisPt z)] g'.host := by
    filter_upwards [he, hc.eventually hb] with x e h
    unfold Tube.host; rw [h.2.1, e.1]
  have jac : g.jacBack =ᶠ[𝓝 (axisPt z)] g'.jacBack := by
    filter_upwards [he, hc.eventually hb.eventually_nhds] with x e h
    unfold Tube.jacBack
    rw [jac_congr (show g.back =ᶠ[𝓝 (g.emb x)] g'.back from h.mono fun _ h => h.1), e.1]
  have aa : g.A s =ᶠ[𝓝 (axisPt z)] g'.A s := by
    filter_upwards [host, jac] with x e h
    unfold Tube.A Tube.inv; rw [e, h]
  have put : g.put =ᶠ[𝓝 (axisPt z)] g'.put := he.mono fun x e => by
    unfold Tube.put; rw [e.2]
  obtain ⟨e, f⟩ := he.self_of_nhds
  have bm : g.bm s (axisPt z) = g'.bm s (axisPt z) := by
    have hes : hes4 g.back (g.emb (axisPt z)) = hes4 g'.back (g.emb (axisPt z)) := by
      funext i j; exact pds_congr [i, j] (hb.mono fun _ h => h.1)
    have grad : grad4 g.base.G (g.emb (axisPt z)) = grad4 g'.base.G (g.emb (axisPt z)) := by
      funext i; exact pd_congr i (hb.mono fun _ h => h.2.1)
    funext i v
    unfold Tube.bm Tube.wb Tube.dh Tube.inv Tube.dj
    rw [aa.eq_of_nhds, hes, grad, f, host.eq_of_nhds, hb.self_of_nhds.2.2, jac.eq_of_nhds, e,
      put.eq_of_nhds]
    simp only [fun k => pd_congr k put]
  dsimp only [Tube.ttLead, Tube.metricLead, Lead.block, Lin.lead, Quad.mkOf]
  rw [aa.eq_of_nhds, bm]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> funext i j <;> apply congrArg (· / _)
  · exact pd_congr _ (aa.mono fun x h => congrFun (congrFun h _) _)
  · exact pds_congr [_, _] (aa.mono fun x h => congrFun (congrFun h _) _)

end Ribbon.WaistGeom
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
