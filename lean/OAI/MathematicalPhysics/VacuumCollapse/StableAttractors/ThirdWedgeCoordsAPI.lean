module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve

-- internal

/-!
# Anisotropic coordinates

Calculus of the dilation action, comoving chart `com` (including the exact
derivatives for operator and flow changes of variables), anisotropic radius
`rho` and the basic `barrier` graphs. See `Coords` for definitions. The key
facts on the radius:

* `rho_le` etc.: read off the radius by dilating onto the unit sphere.
* `rho_compare`: comparison with Euclidean length.
* `rho_smooth` off zero by implicit function theorem.
* `rho_reg`: globally C¹ (weights small!). At zero, zero derivative by
  length comparison; derivative bounds (`pd_rho_le`) by scaling and
  compactness of sphere; hence derivative continuous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

section
namespace Wedge
open scoped Entries Est PD

open Cyl

/-- Modest restrictions needed for anisotropic radius properties. -/
@[expose] def Weights (b : Rates) : Prop := ∀ i, αs b i ∈ Set.Ioo 0 0.01

/-! ## Dilation -/

section Algebra

variable (b : Rates) (i : Fin 2)

theorem αs_eq : αs b = b.α := rfl

@[simp] theorem wt_zero : wt b 0 = 1 := /-impl-/ X.cons_zero _ _

@[simp] theorem wt_succ : wt b i.succ = αs b i := /-impl-/ X.cons_succ _ _ _

variable (c t u s : ℝ)

theorem depth_pos : 0 < depth b c t := /-impl-/ Real.exp_pos _

@[simp] theorem depth_ne : depth b c t ≠ 0 := /-impl-/ (depth_pos b c t).ne'

@[simp] theorem depth_self : depth b c c = 1 := /-impl-/ by simp [depth]

theorem depth_mul : depth b c t * depth b t u = depth b c u := /-impl-/ by
  rw [depth, depth, depth, ← Real.exp_add]
  congr 1
  ring

theorem depth_inv : (depth b c t)⁻¹ = depth b t c := /-impl-/ by
  rw [depth, depth, ← Real.exp_neg]
  congr 1
  ring

theorem depth_div : depth b c t / depth b c u = depth b u t := /-impl-/ by
  rw [div_eq_mul_inv, depth_inv, mul_comm, depth_mul]

@[simp] theorem depth_add : depth b (c+s) (t+s) = depth b c t := /-impl-/ by
  simp [depth]

theorem depth_rpow : depth b c t ^ s = Real.exp (s * b.κ * (t-c)) := /-impl-/ by
  rw [depth, ← Real.exp_mul]
  congr 1
  ring

theorem hasDerivAt_depth : HasDerivAt (depth b c) (b.κ * depth b c t) t := /-impl-/ by
  unfold depth
  simpa only [mul_one, mul_comm (Real.exp _)] using
    (((hasDerivAt_id' t).sub_const c).const_mul b.κ).exp

theorem depth_reg : COn ⊤ (depth b c) Set.univ := /-impl-/ by
  intro x _; unfold depth; est

variable (d : ℝ) (x y : X 3) (θ : X 2)

theorem dil_apply (j : Fin 3) : dil b d x j = d ^ wt b j * x j := rfl

@[simp] theorem dil_first : dil b d x 0 = d * x 0 := /-impl-/ by simp [dil]

@[simp] theorem tail_dil : X.tail (dil b d x) = adil b d (X.tail x) := /-impl-/ by
  ext; simp [adil, X.tail_apply, dil]

theorem dil_cons : dil b d (X.cons t θ) = X.cons (d*t) (adil b d θ) := /-impl-/ by
  apply X.ext_tail <;> simp

theorem adil_apply : adil b d θ i = d ^ αs b i * θ i := rfl

-- begin internal

private theorem fderiv_diag {n : ℕ} (a x y : X n) :
    fderiv ℝ (fun z => a * z) x y = a * y := by
  let L := ContinuousLinearMap.mul ℝ (X n) a
  change fderiv ℝ L x y = L y
  rw [L.fderiv]

-- end internal

@[simp] theorem dil_zero : dil b d 0 = 0 := /-impl-/ by ext; simp [dil]

@[simp] theorem dil_one : dil b 1 x = x := /-impl-/ by ext; simp [dil]

theorem dil_add : dil b d (x+y) = dil b d x + dil b d y := /-impl-/ by
  entries (defs := [dil])

theorem dil_sub : dil b d (x-y) = dil b d x - dil b d y := /-impl-/ by
  entries (defs := [dil])

theorem dil_smul : dil b d (t • x) = t • dil b d x := /-impl-/ by
  entries (defs := [dil])

theorem dil_reg : CAt ⊤ (dil b d) x := /-impl-/ by unfold dil; est

theorem fderiv_dil : fderiv ℝ (dil b d) x y = dil b d y := /-impl-/
  fderiv_diag (fun i => d ^ wt b i) _ _

@[simp] theorem adil_zero : adil b d 0 = 0 := /-impl-/ by ext; simp [adil]

@[simp] theorem adil_one : adil b 1 θ = θ := /-impl-/ by ext; simp [adil]

theorem adil_add (z : X 2) : adil b d (θ+z) = adil b d θ + adil b d z := /-impl-/ by
  entries (defs := [adil])

theorem adil_sub (z : X 2) : adil b d (θ-z) = adil b d θ - adil b d z := /-impl-/ by
  entries (defs := [adil])

theorem adil_smul : adil b d (t • θ) = t • adil b d θ := /-impl-/ by
  entries (defs := [adil])

theorem adil_reg : CAt ⊤ (adil b d) θ := /-impl-/ by unfold adil; est

theorem fderiv_adil (z : X 2) : fderiv ℝ (adil b d) θ z = adil b d z := /-impl-/
  fderiv_diag (fun i => d ^ αs b i) _ _

variable {b d x θ} {e : ℝ}

theorem dil_dil (hd : 0 ≤ d) (he : 0 ≤ e) :
    dil b d (dil b e x) = dil b (d*e) x := /-impl-/ by
  ext; simp [dil, Real.mul_rpow hd he, mul_assoc]

theorem dil_inv_dil (hd : 0 < d) : dil b d⁻¹ (dil b d x) = x := /-impl-/ by
  rw [dil_dil (inv_nonneg.mpr hd.le) hd.le, inv_mul_cancel₀ hd.ne', dil_one]

theorem dil_dil_inv (hd : 0 < d) : dil b d (dil b d⁻¹ x) = x := /-impl-/ by
  rw [dil_dil hd.le (inv_nonneg.mpr hd.le), mul_inv_cancel₀ hd.ne', dil_one]

theorem adil_adil (hd : 0 ≤ d) (he : 0 ≤ e) :
    adil b d (adil b e θ) = adil b (d*e) θ := /-impl-/ by
  ext; simp [adil, Real.mul_rpow hd he, mul_assoc]

theorem adil_inv_adil (hd : 0 < d) : adil b d⁻¹ (adil b d θ) = θ := /-impl-/ by
  rw [adil_adil (inv_nonneg.mpr hd.le) hd.le, inv_mul_cancel₀ hd.ne', adil_one]

theorem adil_adil_inv (hd : 0 < d) : adil b d (adil b d⁻¹ θ) = θ := /-impl-/ by
  rw [adil_adil hd.le (inv_nonneg.mpr hd.le), mul_inv_cancel₀ hd.ne', adil_one]

end Algebra

/-! ## Comoving chart -/

section Chart

variable (o : X 3) (b : Rates) (c : ℝ) (p v : X 4)

@[simp] theorem time_com : com o b c p 0 = p 0 := /-impl-/ X.cons_zero _ _

theorem tail_com :
    X.tail (com o b c p) = o + dil b (depth b c (p 0)) (X.tail p) := /-impl-/
  X.tail_cons _ _

@[simp] theorem time_uncom : uncom o b c p 0 = p 0 := /-impl-/ X.cons_zero _ _

theorem tail_uncom :
    X.tail (uncom o b c p) = dil b (depth b c (p 0))⁻¹ (X.tail p - o) := /-impl-/
  X.tail_cons _ _

@[simp] theorem uncom_com : uncom o b c (com o b c p) = p := /-impl-/ by
  simp [uncom, tail_com, dil_inv_dil (depth_pos ..)]

@[simp] theorem com_uncom : com o b c (uncom o b c p) = p := /-impl-/ by
  simp [com, tail_uncom, dil_dil_inv (depth_pos ..)]

/-- Change reference from c to a. -/
theorem uncom_change (a : ℝ) :
    uncom o b a (com o b c p) =
      X.cons (p 0) (dil b (depth b c a) (X.tail p)) := /-impl-/ by
  rw [uncom, time_com, tail_com, add_sub_cancel_left, depth_inv]
  rw [dil_dil (depth_pos ..).le (depth_pos ..).le, mul_comm, depth_mul]

theorem com_add (L : ℝ) :
    com o b (c+L) (p + X.cons L 0) = com o b c p + X.cons L 0 := /-impl-/ by
  apply X.ext_tail <;> simp [tail_com]

theorem uncom_add (L : ℝ) :
    uncom o b (c+L) (p + X.cons L 0) = uncom o b c p + X.cons L 0 := /-impl-/ by
  apply X.ext_tail <;> simp [tail_uncom]

theorem com_reg : CAt ⊤ (com o b c) p := /-impl-/ by
  unfold com dil; simp only [depth_rpow]; est

theorem uncom_reg : CAt ⊤ (uncom o b c) p := /-impl-/ by
  unfold uncom dil; simp only [depth_inv, depth_rpow]; est

theorem fderiv_com :
    fderiv ℝ (com o b c) p v =
      X.cons (v 0) (dil b (depth b c (p 0))
        (X.tail v + (v 0 * b.κ) • (wt b * X.tail p))) := /-impl-/ by
  rw [fderiv_eq_sum]
  unfold com dil; simp only [depth_rpow]
  pdiff
  simp only [axis_pi, Axes.coord_pi]
  entries

theorem fderiv_uncom :
    fderiv ℝ (uncom o b c) p v =
      X.cons (v 0) (dil b (depth b c (p 0))⁻¹
        (X.tail v - (v 0 * b.κ) • (wt b * (X.tail p - o)))) := /-impl-/ by
  rw [fderiv_eq_sum]
  unfold uncom dil; simp only [depth_inv, depth_rpow]
  pdiff
  simp only [axis_pi, Axes.coord_pi]
  entries

theorem pd_com_time :
    pd 0 (com o b c) p =
      X.cons 1 (b.κ • (wt b * (X.tail (com o b c p) - o))) := /-impl-/ by
  rw [pd, fderiv_com, tail_com, axis_pi]
  entries (defs := [dil])

theorem pd_uncom_time :
    pd 0 (uncom o b c) p =
      X.cons 1 (-b.κ • (wt b * X.tail (uncom o b c p))) := /-impl-/ by
  rw [pd, fderiv_uncom, tail_uncom, axis_pi]
  entries (defs := [dil])

theorem pd_com_succ (i : Fin 3) :
    pd i.succ (com o b c) p =
      Pi.single i.succ (depth b c (p 0) ^ wt b i) := /-impl-/ by
  rw [pd, fderiv_com, axis_pi]
  revert i; entries (defs := [dil])

theorem pd_uncom_succ (i : Fin 3) :
    pd i.succ (uncom o b c) p =
      Pi.single i.succ (depth b c (p 0) ^ (-wt b i)) := /-impl-/ by
  rw [pd, fderiv_uncom, axis_pi, Real.rpow_neg (depth_pos ..).le,
    ← Real.inv_rpow (depth_pos ..).le]
  revert i; entries (defs := [dil])

end Chart

/-! ## Radius: scaling and comparison -/

variable {b : Rates}

@[simp] theorem rho_zero : rho b 0 = 0 := /-impl-/ by
  unfold rho
  have H : ∃ d, ((0 : X 2) = 0 ∧ d = 0) ∨ (0 < d ∧ len (adil b d⁻¹ 0) = 1) :=
    ⟨0, .inl ⟨rfl, rfl⟩⟩
  simpa using Classical.epsilon_spec H

@[simp] theorem barrier_zero (w : ℝ) : barrier b w 0 = 0 := /-impl-/ by
  simp [barrier]

namespace Weights

variable (h : Weights b)
include h
variable {θ : X 2} {d : ℝ}

theorem wt_mem (i : Fin 3) : wt b i ∈ Set.Ioc 0 1 := /-impl-/ by
  induction i using Fin.cases with
  | zero => exact ⟨by simp, by simp⟩
  | succ i =>
    rw [wt_succ]
    exact ⟨(h i).1, (h i).2.le.trans (by norm_num)⟩

theorem barrierExp_pos : 0 < barrierExp b := /-impl-/
  div_pos (h 0).1 (by norm_num)

theorem zero_dil (x : X 3) : dil b 0 x = 0 := /-impl-/ by
  ext i; simp [dil, Real.zero_rpow (h.wt_mem i).1.ne']

theorem zero_adil (θ : X 2) : adil b 0 θ = 0 := /-impl-/ by
  ext i; simp [adil, Real.zero_rpow (h i).1.ne']

-- begin internal

omit h in
private theorem len_mono {x y : X 2} (hxy : ∀ i, |x i| ≤ |y i|) : len x ≤ len y := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hxy i)

private theorem len_strict (hne : θ ≠ 0) :
    StrictAntiOn (fun d => len (adil b d⁻¹ θ)) (Set.Ioi 0) := by
  intro q hq r hr hqr
  simp only [Set.mem_Ioi] at hq hr
  apply Real.sqrt_lt_sqrt (by positivity)
  have nn : 0 ≤ r⁻¹ := by positivity
  have lt i := Real.rpow_lt_rpow nn ((inv_lt_inv₀ hr hq).mpr hqr) (h i).1
  have lt' i := pow_lt_pow_left₀ (lt i) (Real.rpow_nonneg nn _) (by decide : 2 ≠ 0)
  simp only [adil, mul_pow]
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (lt' i).le (sq_nonneg _)) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right (lt' i) (sq_pos_of_ne_zero hi)⟩

private theorem rho_spec (hne : θ ≠ 0) :
    0 < rho b θ ∧ len (adil b (rho b θ)⁻¹ θ) = 1 := by
  suffices H : ∃ d, (θ = 0 ∧ d = 0) ∨ (0 < d ∧ len (adil b d⁻¹ θ) = 1) from
    (Classical.epsilon_spec H).resolve_left fun h0 => hne h0.1
  have cont : Continuous (fun d => len (adil b d θ)) := by
    apply continuous_len.comp
    apply continuous_pi
    intro i
    exact (continuous_id.rpow_const (fun _ => .inr (h i).1.le)).mul continuous_const
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have ha := abs_pos.mpr (show θ i ≠ 0 from hi)
  let Q := |θ i|⁻¹ ^ (αs b i)⁻¹
  have one : |adil b Q θ i| = 1 := by
    rw [adil_apply, Real.rpow_inv_rpow (inv_nonneg.mpr ha.le) (h i).1.ne',
      abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ ha.ne']
  obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc (by unfold Q; positivity : 0 ≤ Q)
    cont.continuousOn ⟨by simp [h.zero_adil], one ▸ abs_apply_le_len _ _⟩
  have pos : 0 < q := lt_of_le_of_ne hq.1 (by rintro rfl; simp [h.zero_adil] at hq')
  exact ⟨q⁻¹, .inr ⟨inv_pos.mpr pos, by rw [inv_inv]; exact hq'⟩⟩

-- end internal

theorem rho_nonneg (θ : X 2) : 0 ≤ rho b θ := /-impl-/ by
  rcases eq_or_ne θ 0 with rfl | hne
  · simp
  exact (h.rho_spec hne).1.le

theorem rho_pos : 0 < rho b θ ↔ θ ≠ 0 := /-impl-/
  ⟨by rintro hp rfl; simp at hp, fun hne => (h.rho_spec hne).1⟩

theorem rho_norm (hne : θ ≠ 0) : len (adil b (rho b θ)⁻¹ θ) = 1 := /-impl-/
  (h.rho_spec hne).2

theorem rho_le (hd : 0 < d) : rho b θ ≤ d ↔ len (adil b d⁻¹ θ) ≤ 1 := /-impl-/ by
  rcases eq_or_ne θ 0 with rfl | hne
  · simp [hd.le]
  rw [← h.rho_norm hne]
  exact ((h.len_strict hne).le_iff_ge hd (h.rho_pos.mpr hne)).symm

theorem rho_lt (hd : 0 < d) : rho b θ < d ↔ len (adil b d⁻¹ θ) < 1 := /-impl-/ by
  rcases eq_or_ne θ 0 with rfl | hne
  · simp [hd]
  rw [← h.rho_norm hne]
  exact ((h.len_strict hne).lt_iff_gt hd (h.rho_pos.mpr hne)).symm

theorem rho_eq (hd : 0 < d) : rho b θ = d ↔ len (adil b d⁻¹ θ) = 1 := /-impl-/ by
  rw [le_antisymm_iff, h.rho_le hd, ← not_lt (a := rho b θ), h.rho_lt hd, not_lt, ← le_antisymm_iff]

theorem rho_adil (hd : 0 ≤ d) : rho b (adil b d θ) = d * rho b θ := /-impl-/ by
  rcases hd.eq_or_lt with rfl | hd
  · simp [h.zero_adil]
  rcases eq_or_ne θ 0 with rfl | hne
  · simp
  have pos := mul_pos hd (h.rho_pos.mpr hne)
  rw [h.rho_eq pos, adil_adil (inv_pos.mpr pos).le hd.le, mul_inv_rev,
    inv_mul_cancel_right₀ hd.ne', h.rho_norm hne]

-- begin internal

private theorem polar (θ : X 2) :
    ∃ d, 0 ≤ d ∧ rho b θ = d ∧ ∃ y : X 2, len y = 1 ∧ θ = adil b d y := by
  refine ⟨_, h.rho_nonneg θ, rfl, ?_⟩
  obtain rfl | hne := eq_or_ne θ 0
  · exact ⟨_, len_axis 0, by rw [rho_zero, h.zero_adil]⟩
  · exact ⟨_, h.rho_norm hne, (adil_adil_inv (h.rho_pos.mpr hne)).symm⟩

-- end internal

theorem coord_le (θ : X 2) (i : Fin 2) : |θ i| ≤ rho b θ ^ αs b i := /-impl-/ by
  obtain ⟨d, hd, he, y, hy, rfl⟩ := h.polar θ
  have nn := Real.rpow_nonneg hd (αs b i)
  rw [he, adil_apply, abs_mul, abs_of_nonneg nn]
  exact mul_le_of_le_one_right nn ((abs_apply_le_len _ _).trans_eq hy)

theorem rho_compare (θ : X 2) :
    len θ ∈ Set.uIcc (rho b θ ^ αs b 0) (rho b θ ^ αs b 1) := /-impl-/ by
  obtain ⟨d, hd, he, y, hy, rfl⟩ := h.polar θ
  rw [he]
  let a := fun i => d ^ αs b i
  have ann i : 0 ≤ a i := Real.rpow_nonneg hd _
  have comp (i) : a i ∈ Set.uIcc (a 0) (a 1) := by fin_cases i <;> simp
  have mono (p q : X 2) (hp : 0 ≤ p) (le : p ≤ q) : len (p*y) ≤ len (q*y) := by
    apply len_mono; intro i
    rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul, abs_of_nonneg (hp i),
      abs_of_nonneg ((hp i).trans (le i))]
    exact mul_le_mul_of_nonneg_right (le i) (abs_nonneg _)
  have scale (s : ℝ) (hs : 0 ≤ s) : len ((fun _ => s) * y) = s := by
    change len (s • y) = s
    simp [hy, abs_of_nonneg hs]
  have m := le_min (ann 0) (ann 1)
  have M : 0 ≤ max (a 0) (a 1) := le_max_of_le_left (ann 0)
  constructor
  · exact (scale _ m).symm.trans_le (mono _ a (fun _ => m) fun i => (comp i).1)
  · exact (mono a _ ann fun i => (comp i).2).trans_eq (scale _ M)

theorem sqrt_rho_le (hr : rho b θ ≤ 1) :
    √(rho b θ) ≤ 2 * ‖θ‖ := /-impl-/ by
  have low i : √(rho b θ) ≤ rho b θ ^ αs b i := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' (h.rho_nonneg _) hr (h i).1.le
      ((h i).2.le.trans (by norm_num))
  exact ((le_min (low 0) (low 1)).trans (h.rho_compare θ).1).trans (len_le_double _)

theorem rho_quad (hθ : ‖θ‖ ≤ 1/2) :
    rho b θ ≤ 4 * ‖θ‖ * ‖θ‖ := /-impl-/ by
  have l : len θ ≤ 1 := (len_le_double _).trans (by linarith only [hθ])
  have r : rho b θ ≤ 1 := (h.rho_le one_pos).mpr (by simpa)
  calc
    _ ≤ (2 * ‖θ‖)^2 := (Real.sqrt_le_iff.mp (h.sqrt_rho_le r)).2
    _ = _ := by ring

theorem rho_le_norm (hθ : ‖θ‖ ≤ 0.25) : rho b θ ≤ ‖θ‖ := /-impl-/
  (h.rho_quad (hθ.trans (by norm_num))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hθ]))

theorem rho_mono {y : X 2} (hy : ∀ i, |θ i| ≤ |y i|) : rho b θ ≤ rho b y := /-impl-/ by
  rcases eq_or_ne y 0 with rfl | hne
  · have : θ = 0 := funext fun i => by simpa using hy i
    exact le_of_eq (congrArg _ this)
  rw [h.rho_le (h.rho_pos.mpr hne), ← h.rho_norm hne]
  apply len_mono; intro i
  simp only [adil_apply, abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

/-! ## Smoothness off zero -/

-- begin internal

open Topology Filter

private def radFn (b : Rates) (p : X 2 × ℝ) := len (adil b p.2 p.1) ^ 2

private theorem radFn_pd_pos (hne : θ ≠ 0) (hd : 0 < d) :
    0 < pd (.inr ()) (radFn b) (θ, d) := by
  unfold radFn
  simp only [len_sq, adil_apply, mul_pow]
  pdiff
  · simp only [axis_inr, axis_real, Pi.zero_apply, mul_zero, add_zero]
    apply Finset.sum_pos'
    · intro i _
      have := (h i).1
      positivity
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    change θ i ≠ 0 at hi
    have := (h i).1
    exact ⟨i, Finset.mem_univ _, by positivity⟩
  · exact hd.ne'

-- end internal

theorem rho_smooth (hne : θ ≠ 0) : CAt ⊤ (rho b) θ := /-impl-/ by
  let q := (rho b θ)⁻¹
  have hq : 0 < q := inv_pos.mpr (h.rho_pos.mpr hne)
  have base : radFn b (θ, q) = 1 := by simp [radFn, q, h.rho_norm hne]
  have reg : CAt ⊤ (radFn b) (θ, q) := by
    unfold radFn
    simp only [len_sq, adil_apply]
    est
    exact hq.ne'
  have i := h.radFn_pd_pos hne hq
  rw [pd_inr _ (reg.diff le_top)] at i
  obtain ⟨f, hf, eq, ev, _⟩ := reg.implicit_solution le_top (invertible_real i.ne')
  have pos : 0 < f θ := hq.trans_eq eq.symm
  apply (hf.inv pos.ne').congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds pos), ev] with y hy he
  change 0 < f y at hy
  change rho b y = (f y)⁻¹
  rw [h.rho_eq (inv_pos.mpr hy), inv_inv]
  rw [← sq_eq_sq₀ (len_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
  exact he.trans base

/-! ## First derivative -/

-- begin internal

private theorem zero_der : HasFDerivAt (rho b) (0 : X 2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  suffices ∀ᶠ θ in 𝓝 0, rho b θ ≤ ε * ‖θ‖ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (h.rho_nonneg _)]
  have small (e : ℝ) (he : 0 < e) : ∀ᶠ θ : X 2 in 𝓝 0, ‖θ‖ ≤ e :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa))
  filter_upwards [small _ (half_pos one_pos), small (ε/4) (by positivity)] with θ h₁ h₂
  exact (h.rho_quad h₁).trans (mul_le_mul_of_nonneg_right (by linarith only [h₂]) (norm_nonneg _))

private theorem diff : Differentiable ℝ (rho b) := by
  intro y
  rcases eq_or_ne y 0 with rfl | hne
  · exact h.zero_der.differentiableAt
  exact (h.rho_smooth hne).diff le_top

private theorem exponent_pos (i) : 0 < 1 - αs b i :=
  sub_pos.mpr ((h i).2.trans (by norm_num))

-- end internal

theorem fderiv_rho_zero : fderiv ℝ (rho b) 0 = 0 := /-impl-/ h.zero_der.fderiv

theorem pd_rho_adil (hd : 0 ≤ d) (i : Fin 2) :
    pd i (rho b) (adil b d θ) = d ^ (1-αs b i) * pd i (rho b) θ := /-impl-/ by
  rcases hd.eq_or_lt with rfl | hd
  · simp [Real.zero_rpow (h.exponent_pos i).ne', h.zero_adil, pd, h.fderiv_rho_zero]
  have lin : pd i (adil b d) θ = d ^ αs b i • axis (X 2) i := by
    rw [pd, fderiv_adil, axis_pi]
    revert i; entries (defs := [adil])
  have chain := pd_chain i (f := adil b d) (h.diff _) ((adil_reg b d θ).diff le_top)
  have eq : (fun y => rho b (adil b d y)) = (fun y => d * rho b y) :=
    funext fun _ => h.rho_adil hd.le
  rw [eq, pd_mul i (differentiableAt_const d) (h.diff θ), pd_const, zero_mul, zero_add,
    lin, map_smul, smul_eq_mul] at chain
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hd (αs b i)).ne'
  rw [← mul_assoc, ← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
  exact chain.symm

theorem euler_rho (θ : X 2) : fderiv ℝ (rho b) θ (αs b * θ) = rho b θ := /-impl-/ by
  have hd : HasDerivAt (fun d => adil b d θ) (αs b * θ) 1 := by
    rw [hasDerivAt_pi]
    intro i
    simpa [adil] using
      (Real.hasDerivAt_rpow_const (.inl one_ne_zero) (p := αs b i)).mul_const (θ i)
  have Hd := (h.diff _).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hd
  have eq : (fun d => d * rho b θ) =ᶠ[𝓝 (1 : ℝ)] (rho b ∘ (fun d => adil b d θ)) :=
    (le_mem_nhds zero_lt_one).mono fun _ h' => (h.rho_adil h').symm
  simpa only [adil_one, one_mul] using
    (Hd.congr_of_eventuallyEq eq).unique ((hasDerivAt_id' (1 : ℝ)).mul_const _)

theorem pd_rho_le : ∃ C > 0, ∀ θ i,
    |pd i (rho b) θ| ≤ C * rho b θ ^ (1-αs b i) := /-impl-/ by
  have cont : ContinuousOn (fderiv ℝ (rho b)) (shell 2) := fun _ hy =>
    ((h.rho_smooth (ne_zero_of_mem_shell hy)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_shell 2).exists_bound_of_continuousOn cont
  refine ⟨max C 1, by positivity, fun θ i => ?_⟩
  obtain ⟨d, nr, he, y, hy, rfl⟩ := h.polar θ
  have bound : |pd i (rho b) y| ≤ max C 1 := calc
    _ ≤ ‖fderiv ℝ (rho b) y‖ * ‖axis (X 2) i‖ := (fderiv ℝ (rho b) y).le_opNorm _
    _ = ‖fderiv ℝ (rho b) y‖ := by simp [axis_pi, Pi.norm_single]
    _ ≤ _ := (hC y hy).trans (le_max_left ..)
  rw [he, h.pd_rho_adil nr, abs_mul, abs_of_nonneg (Real.rpow_nonneg nr _), mul_comm]
  exact mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg nr _)

theorem rho_reg : ContDiff ℝ 1 (rho b) := /-impl-/ by
  rw [contDiff_one_iff_fderiv]
  refine ⟨h.diff, continuous_iff_continuousAt.mpr ?_⟩
  intro x
  obtain rfl | hne := eq_or_ne x 0
  swap
  · exact (h.rho_smooth hne).continuousAt_fderiv (by simp)
  have cont i : ContinuousAt (pd i (rho b)) 0 := by
    obtain ⟨C, -, hC⟩ := h.pd_rho_le
    have pos := h.exponent_pos i
    have lim := ((h.diff 0).continuousAt.rpow_const (.inr pos.le)).const_mul C
    rw [ContinuousAt, rho_zero, Real.zero_rpow pos.ne', mul_zero] at lim
    have zero : pd i (rho b) 0 = 0 := by simp [pd, h.fderiv_rho_zero]
    rw [ContinuousAt, zero]
    exact squeeze_zero_norm (fun θ => hC θ i) lim
  rw [continuousAt_clm_apply]
  intro y
  simp only [fderiv_eq_sum]
  fun_prop

/-! ## Barrier -/

theorem barrier_mono (θ : X 2) {a w : ℝ} (hw : a ≤ w) : barrier b a θ ≤ barrier b w θ := /-impl-/
  mul_le_mul_of_nonneg_left (sub_le_sub_right hw _) (h.rho_nonneg _)

theorem barrier_le_mul (θ : X 2) {a w : ℝ} (hw : w ≤ a) :
    barrier b w θ ≤ a * rho b θ := /-impl-/ by
  have p := h.rho_nonneg θ
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.rpow_nonneg p _)).trans hw) p

theorem mul_le_barrier (hθ : rho b θ ≤ 1) {a w : ℝ} (hw : a ≤ w - 1) :
    a * rho b θ ≤ barrier b w θ := /-impl-/ by
  have p := h.rho_nonneg θ
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (hw.trans (sub_le_sub_left (Real.rpow_le_one p hθ h.barrierExp_pos.le) _)) p

-- begin internal

private theorem barrier_rewrite (w : ℝ) :
    barrier b w = (fun x => x*w - x ^ (1 + barrierExp b)) ∘ rho b := by
  funext y
  rw [Function.comp_apply, barrier, mul_sub, Real.rpow_add_of_nonneg (h.rho_nonneg y)
    zero_le_one h.barrierExp_pos.le, Real.rpow_one]

-- end internal

theorem barrier_reg (w : ℝ) : ContDiff ℝ 1 (barrier b w) := /-impl-/ by
  rw [h.barrier_rewrite]
  refine ContDiff.comp ((contDiff_id.mul contDiff_const).sub ?_) h.rho_reg
  simpa using Real.contDiff_rpow_const_of_le (n := 1) (p := 1 + barrierExp b)
    (by simpa using h.barrierExp_pos.le)

theorem barrier_smooth (w : ℝ) (hne : θ ≠ 0) : CAt ⊤ (barrier b w) θ := /-impl-/ by
  unfold barrier
  est [h.rho_smooth hne]
  exact (h.rho_pos.mpr hne).ne'

theorem fderiv_barrier (w : ℝ) (θ : X 2) :
    fderiv ℝ (barrier b w) θ =
      (w - (1 + barrierExp b) * rho b θ ^ barrierExp b) • fderiv ℝ (rho b) θ := /-impl-/ by
  rw [h.barrier_rewrite]
  have r : HasDerivAt (fun x : ℝ => x*w - x ^ (1 + barrierExp b))
      (w - (1 + barrierExp b) * rho b θ ^ barrierExp b) (rho b θ) := by
    simpa using! ((hasDerivAt_id' (rho b θ)).mul_const w).sub
      (Real.hasDerivAt_rpow_const (p := 1 + barrierExp b)
        (.inr (by simpa using h.barrierExp_pos.le)))
  exact (r.comp_hasFDerivAt θ (h.diff θ).hasFDerivAt).fderiv

end Weights
end Wedge
end

namespace Source.Good

open Wedge Cyl
variable {c : Config} {b : Rates}

theorem weights (h : Source.Good c b) : Weights b := /-impl-/ fun i =>
  ⟨(h.α_range i).1, (h.α_range i).2.trans (by norm_num)⟩

theorem αs_order (h : Source.Good c b) : αs b 0 < αs b 1 := /-impl-/
  div_lt_div_of_pos_right h.ordered.lt h.pos

theorem base_wt (h : Source.Good c b) (i : Fin 3) : αs b 0 ≤ wt b i := /-impl-/ by
  induction i using Fin.cases with
  | zero => simpa only [wt_succ, wt_zero] using (h.weights.wt_mem (Fin.succ 0)).2
  | succ i =>
    rw [wt_succ]
    fin_cases i
    · exact le_rfl
    · exact h.αs_order.le

end Source.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
