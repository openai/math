module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Neg
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Euclidean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Developing a negative, fixed parameters

Factorized stationary phase (Ci3). Pure version at fixed parameters. Given
the center, a local integral after removing the residual oscillation and
price is spelled out by `localShot`. `Reel` holds phase and amplitude
data for a family of these computations and the Wick terms are `Reel.rub`.

In `Reel.error_le` the overhead in the Wick error is only exponential in
the dimension (times a single high seminorm, **not raised to a power**).
The derivatives to check are local, in a space of dimension ten.

The `Reel.Grain` hypotheses, which may be checked in the fixed-dimensional
slot variables, ensure estimates on derivatives of Wick terms through
limited order; see `Reel.Grain.rub`. We estimate product jets by the contraction
argument of `Loom`; only baseline slot *values* need to satisfy a product-stability
condition. For example, localized amplitude factors can include cutoff bumps
without raising the cost.

Also:

* `Reel.Twin`: linearized comparison about the clean negative. For values
  of the Wick coefficients only the local, scaled-amplitude derivatives
  (and some scalars) have to be compared.
* `Reel.rubs_tint`: reader response by affine interpolation if slot factors
  carry the same dependence (enough to verify in the germ at the center).
* `Reel.lead_thread`: dominant response calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open MeasureTheory _root_.Filter
open scoped Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

-- Shortcut in the Fourier representation calculation.

@[reducible] local instance (priority := 2000) procComplex : NormedSpace ℂ Proc := inferInstance

section

variable {n : ℕ}

/-! ## Locator and local integral -/

def speck {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffBump (0 : E) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

def spot (x : E) : ℝ := (speck (E := E)) x

theorem spot_le {x : E} (h : spot x ≠ 0) : ‖x‖ ≤ 1 := by
  have h' : x ∈ Metric.ball 0 (speck (E := E)).rOut :=
    by rw [← speck.support_eq]; exact h
  exact (by simpa [Metric.mem_ball, speck] using h' : ‖x‖ < 1).le

theorem spot_eq_one {x : E} (h : ‖x‖ ≤ 1/2) : spot x = 1 :=
  speck.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, speck] using h)

@[simp] theorem spot_zero : spot (0:E) = 1 :=
  spot_eq_one (by norm_num)

theorem contDiff_spot {d : ℕ∞} : ContDiff ℝ d (spot (E := E)) := speck.contDiff
end

/-- Position variable component, zero for boundary variables. -/
def Y.x (y : Y n) (i : ℕ) : V 3 :=
  if i = 0 then 0 else
  if h : i-1 < n then fun a => y (.x ⟨i-1, h⟩ a)
  else 0

def locator (y : Y n) : ℝ :=
  spot (y .u) * ∏ i ∈ Finset.range (n+1),
    (spot (y.k i) * spot (y.x (i+1)) ^ 2)

/-- Local integral in price-removed units, after the spatial Jacobian at
entrance and with a factor K already included in the impulse case.
Typically `ask = (cost-1) log h - log(2π)`. -/
def localShot (N : Negative n) (z : W) (K R ask δ : ℝ) (center : Y n)
    (A : Y n → ℕ → Proc) : Proc :=
  (Real.exp ask * SP.weight (Ix n) K) •
    ∫ y, Micro.cis (K * (N.phase z y - z .q * (z .v + δ))) •
      locator (R⁻¹ • (y - center)) • strand 0 (n+1) (A y)

/-! ## Slot projections -/

abbrev Pix := Unit ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 3))
abbrev Patch := Pix → ℝ

namespace Patch

def u (p : Patch) := p (.inl ())
def k (p : Patch) : V 3 := fun a => p (.inr (.inl a))
def x (p : Patch) : V 3 := fun a => p (.inr (.inr (.inl a)))
def w (p : Patch) : V 3 := fun a => p (.inr (.inr (.inr a)))

def join (u : ℝ) (k x w : V 3) : Patch
  | .inl _ => u
  | .inr (.inl a) => k a
  | .inr (.inr (.inl a)) => x a
  | .inr (.inr (.inr a)) => w a

def edge (p : Patch) : ℝ :=
  spot p.u * (spot p.k * (spot p.x * spot p.w))

theorem norm_le {p : Patch} {r : ℝ} (hr : 0 ≤ r) :
    ‖p‖ ≤ r ↔ ‖p.u‖ ≤ r ∧ ‖p.k‖ ≤ r ∧ ‖p.x‖ ≤ r ∧ ‖p.w‖ ≤ r := by
  simp only [pi_norm_le_iff_of_nonneg hr]
  simp only [Pix, Sum.forall]
  exact and_congr ⟨fun h => h (), fun h _ => h⟩ Iff.rfl

theorem norm_le_edge {p : Patch} (h : edge p ≠ 0) : ‖p‖ ≤ 1 := by
  simp only [edge, mul_ne_zero_iff] at h
  exact (norm_le zero_le_one).mpr ⟨spot_le h.1, spot_le h.2.1, spot_le h.2.2.1,
    spot_le h.2.2.2⟩

theorem edge_eq_one {p : Patch} (h : ‖p‖ ≤ 1/2) : edge p = 1 := by
  obtain ⟨a,b,c,d⟩ := (norm_le (by norm_num)).mp h
  simp only [edge, spot_eq_one a, spot_eq_one b, spot_eq_one c, spot_eq_one d, one_mul]

theorem contDiff_edge {d : ℕ∞} : ContDiff ℝ d edge :=
  (contDiff_spot.comp (f := u) (contDiff_apply ..)).mul
    ((contDiff_spot.comp (f := k) (contDiff_pi.mpr fun _ => contDiff_apply ..)).mul
      ((contDiff_spot.comp (f := x) (contDiff_pi.mpr fun _ => contDiff_apply ..)).mul
        (contDiff_spot.comp (f := w) (contDiff_pi.mpr fun _ => contDiff_apply ..))))

end Patch

def crop (i : ℕ) (y : Y n) : Patch :=
  Patch.join (if i = 0 then y .u else 0) (y.k i) (y.x i) (y.x (i+1))

/-- Every coordinate restriction is either zero or a projection. -/
private theorem crop_cases (i : ℕ) (a : Pix) :
    (∀ y : Y n, crop i y a = 0) ∨ ∃ j : Ix n, ∀ y, crop i y a = y j := by
  rcases a with _|a|a|a
  all_goals
    simp only [crop, Patch.join]
    try unfold Y.k
    try unfold Y.x
    split_ifs <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, fun _ => rfl⟩

def focusP (i : ℕ) : Y n →L[ℝ] Patch :=
  LinearMap.toContinuousLinearMap {
    toFun := crop i
    map_add' := by
      intro x y; funext a
      rw [Pi.add_apply]
      rcases crop_cases (n := n) i a with h|⟨j,h⟩
      · simp only [h, add_zero]
      · simpa only [h] using Pi.add_apply x y j
    map_smul' := by
      intro r x; funext a
      rw [Pi.smul_apply, RingHom.id_apply]
      rcases crop_cases (n := n) i a with h|⟨j,h⟩
      · simp only [h, smul_zero]
      · simp only [h, Pi.smul_apply] }

theorem focusP_le (i : ℕ) (y : Y n) : ‖focusP i y‖ ≤ ‖y‖ := by
  change ‖crop i y‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun a => ?_)
  rcases crop_cases (n := n) i a with h|⟨j,h⟩
  · rw [h, norm_zero]; exact norm_nonneg _
  · rw [h]; exact norm_le_pi_norm ..

@[simp] theorem focusP_k (i : ℕ) (y : Y n) : (focusP i y).k = y.k i := rfl
@[simp] theorem focusP_x (i : ℕ) (y : Y n) : (focusP i y).x = y.x i := rfl
@[simp] theorem focusP_w (i : ℕ) (y : Y n) : (focusP i y).w = y.x (i+1) := rfl
@[simp] theorem focusP_u (i : ℕ) (y : Y n) :
    (focusP i y).u = if i = 0 then y .u else 0 := rfl

open Finset

theorem locator_eq (y : Y n) :
    locator y = ∏ i ∈ range (n+1), (focusP i y).edge := by
  simp only [locator, sq, Patch.edge, focusP_u, focusP_k, focusP_x, focusP_w,
    prod_mul_distrib]
  congr 1
  · rw [prod_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))
      (fun i _ hi => by rw [ite_eq_right hi, spot_zero]), ite_eq_left rfl]
  · congr 2
    rw [prod_range_succ, prod_range_succ' (fun i => spot (y.x i))]
    simp [Y.x]

theorem norm_le_locator {y : Y n} (h : locator y ≠ 0) : ‖y‖ ≤ 1 := by
  simp only [locator, sq, mul_ne_zero_iff, prod_ne_zero_iff, mem_range] at h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
  refine Ix.cases j (spot_le h.1) (fun i a => ?_) (fun i a => ?_)
  · have t := spot_le (h.2 i i.isLt).1
    rw [Y.k_idx] at t
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp t a
  · have t := spot_le (h.2 i (by omega)).2.1
    simp [Y.x] at t
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp t a

theorem locator_eq_one {y : Y n} (h : ‖y‖ ≤ 1/2) : locator y = 1 := by
  rw [locator_eq]
  exact prod_eq_one (fun i _ => Patch.edge_eq_one ((focusP_le i y).trans h))

namespace Negative

variable (N : Negative n) (z : W)

/-- Left (incoming) spatial position in a slot, as function of its projection. -/
def fst (i : ℕ) (p : Patch) : V 3 := if i = 0 then N.left z p.u else p.x

/-- Right spatial position in a slot. -/
def snd (i : ℕ) (p : Patch) : V 3 := if i = n then N.right z else p.w

theorem fst_focus {i : ℕ} (h : i ≤ n) (y : Y n) :
    N.fst z i (focusP i y) = N.x z y i := by
  rcases i with _ | i
  · simp [fst]
  · simp [fst, x, Y.x, show i < n from h]

theorem snd_focus {i : ℕ} (h : i ≤ n) (y : Y n) :
    N.snd z i (focusP i y) = N.x z y (i+1) := by
  rcases h.eq_or_lt with rfl | h
  · simp [snd]
  · simp [snd, h.ne, x, Y.x, h]

def flare (i : ℕ) (p : Patch) : ℝ :=
  (if i = 0 then z .q * p.u else 0) +
    (N.S (N.time z i) (N.time z (i+1)) (N.snd z i p) p.k - N.fst z i p ⬝ᵥ p.k)

theorem phase_eq : N.phase z =
    fun y => ∑ i ∈ range (n+1), N.flare z i (focusP i y) := by
  funext y
  simp only [phase, flare, sum_add_distrib, focusP_k, focusP_u]
  congr 1
  · simp
  · refine sum_congr rfl fun i hi => ?_
    have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [fst_focus N z h, snd_focus N z h]
    rfl

variable {N z} {c : Y n}

theorem cd_phase {d : WithTop ℕ∞}
    (h : ∀ i ≤ n, ContDiffAt ℝ d (N.flare z i) (focusP i c)) :
    ContDiffAt ℝ d (N.phase z) c :=
  phase_eq N z ▸ ContDiffAt.sum fun i hi =>
    (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))).comp _ (focusP i).contDiff.contDiffAt

theorem jet_phase {d : ℕ} (h : ∀ i ≤ n, ContDiffAt ℝ d (N.flare z i) (focusP i c))
    (u : Fin d → Y n) :
    iteratedFDeriv ℝ d (N.phase z) c u =
      ∑ i ∈ range (n+1),
        iteratedFDeriv ℝ d (N.flare z i) (focusP i c) (fun j => focusP i (u j)) := by
  have cd : ∀ i ∈ range (n+1), ContDiffAt ℝ d (fun y => N.flare z i (focusP i y)) c :=
    fun i hi => (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))).comp _ (focusP i).contDiff.contDiffAt
  rw [phase_eq, iteratedFDeriv_fun_sum_apply cd, _root_.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [iteratedFDeriv_comp_clm _ (h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))]
  rfl

theorem phase_hess (hc : ContDiffAt ℝ 2 (N.phase z) c) (u : Fin 2 → Y n) :
    iteratedFDeriv ℝ 2 (N.phase z) c u = u 1 ⬝ᵥ (N.H z c *ᵥ u 0) := by
  let L : (Y n →L[ℝ] ℝ) →L[ℝ] Y n :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
  have h : N.grad z = L ∘ fderiv ℝ (N.phase z) := rfl
  have d := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, H, jacmat_mulVec, h, fderiv_comp _ L.differentiableAt d,
    L.fderiv, clm_apply_eq_sum _ (u 1)]
  rfl

def cloud (f : Patch → ℝ) (x v : Patch) :=
  f (x+v) - (f x + iteratedFDeriv ℝ 1 f x (fun _ => v) +
    iteratedFDeriv ℝ 2 f x (fun _ => v) / 2)

theorem phase_crit (h : ∀ i ≤ n, ContDiffAt ℝ 2 (N.flare z i) (focusP i c))
    (crit : N.grad z c = 0) (v : Y n) :
    N.phase z (c + v) = N.phase z c + SP.quad (N.H z c) v +
      ∑ i ∈ range (n+1), cloud (N.flare z i) (focusP i c) (focusP i v) := by
  have a := jet_phase (d := 2) h (fun _ => v)
  rw [phase_hess (cd_phase h)] at a
  have b := jet_phase (d := 1) (fun i hi => (h i hi).of_le (by norm_num)) (fun _ => v)
  rw [iteratedFDeriv_one_apply, fderiv_apply_eq_sum_pd] at b
  change v ⬝ᵥ N.grad z c = _ at b
  rw [crit, dotProduct_zero] at b
  simp only [SP.quad, cloud, sum_sub_distrib, sum_add_distrib, ← sum_div, ← b, ← a]
  rw [phase_eq]
  simp only [map_add]
  abel

end Negative

/-! ## Quadratic reduction -/

structure Reel (n : ℕ) where
  N : Negative n
  K : ℝ
  R : ℝ
  ask : ℝ
  δ : ℝ
  center : W → Y n
  /-- Log of per-slot normalization. -/
  light : W → ℕ → ℝ
  base : W → ℕ → Patch → Proc
  /-- First-order correction to local amplitude.
  Used for reader linearizations as well as the unperturbed symbol (use zero). -/
  ray : W → ℕ → Patch → Proc
  deriving Inhabited

namespace Reel

open SP Micro

variable (F : Reel n) (z : W)

def H := F.N.H z (F.center z)

/-- Frequency after zooming. -/
def gain := F.K * F.R ^ 2

def raw (y : Y n) (i : ℕ) := F.base z i (focusP i y)

def total : ℂ := logFre (F.H z) + (F.ask + ∑ i ∈ range (n+1), F.light z i : ℝ)

def aura := (F.total z).exp

def fringe := F.K * (F.N.phase z (F.center z) - z .q * (z .v + F.δ))

def sheen := F.aura z * cis (F.fringe z)

def atP (i : ℕ) (p : Patch) := focusP i (F.center z) + F.R • p

def swirl (i : ℕ) (p : Patch) :=
  F.K * Negative.cloud (F.N.flare z i) (focusP i (F.center z)) (F.R • p)

def shade (i : ℕ) (p : Patch) :=
  cis (F.swirl z i p) * (Real.exp (-F.light z i) : ℂ)

/-- Local factor. -/
def tile (i : ℕ) (p : Patch) := F.shade z i p • F.base z i (F.atP z i p)

def tilt (i : ℕ) (p : Patch) := F.shade z i p • F.ray z i (F.atP z i p)

/-- Product with first-order corrections. -/
def mosaic (y : Y n) :=
  thread 0 (n+1) (fun i => F.tile z i (focusP i y)) (fun i => F.tilt z i (focusP i y))

/-- A Wick term at the origin, without locator bumps. -/
def rub (j : ℕ) :=
  F.sheen z • wick (F.H z)⁻¹ F.gain j (F.mosaic z)

def rubs (j : ℕ) := ∑ m ∈ range j, F.rub z m

def shot := localShot F.N z F.K F.R F.ask F.δ (F.center z) (F.raw z)

def frame (i : ℕ) (p : Patch) := p.edge • F.tile z i p

def matte (y : Y n) :=
  strand 0 (n+1) (fun i => F.frame z i (focusP i y))

end Reel

lemma strand_smul {R A : Type*} [CommMonoid R] [Monoid A] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (c : ℕ → R) (g : ℕ → A) {l m : ℕ} (h : l ≤ m) :
    strand l m (fun i => c i • g i) =
      (∏ i ∈ Ico l m, c i) • strand l m g := by
  induction m, h using Nat.le_induction with
  | base => simp [strand_self]
  | succ m h ih =>
      rw [strand_succ _ h, strand_succ _ h, ih, smul_mul_assoc,
        mul_smul_comm, smul_smul, prod_Ico_succ_top h, mul_comm (c m)]

lemma strand_smul_zero {R A : Type*} [CommMonoid R] [Monoid A] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    (c : ℕ → R) (g : ℕ → A) (m : ℕ) :
    strand 0 m (fun i => c i • g i) =
      (∏ i ∈ range m, c i) • strand 0 m g := by
  simpa using strand_smul c g (Nat.zero_le m)

namespace Reel
open SP Micro
variable (F : Reel n) (z : W)

theorem mosaic_plain (h : F.ray z = 0) (y : Y n) :
    F.mosaic z y = strand 0 (n+1) (fun i => F.tile z i (focusP i y)) := by
  simp [mosaic, thread, tilt, h]

theorem matte_locator (y : Y n) :
    F.matte z y = locator y • strand 0 (n+1) (fun i => F.tile z i (focusP i y)) := by
  rw [locator_eq]
  exact strand_smul_zero ..

private def load : ℂ :=
  Real.exp (F.ask + ∑ i ∈ range (n+1), F.light z i) * cis (F.fringe z)

private theorem sheen_eq : F.sheen z = F.load z * fre (F.H z) := by
  unfold sheen load aura total fre
  rw [Complex.exp_add, Complex.ofReal_exp]
  ac_rfl

/-- Smooth enough to maintain criticality, at this point. -/
structure Focused : Prop where
  peak : F.N.grad z (F.center z) = 0
  smooth : ∀ i ≤ n, ContDiffAt ℝ 2 (F.N.flare z i) (focusP i (F.center z))

variable {F z}

private theorem phases (h : F.Focused z) (y : Y n) :
    F.K * (F.N.phase z (F.center z + F.R • y) - z .q * (z .v + F.δ)) =
      F.fringe z + F.gain * quad (F.H z) y +
      ∑ i ∈ range (n+1), F.swirl z i (focusP i y) := by
  rw [Negative.phase_crit h.smooth h.peak]
  simp only [swirl, map_smul, ← mul_sum]
  unfold fringe gain quad H
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private def view (F : Reel n) (z : W) (v : Y n) :=
  cis (F.K * (F.N.phase z v - z .q * (z .v + F.δ))) •
    locator (F.R⁻¹ • (v - F.center z)) • strand 0 (n+1) (F.raw z v)

private theorem step (h : F.Focused z) (hr : 0 < F.R) (y : Y n) :
    Real.exp F.ask • F.view z (F.center z + F.R • y) =
    F.load z • cis (F.gain * quad (F.H z) y) • F.matte z y := by
  have tile_eq : (fun i => F.tile z i (focusP i y)) =
      (fun i => F.shade z i (focusP i y) • F.raw z (F.center z + F.R • y) i) := by
    simp only [tile, atP, raw, map_add, map_smul]
  rw [view, phases h, cis_add, cis_add, add_sub_cancel_left, inv_smul_smul₀ hr.ne',
    matte_locator, tile_eq, strand_smul_zero]
  simp only [shade, prod_mul_distrib, ← cis_sum, ← Complex.ofReal_prod, ← Real.exp_sum,
    sum_neg_distrib]
  simp only [load, ← Complex.coe_smul, smul_smul]
  have e : Real.exp F.ask = Real.exp (F.ask + ∑ i ∈ range (n+1), F.light z i) *
      Real.exp (-(∑ i ∈ range (n+1), F.light z i)) := by rw [← Real.exp_add, add_neg_cancel_right]
  rw [e, Complex.ofReal_mul]
  ac_rfl

private theorem rescale (h : F.Focused z) (hr : 0 < F.R) :
    F.shot z = F.load z • weight (Ix n) F.gain •
      ∫ y, cis (F.gain * quad (F.H z) y) • F.matte z y := by
  have w : weight (Ix n) F.gain = weight (Ix n) F.K * F.R ^ Fintype.card (Ix n) := by
    unfold weight gain
    rw [mul_div_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hr.le, mul_pow]
  rw [smul_comm, ← integral_smul]
  simp_rw [← step h hr]
  rw [integral_smul, Measure.integral_comp_smul volume
      (fun y => F.view z (F.center z + y)),
    integral_add_left_eq_self, Module.finrank_fintype_fun_eq_card, w]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_smul, smul_smul,
    mul_right_comm _ _ (Real.exp _), mul_assoc, mul_inv_cancel₀ (pow_pos hr _).ne', mul_one,
    mul_comm]
  rfl

private theorem diff (h : F.Focused z) (hr : 0 < F.R) (ray : F.ray z = 0) (j : ℕ) :
    F.shot z - F.rubs z j = F.load z • error (F.H z) F.gain j (F.matte z) := by
  have e : F.mosaic z =ᶠ[𝓝 0] F.matte z := by
    filter_upwards [Metric.closedBall_mem_nhds 0 (show (0:ℝ) < 1/2 by norm_num)] with y hy
    rw [mosaic_plain F z ray, matte_locator, locator_eq_one, one_smul]
    simpa [Metric.mem_closedBall] using hy
  rw [rescale h hr, error, smul_sub, smul_smul (F.load z) (fre _), ← sheen_eq]
  simp only [rubs, rub, ← Finset.smul_sum, wick, e.pds_eq]

/-! ## Compact factors -/

def sizeOrder (k : ℕ) := Fintype.card Pix + 1 + k

structure Size (F : Reel n) (z : W) (k : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  cd : ∀ i ≤ n, ContDiff ℝ (sizeOrder k) (F.frame z i)
  bound : ∀ i ≤ n, ∀ p, jnorm (sizeOrder k) (F.frame z i) p ≤ B

variable {k : ℕ} {B T : ℝ}

private theorem Size.pds (h : F.Size z k B) (i : ℕ) (hi : i ≤ n)
    (l : List Pix) (hl : l.length ≤ sizeOrder k) (p : Patch) :
    ‖SmoothBranching.pds l (F.frame z i) p‖ ≤ B :=
  (norm_pds_le ((h.cd i hi).contDiffAt.of_le (Nat.cast_le.mpr hl))).trans
    ((iteratedFDeriv_le_jnorm hl).trans (h.bound i hi p))

private theorem frame_rep (low : F.Size z 0 B) (high : F.Size z k T)
    {i : ℕ} (hi : i ≤ n) :
    Rep k 1 (cost Pix 0 * B) (cost Pix k * T) (F.frame z i) := by
  have hs : tsupport (F.frame z i) ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
    have he : p.edge ≠ 0 := fun e => hp (by rw [frame, e, zero_smul])
    simpa [Metric.mem_closedBall] using Patch.norm_le_edge he
  exact rep_compact k (high.cd i hi) hs low.one (low.pds i hi) (high.pds i hi)

def breadth : ℝ := Fintype.card Pix + 1

private theorem factor_rep (low : F.Size z 0 B) (high : F.Size z k T)
    {i : ℕ} (hi : i ≤ n) :
    Rep k breadth (cost Pix 0 * B) (cost Pix k * T)
      (fun y : Y n => F.frame z i (focusP i y)) := by
  let L := (focusP (n := n) i).toLinearMap
  have hn : ‖LinearMap.toMatrix' L‖ ≤ 1 := by
    refine (Matrix.norm_le_iff zero_le_one).mpr fun a b => ?_
    rw [LinearMap.toMatrix'_apply]
    refine (norm_le_pi_norm _ _).trans ((focusP_le i _).trans ?_)
    simp [Pi.norm_single]
  have h : 1 ≤ breadth := le_add_of_nonneg_left (Nat.cast_nonneg _)
  simpa only [one_mul, LinearMap.toMatrix'_mulVec] using!
    (frame_rep low high hi).pull (LinearMap.toMatrix' L) h
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) hn).trans
        (le_add_of_nonneg_right zero_le_one))

def multBilin : Proc →L[ℂ] Proc →L[ℂ] Proc :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ Proc))

private theorem multBilin_bound (x y : Proc) :
    ‖multBilin x y‖ ≤ (1 + ‖multBilin‖) * (‖x‖ * ‖y‖) := by
  rw [← mul_assoc]
  exact (multBilin.le_opNorm₂ x y).trans (by gcongr; exact le_add_of_nonneg_left zero_le_one)

private theorem matte_rep (low : F.Size z 0 B) (high : F.Size z k T) :
    Rep k (1 + (n+1 : ℕ) * breadth)
      (((1 + ‖multBilin‖) * (cost Pix 0 * B)) ^ (n+1))
      (cost Pix k * T) (F.matte z) := by
  suffices ∀ m ≤ n+1, Rep k (1 + m * breadth)
      (((1 + ‖multBilin‖) * (cost Pix 0 * B)) ^ m)
      (cost Pix k * T)
      (fun y : Y n => strand 0 m (fun i => F.frame z i (focusP i y))) from
    this _ le_rfl
  intro m hm
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, strand_self]
      exact Rep.const _ _ norm_one.le (by
        rw [norm_one, one_mul]
        exact one_le_mul_of_one_le_of_one_le (one_le_cost ..) high.one)
  | succ m ih =>
      have r := (factor_rep low high (Nat.le_of_succ_le_succ hm)).bilin
        (ih (Nat.le_of_succ_le hm)) multBilin (by positivity) multBilin_bound
      simp only [strand_succ _ (Nat.zero_le _)]
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul, ← add_assoc, add_comm _ breadth, mul_assoc]
      exact r

private theorem Size.int (h : F.Size z k B) : Integrable (F.matte z) := by
  have cp : HasCompactSupport (F.matte z) := by
    refine (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall)
    have ne : locator y ≠ 0 := fun e => hy (by rw [matte_locator, e, zero_smul])
    simpa [Metric.mem_closedBall] using norm_le_locator ne
  suffices ∀ m ≤ n+1, Continuous
      (fun y : Y n => strand 0 m (fun i => F.frame z i (focusP i y))) from
    (this _ le_rfl).integrable_of_hasCompactSupport cp
  intro m hm
  induction m with
  | zero =>
      simp only [strand_self]
      exact continuous_const
  | succ m ih =>
      simp only [strand_succ _ (Nat.zero_le _)]
      exact ((h.cd m (Nat.le_of_succ_le_succ hm)).continuous.comp
        (focusP m).continuous).mul (ih (Nat.le_of_succ_le hm))

private theorem main (h : F.Focused z) (hr : 0 < F.R) (hK : 0 < F.K)
    (hg : Good (F.H z)) (ray : F.ray z = 0)
    (j : ℕ) (low : F.Size z 0 B) (high : F.Size z (2*j) T) :
    ‖F.shot z - F.rubs z j‖ ≤ ‖F.aura z‖ *
      (((Fintype.card (Ix n) : ℝ)^2 * ‖(F.H z)⁻¹‖ / F.gain)^j *
        ((1 + (n+1 : ℕ) * breadth)^(2*j) *
          (((1 + ‖multBilin‖) * (cost Pix 0 * B))^(n+1) * (cost Pix (2*j) * T)))) := by
  rw [diff h hr ray, norm_smul]
  have hp : 0 < F.gain := mul_pos hK (pow_pos hr _)
  refine (mul_le_mul_of_nonneg_left ((matte_rep low high).error_le hg hp low.int)
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← norm_mul, ← sheen_eq, sheen, norm_mul, norm_cis, mul_one]

end Reel
end

/-! ## Slow-depth Wick accuracy -/

open Ultra Param
local notation "yc" => Budget.level YY
section
variable {b : Budget} {ι : Hy Type} [∀ [UIdx], Nonempty ι]
    [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]

lemma Safe.inv_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : Hy ℕ} {A : Family (E → Matrix ι ι ℝ)}
    (g : Safe b (A 0)) (hk : b.PowClosed k)
    (h : ∀ i j : Family ι, JetAt b k 1 (fun x => A x i j) 0)
    (i j : Family ι) :
    JetAt b k 1 (fun x => (A x)⁻¹ i j) 0 :=
  jet_inverse hk g.card h (g.good.mono fun h => h.2) g.inv i j

lemma Safe.inv_diff {X : Hy ℝ} {A B : Family (Matrix ι ι ℝ)}
    (g : Safe b A) (g' : Safe b B)
    (h : Entries b X (A - B)) : Entries b X (A⁻¹ - B⁻¹) :=
  Entries.inv_diff g.card (g.good.mono fun h => h.2)
    (g'.good.mono fun h => h.2) g.inv g'.inv h

end

private theorem backdrop {k : Hy ℕ} (hk : Std YY k) {p : Hy Patch} (hp : Ev (‖p‖ ≤ 1)) :
    JetAt yc k 1 Patch.edge p := by
  have cd (m : ℕ) : ContDiff ℝ m Patch.edge := by
    simpa using (Patch.contDiff_edge (d := m))
  have c (m : ℕ) : ∃ C : ℝ, ∀ p, ‖p‖ ≤ 1 → jnorm m Patch.edge p ≤ C := by
    obtain ⟨C,h⟩ := ((isCompact_closedBall (0:Patch) 1).image
      (continuous_iff_continuousAt.mpr (fun _ => (cd m).contDiffAt.continuousAt_jnorm))).bddAbove
    exact ⟨C, fun p hp => h ⟨p, by simpa [Metric.mem_closedBall] using hp, rfl⟩⟩
  choose B h using c
  refine JetAt.of_bound (hk.map B).level_bound ?_
  exact hp.mono fun hp => ⟨(cd _).contDiffAt, h _ _ hp⟩

/-- Exponential losses along the bridge are at worst moderate. -/
theorem span_exp [Scale] (h : Scale.Ok) {x : Hy ℝ} (hx : x ≲[yc] L) :
    Real.exp x ≲[powb] 1 := by
  obtain ⟨C,⟨D,hD,e⟩,_,g⟩ := hx
  refine h.powb_iff.mpr ⟨-D, hD.map (- ·), ?_⟩
  filter_upwards [h.pos, h.L_pos, e, g] with _ hp hl e g
  rw [Real.rpow_def_of_pos hp, mul_neg, ← neg_mul, ← Real.log_inv, mul_comm,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  rw [abs_of_pos hl] at g
  exact (le_abs_self _).trans (g.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) hl.le))

theorem span_pow [Scale] (h : Scale.Ok) {x : Hy ℝ} (hx : x ≲[yc] 1)
    {m : Hy ℕ} (hm : ↑m ≲[yc] L) : x ^ m ≲[powb] 1 := by
  have v : m * |x| ≲[yc] L := by ugrow [hm, hx]
  refine .trans (.of_abs_le (.of_forall ?_)) (span_exp h v)
  intro
  rw [abs_pow, abs_of_pos (Real.exp_pos _), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) _

namespace Reel

variable [Scale] {n : Hy ℕ} {F : Family (Reel n)} {z : Hy W}

/-- Certificates for pointwise expansion. -/
structure SetUp (F : Family (Reel n)) (z : Hy W) : Prop where
  short : ↑(n+1 : ℕ) ≲[yc] L
  K : Ev (0 < F.K)
  radius : Ev (0 < F.R)
  focus : Ev (F.Focused z)
  actual : Ev (F.ray z = 0)
  safe : Safe sub (F.H z)
  aura : ‖F.aura z‖ ≲[sub] 1
  tile {k : Hy ℕ} : Std YY k → ∀ {i : Hy ℕ}, Ev (i ≤ n) →
    ∀ {p : Hy Patch}, Ev (‖p‖ ≤ 1) → JetAt yc k 1 (F.tile z i) p

private theorem SetUp.frame (s : SetUp F z) {k : Hy ℕ} (hk : Std YY k)
    {i : Hy ℕ} (hi : Ev (i ≤ n)) (p : Hy Patch) : JetAt yc k 1 (F.frame z i) p := by
  by_cases hp : Ev (‖p‖ ≤ 1)
  · simpa only [one_mul] using!
      (backdrop hk hp).smul (s.tile hk hi hp) ((Budget.level_powers YY) hk)
  · refine JetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hp] with _ hp
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hp))]
      with q hq
    have edge : q.edge = 0 := by
      by_contra e
      exact not_lt_of_ge (Patch.norm_le_edge e) hq
    simp only [Reel.frame, edge, zero_smul]

private theorem SetUp.size (s : SetUp F z) {k : Hy ℕ} (hk : Std YY k) :
    ∃ B : Hy ℝ, B ≲[yc] 1 ∧ Ev (F.Size z k B) := by
  obtain ⟨C,hC,_,g⟩ := jetAt_uniform yc (fun x : ℕ × Patch => x.1 ≤ n)
    (fun _ => sizeOrder k) (fun _ => 1) (fun x => F.frame z x.1) Prod.snd
    (fun _ hi => s.frame (hk.map sizeOrder) hi _)
  refine ⟨max 1 C, .max .rfl hC, ?_⟩
  filter_upwards [g] with _ g
  refine ⟨le_max_left .., fun i hi => contDiff_iff_contDiffAt.mpr
    fun p => (g (i,p) hi).1, fun i hi p => (g (i,p) hi).2.trans ?_⟩
  simp

open SP in
/-- Wick error with a single overhead, moderate and independent of depth. -/
theorem error_le (h : Scale.Ok) (s : SetUp F z) :
    ∃ C : Hy ℝ, C ≲[powb] 1 ∧ ∀ {j : Hy ℕ}, Std YY j →
      ‖F.shot z - F.rubs z j‖ ≲[sub] C * (F.gain⁻¹)^j := by
  obtain ⟨B,hB,low⟩ := s.size (.const 0)
  let c : Hy ℝ := (1 + ‖multBilin‖) * (cost Pix 0 * B)
  have e : c ≲[yc] 1 := by
    unfold c
    ugrow [hB]
  refine ⟨_, span_pow h e s.short, ?_⟩
  intro j hj
  have hk := hj.map (2 * ·)
  obtain ⟨T,hT,high⟩ := s.size hk
  have a : ((Fintype.card (Ix n) : ℝ)^2 * ‖(F.H z)⁻¹‖)^j ≲[sub] 1 := by
    refine sub_powers hj ?_
    ugrow [s.safe.card, s.safe.inv.norm]
  have b : (1 + (n+1 : ℕ) * breadth)^(2*j) ≲[sub] 1 := by
    refine sub_powers hk ?_
    ugrow [s.short.mono level_le_sub, h.L_sub]
  have t : cost Pix (2*j) * T ≲[sub] 1 := by
    suffices cost Pix (2*j) * T ≲[yc] 1 from this.mono level_le_sub
    ugrow [(hk.map (cost Pix)).level_bound, hT]
  have e' : Ev (‖F.shot z - F.rubs z j‖ ≤ ‖F.aura z‖ *
      ((((Fintype.card (Ix n) : ℝ)^2 * ‖(F.H z)⁻¹‖)^j * F.gain⁻¹^j) *
        ((1 + (n+1 : ℕ) * breadth)^(2*j) * (c^(n+1) * (cost Pix (2*j) * T))))) := by
    filter_upwards [s.focus,s.radius,s.K,s.safe.good,s.actual,low,high] with
      _ f r K g R l u
    rw [← mul_pow, ← div_eq_mul_inv]
    exact main f r K g R j l u
  refine .trans (.of_le (.of_forall (norm_nonneg _)) e') ?_
  ugrow [a,b,t,s.aura]

end Reel
/-! ## Keeping the mosaics steady -/

open SP Micro

section Holding

variable [Scale] {n : Hy ℕ} {w w' : Hy (ℕ → Proc)} {X : Hy ℝ}

/-- Baseline consecutive products are bounded. -/
def Held (n : Hy ℕ) (w : Hy (ℕ → Proc)) : Prop :=
  ∀ s t : Hy ℕ, Ev (s ≤ t ∧ t ≤ n+1) → ‖strand s t w‖ ≲[sub] 1

lemma Held.entry (h : Held n w) {i : Hy ℕ} (hi : Ev (i ≤ n)) :
    ‖w i‖ ≲[sub] 1 := by
  simpa only [strand_succ _ le_rfl, strand_self, mul_one] using h i (i+1)
    (hi.mono fun hi => ⟨Nat.le_succ i, Nat.succ_le_succ hi⟩)

lemma Held.transfer (h : Held n w) (hn : ↑(n+1 : ℕ) ≲[sub] 1)
    (hX : X ≺[sub] 1) (hd : ∀ i : Hy ℕ, Ev (i ≤ n) → ‖w' i - w i‖ ≲[sub] X) :
    Held n w' := by
  have v : Threaded sub 0 (n+1) (fun _ : ℝ => w') := by
    refine Threaded.of_anchor (sub_powers (.const 0)) hn w h (fun i hi => JetAt.const ?_)
      hX (fun i hi => hd i (hi.mono Nat.lt_succ_iff.mp))
    have e := hi.mono Nat.lt_succ_iff.mp
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (((hd i e).trans hX.bound).add (h.entry e))
    exact .of_forall (norm_le_norm_sub_add ..)
  exact fun _ _ h => (v _ _ h).val

lemma Held.strand_diff (h : Held n w) (h' : Held n w') (hn : ↑(n+1 : ℕ) ≲[sub] 1)
    (hd : ∀ i : Hy ℕ, Ev (i ≤ n) → ‖w' i - w i‖ ≲[sub] X)
    {s t : Hy ℕ} (st : Ev (s ≤ t ∧ t ≤ n+1)) :
    ‖strand s t w' - strand s t w‖ ≲[sub] X :=
  (Threaded.diff (f := fun _ : ℝ => w') (g := fun _ => w)
    (sub_powers (.const 0)) hn
    (fun _ _ e => JetAt.const (h' _ _ e))
    (fun _ _ e => JetAt.const (h _ _ e))
    (fun _ e => JetAt.const (hd _ (e.mono Nat.lt_succ_iff.mp))) st).val

end Holding

section Ply

variable [Scale]
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : Hy ℕ}

private theorem clip (hk : Std YY k)
    {T : Hy (G →L[ℝ] E)} (hT : Ev (‖T‖ ≤ 1)) {X : Hy ℝ} {f : Hy (E → Proc)}
    (hf : JetAt sub k X f 0) : JetAt sub k X (fun x => f (T x)) 0 :=
  (JetAt.of_clm (.of_le (.of_forall (norm_nonneg _)) hT) (by
    simp only [map_zero, norm_zero]; ugrow [])).comp_left (by simpa using hf) (sub_powers hk)

theorem cloud_exp (hk : Std YY k) {f : Hy (E → ℂ)} {x : Hy E}
    (hf : JetAt sub k 1 f x) (hv : ‖(f x).exp‖ ≲[sub] 1) :
    JetAt sub k 1 (fun y => (f y).exp) x := by
  have e : JetAt sub k 1 Complex.exp 0 :=
    ⟨.of_forall (by intro; exact Complex.contDiff_exp.contDiffAt),
      (hk.map (fun k => jnorm k Complex.exp 0)).level_bound.mono level_le_sub⟩
  have d := hf.sub (JetAt.const hf.val)
  have t := d.comp_left (g := Complex.exp) (A := 1) (by simpa using e) (sub_powers hk)
  refine ((t.mul (.const hv) (sub_powers hk)).mono (by ugrow [])).congr ?_
  exact .of_forall (.of_forall fun y => by simp only [← Complex.exp_add, sub_add_cancel])

theorem cloud_cis (hk : Std YY k) {f : Hy (E → ℝ)} {x : Hy E}
    (hf : JetAt sub k 1 f x) : JetAt sub k 1 (fun y => cis (f y)) x :=
  cloud_exp hk (hf.map (Complex.I • Complex.ofRealCLM)) (by
    change ‖cis (f x)‖ ≲[sub] 1
    simp only [norm_cis]
    exact .rfl)

theorem cloud_exp_diff {a b : Hy ℂ} {X : Hy ℝ} (hX : X ≺[sub] 1)
    (hb : ‖b.exp‖ ≲[sub] 1) (hd : ‖a - b‖ ≲[sub] X) :
    ‖a.exp - b.exp‖ ≲[sub] X := by
  have e : ‖a - b‖ ≺[sub] 1 := by ugrow [hd,hX]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (.mul_right (.mul_left (.const 2) hd) hb)
  filter_upwards [e.strict.lt] with _ e
  rw [abs_norm, abs_one] at e
  have w : a.exp - b.exp = ((a-b).exp-1) * b.exp := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel]
  rw [w, norm_mul]
  exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le e.le) (norm_nonneg _)

end Ply

def zoom (z : W) (σ : ℝ) (x : W) := z + σ • x

@[simp] lemma zoom_zero (z : W) (σ : ℝ) : zoom z σ 0 = z := by simp [zoom]

namespace Reel

variable [Scale] {n : Hy ℕ} {F G : Family (Reel n)} {z : Hy W}
variable {σ : Hy ℝ} {k : Hy ℕ}

/-- Baseline size control at one parameter value. -/
structure Balanced (F : Family (Reel n)) (z : Hy W) : Prop where
  length : ↑(n+1 : ℕ) ≲[sub] 1
  ask : F.ask ≲[sub] 1
  safe : Safe sub (F.H z)
  aura : ‖F.aura z‖ ≲[sub] 1
  held : Held n (fun i => F.tile z i 0)

/-- Product estimates in scaled external coordinates. -/
structure Grain (F : Family (Reel n)) (z : Hy W) (σ : Hy ℝ) (k : Hy ℕ) : Prop
    extends Balanced F z where
  depth : Std YY k
  light {i : Hy ℕ} : Ev (i ≤ n) →
    JetAt sub k 1 (fun x => F.light (zoom z σ x) i) 0
  H (a b : Family (Ix n)) : JetAt sub k 1 (fun x => F.H (zoom z σ x) a b) 0
  fringe : JetAt sub k 1 (fun x => F.fringe (zoom z σ x)) 0
  tile {i : Hy ℕ} : Ev (i ≤ n) →
    JetAt sub k 1 (fun x : W × Patch => F.tile (zoom z σ x.1) i x.2) 0
  tilt {i : Hy ℕ} : Ev (i ≤ n) →
    JetAt sub k 1 (fun x : W × Patch => F.tilt (zoom z σ x.1) i x.2) 0

namespace Grain

variable (g : Grain F z σ k)
include g

theorem of_le {j : Hy ℕ} (hj : Ev (j ≤ k)) : Grain F z σ j :=
  ⟨g.toBalanced, g.depth.of_le hj, fun e => (g.light e).of_le hj,
    fun _ _ => (g.H ..).of_le hj, g.fringe.of_le hj,
    fun e => (g.tile e).of_le hj, fun e => (g.tilt e).of_le hj⟩

theorem total : JetAt sub k 1 (fun x => F.total (zoom z σ x)) 0 := by
  have s := mend_sum (s := Finset.range (n+1))
    (f := fun i x => F.light (zoom z σ x) i)
    (by simpa only [Finset.card_range] using g.length)
    (fun _ m => g.light (m.mono fun h => Nat.lt_succ_iff.mp (Finset.mem_range.mp h)))
  have a : ‖F.ask‖ ≲[sub] 1 := by ugrow [g.ask]
  have d := Safe.logFre_jet (A := fun x => F.H (zoom z σ x))
    (sub_powers g.depth) (by simpa using g.safe) g.H
  exact d.add (((JetAt.const a).add s).map Complex.ofRealCLM)

theorem aura_jet : JetAt sub k 1 (fun x => F.aura (zoom z σ x)) 0 :=
  cloud_exp g.depth g.total (by simp only [zoom_zero]; exact g.aura)

theorem sheen : JetAt sub k 1 (fun x => F.sheen (zoom z σ x)) 0 :=
  (g.aura_jet.mul (cloud_cis g.depth g.fringe) (sub_powers g.depth)).mono (by ugrow [])

theorem inv (a b : Family (Ix n)) :
    JetAt sub k 1 (fun x => (F.H (zoom z σ x))⁻¹ a b) 0 :=
  Safe.inv_jet (A := fun x => F.H (zoom z σ x))
    (by simpa only [zoom_zero] using g.safe)
    (sub_powers g.depth) g.H a b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Products along arbitrary fixed-domain joint tests. -/
theorem weft (M : Family (E →L[ℝ] W × Y n)) (hM : Ev (‖M‖ ≤ 1)) :
    Threaded sub k (n+1)
      (fun x i => F.tile (zoom z σ (M x).1) i (focusP i (M x).2)) ∧
    ∀ i : Hy ℕ, Ev (i < n+1) →
      JetAt sub k 1 (fun x => F.tilt (zoom z σ (M x).1) i (focusP i (M x).2)) 0 := by
  let T : Hy (ℕ → E →L[ℝ] W × Patch) := fun i =>
    (((ContinuousLinearMap.fst ..).prod ((focusP i).comp (ContinuousLinearMap.snd ..))).comp M)
  have e (i : Hy ℕ) : Ev (‖T i‖ ≤ 1) := by
    filter_upwards [hM] with _ h
    refine (T i).opNorm_le_bound zero_le_one (fun x => ?_)
    refine le_trans ?_ ((M.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    exact max_le (le_max_left ..) ((focusP_le i _).trans (le_max_right ..))
  refine ⟨?_, fun i hi => clip g.depth (e i) (g.tilt (hi.mono Nat.lt_succ_iff.mp))⟩
  refine Threaded.of_anchor (X := 0) (sub_powers g.depth) g.length _ g.held
    (fun i hi => clip g.depth (e i) (g.tile (hi.mono Nat.lt_succ_iff.mp))) (by ugrow []) ?_
  intro i _
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zoom_zero, sub_self, norm_zero]
  exact .rfl

theorem mosaic : ArrayJet sub k 1 (fun x : W × Y n => F.mosaic (zoom z σ x.1) x.2) :=
  ArrayJet.by_restriction fun _ _ _ M hM =>
    (g.weft M hM).1.threaded (sub_powers g.depth) g.length (g.weft M hM).2

theorem rub {j d : Hy ℕ} (h : Ev (d + 2*j ≤ k)) :
    JetAt sub d (F.gain⁻¹^j) (fun x => F.rub (zoom z σ x) j) 0 := by
  have u := g.of_le (j := d) (h.mono fun e => by omega)
  have hd := sub_powers u.depth
  have hj := sub_powers (g.depth.of_le (n := j) (h.mono fun e => by omega))
  have a := wick_jet hd hj g.safe.card
    (M := fun x => (F.H (zoom z σ x))⁻¹)
    (a := fun x => F.mosaic (zoom z σ x.1) x.2) u.inv h g.mosaic F.gain
  exact (mend_csmul hd u.sheen a).mono (by ugrow [])

theorem rubs (hg : F.gain⁻¹ ≲[sub] 1)
    {j d : Hy ℕ} (h : Ev (d + 2*j ≤ k)) :
    JetAt sub d 1 (fun x => F.rubs (zoom z σ x) j) 0 := by
  have hj := g.depth.of_le (n := j) (h.mono fun e => by omega)
  refine mend_sum (s := Finset.range j) (f := fun i x => F.rub (zoom z σ x) i) ?_ ?_
  · simpa using (hj.map (Nat.cast : ℕ → ℝ)).level_bound.mono level_le_sub
  intro i hi
  have ij := hi.mono (fun e => (Finset.mem_range.mp e).le)
  exact (g.rub (by filter_upwards [ij,h]; omega)).mono (sub_powers (hj.of_le ij) hg)

theorem fiber (M : Family (E →L[ℝ] Y n)) (hM : Ev (‖M‖ ≤ 1)) :
    Threaded sub k (n+1) (fun x i => F.tile z i (focusP i (M x))) ∧
    ∀ i : Hy ℕ, Ev (i < n+1) →
      JetAt sub k 1 (fun x => F.tilt z i (focusP i (M x))) 0 := by
  simpa using g.weft ((0 : E →L[ℝ] W).prod M) (by
    filter_upwards [hM] with _ h
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa using (M.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

theorem mosaic_single : ArrayJet sub k 1 (F.mosaic z) :=
  ArrayJet.by_restriction fun _ _ _ M hM =>
    (g.fiber M hM).1.threaded (sub_powers g.depth) g.length (g.fiber M hM).2

end Grain

/-! ## Comparisons at a parameter value -/

/-- Log gain comparison data; useful separately when just comparing lead terms. -/
structure Glint (F G : Family (Reel n)) (z : Hy W) (X : Hy ℝ) : Prop where
  ask : F.ask - G.ask ≲[sub] X
  light (i : Hy ℕ) : Ev (i ≤ n) → F.light z i - G.light z i ≲[sub] X
  H : Entries sub X (F.H z - G.H z)

variable {X : Hy ℝ}

theorem Glint.total (h : Glint F G z X) (f : Safe sub (F.H z)) (g : Balanced G z) :
    ‖F.total z - G.total z‖ ≲[sub] X := by
  have v : ‖∑ i ∈ Finset.range (n+1), (F.light z i - G.light z i)‖ ≲[sub] X :=
    .norm_sum_of_card (by simpa using g.length) fun i hi => by
      have e := h.light i (hi.mono fun e => Nat.lt_succ_iff.mp (Finset.mem_range.mp e))
      ugrow [e]
  have v' : ‖((F.ask-G.ask + ∑ i ∈ Finset.range (n+1), (F.light z i-G.light z i) : ℝ) : ℂ)‖
      ≲[sub] X := by
    simp only [Complex.norm_real]
    ugrow [v, h.ask]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((f.logFre_diff g.safe h.H).add v')
  apply Ev.of_forall
  intro
  rw [Reel.total, Reel.total, add_sub_add_comm, ← Complex.ofReal_sub,
    add_sub_add_comm F.ask, ← Finset.sum_sub_distrib]
  exact norm_add_le ..

theorem Glint.aura (h : Glint F G z X) (f : Safe sub (F.H z)) (g : Balanced G z)
    (hx : X ≺[sub] 1) :
    ‖F.aura z - G.aura z‖ ≲[sub] X :=
  cloud_exp_diff hx g.aura (h.total f g)

/-- Slotwise accuracy at a point in parameter space. Only slot-local
derivatives need to be compared. `X` is final error, `w` first-order size. -/
structure Twin (F G : Family (Reel n)) (z : Hy W) (k : Hy ℕ) (w X : Hy ℝ) : Prop
    extends Glint F G z X where
  tiny : X ≺[sub] 1
  sq : w*w ≲[sub] X
  dominates : X ≲[sub] w
  gain : Ev (F.gain = G.gain)
  actual : Ev (F.ray z = 0)
  fringe : F.fringe z - G.fringe z ≲[sub] X
  tilt {i : Hy ℕ} : Ev (i ≤ n) → JetAt sub k w (G.tilt z i) 0
  accuracy {i : Hy ℕ} : Ev (i ≤ n) →
    JetAt sub k X (fun p => F.tile z i p - G.tile z i p - G.tilt z i p) 0

namespace Twin

variable {w : Hy ℝ} (h : Twin F G z k w X)
    (f : Grain F z σ k) (g : Grain G z σ k)
include h f g

theorem mosaic : ArrayJet sub k X (fun y => F.mosaic z y - G.mosaic z y) := by
  apply ArrayJet.by_restriction
  intro E _ _ M hM
  have e (i : Hy ℕ) : Ev (‖(focusP i).comp M‖ ≤ 1) := by
    filter_upwards [hM] with _ hM
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (focusP_le i _).trans ((M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
  refine (Threaded.accuracy (sub_powers f.depth) f.length (f.fiber M hM).1 (g.fiber M hM).1
    (d := fun x i => G.tilt z i (focusP i (M x)))
    (fun i hi => clip f.depth (e i) (h.accuracy (hi.mono Nat.lt_succ_iff.mp)))
    (fun i hi => clip f.depth (e i) (h.tilt (hi.mono Nat.lt_succ_iff.mp)))
    h.sq h.dominates).congr ?_
  filter_upwards [h.actual] with _ ha
  exact .of_forall fun x => congrArg (· - G.mosaic z (M x)) (mosaic_plain F z ha _)

theorem sheen : ‖F.sheen z - G.sheen z‖ ≲[sub] X := by
  have c : ‖cis (F.fringe z) - cis (G.fringe z)‖ ≲[sub] X := by
    unfold cis
    refine cloud_exp_diff h.tiny ?_ ?_
    · change ‖cis _‖ ≲[sub] 1
      simp only [norm_cis]
      exact .rfl
    · simp only [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real]
      ugrow [h.fringe]
  have a := h.toGlint.aura f.safe g.toBalanced h.tiny
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (a.add (g.aura.mul_left c))
  apply Ev.of_forall
  intro
  rw [← norm_mul]
  simpa only [mul_sub, ← sub_mul, norm_mul, norm_cis, mul_one, Reel.sheen] using
    norm_sub_le_norm_sub_add_norm_sub (F.sheen z) (G.aura z * cis (F.fringe z)) (G.sheen z)

theorem rub {j : Hy ℕ} (hj : Ev (2*j ≤ k)) :
    ‖F.rub z j - G.rub z j‖ ≲[sub] F.gain⁻¹^j * X := by
  have d := f.safe.inv_diff g.safe h.H
  have p := sub_powers (f.depth.of_le (n := j) (hj.mono fun e => by omega))
  have a := wick_val p f.safe.card f.safe.inv f.mosaic_single hj F.gain
  simp only [mul_one] at a
  have b := wick_diff p f.safe.card f.safe.inv g.safe.inv d
    (h.mosaic f g) g.mosaic_single hj F.gain
  have c : ‖G.sheen z‖ ≲[sub] 1 := by
    simp only [Reel.sheen, norm_mul, norm_cis, mul_one]
    exact g.aura
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((a.mul (h.sheen f g)).add (c.mul_left b))
  filter_upwards [h.gain] with _ h
  rw [Reel.rub, Reel.rub, ← h, mul_comm, ← norm_smul, ← norm_smul, sub_smul, smul_sub]
  exact norm_sub_le_norm_sub_add_norm_sub ..

theorem rubs (hg : F.gain⁻¹ ≲[sub] 1) {j : Hy ℕ} (hj : Ev (2*j ≤ k)) :
    ‖F.rubs z j - G.rubs z j‖ ≲[sub] X := by
  simp only [Reel.rubs, ← Finset.sum_sub_distrib]
  have p := f.depth.of_le (n := j) (hj.mono fun e => by omega)
  refine .norm_sum_of_card (by simpa using
    (p.map (Nat.cast : ℕ → ℝ)).level_bound.mono level_le_sub) ?_
  intro i hi
  have ij := hi.mono fun e => (Finset.mem_range.mp e).le
  exact (h.rub f g (by filter_upwards [ij,hj]; omega)).trans
    (.mul_left (sub_powers (p.of_le ij) hg) .rfl)

end Twin
end Reel

/-! ## Affine dependence on the ray; leading term -/

namespace Reel

section

open Finset

variable {n : ℕ} (F : Reel n) (z : W)

abbrev Wand := W → ℕ → Patch → Proc

def tint (r : Wand) : Reel n := { F with ray := r }

@[simp] theorem tint_ray : F.tint F.ray = F := rfl

private theorem thread_combo {α : Type} (s : Finset α) (c : α → ℝ)
    (hc : ∑ a ∈ s, c a = 1)
    (u d : ℕ → Proc) (b : α → ℕ → Proc) (m : ℕ)
    (hd : ∀ i < m, d i = ∑ a ∈ s, c a • b a i) :
    thread 0 m u d = ∑ a ∈ s, c a • thread 0 m u (b a) := by
  simp only [thread, smul_add, sum_add_distrib]
  congr 1
  · rw [← sum_smul, hc, one_smul]
  · simp only [Finset.smul_sum]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun i hi => ?_
    rw [hd i (mem_Ico.mp hi).2, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]

theorem rubs_tint {α : Type} (s : Finset α) (c : α → ℝ) (hc : ∑ a ∈ s, c a = 1)
    (r : Wand) (b : α → Wand) (m : ℕ)
    (hd : ∀ i ≤ n, ∀ᶠ p in 𝓝 (focusP i (F.center z)),
      r z i p = ∑ a ∈ s, c a • b a z i p)
    (h : ∀ a ∈ s, ContDiffAt ℝ (↑(2*m)) ((F.tint (b a)).mosaic z) 0) :
    (F.tint r).rubs z m = ∑ a ∈ s, c a • (F.tint (b a)).rubs z m := by
  have near (i : ℕ) (hi : i ∈ range (n+1)) : ∀ᶠ y in 𝓝 (0 : Y n),
      (F.tint r).tilt z i (focusP i y) =
      ∑ a ∈ s, c a • (F.tint (b a)).tilt z i (focusP i y) := by
    have t : Tendsto (fun y : Y n => F.atP z i (focusP i y)) (𝓝 0)
        (𝓝 (focusP i (F.center z))) := by
      unfold atP
      simpa using (show ContinuousAt (fun y : Y n =>
          focusP i (F.center z) + F.R • focusP i y) 0 by fun_prop).tendsto
    filter_upwards [t.eventually (hd i (Nat.lt_succ_iff.mp (mem_range.mp hi)))] with y h
    change F.shade z i (focusP i y) • r z i (F.atP z i (focusP i y)) = _
    rw [h, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..
  have e : (F.tint r).mosaic z =ᶠ[𝓝 0]
      fun y => ∑ a ∈ s, c a • (F.tint (b a)).mosaic z y := by
    filter_upwards [(eventually_all_finset _).mpr near] with y hy
    exact thread_combo s c hc _ _ (fun a i => (F.tint (b a)).tilt z i (focusP i y))
      _ (fun i hi => hy i (mem_range.mpr hi))
  simp only [rubs, Finset.smul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun j hj => ?_
  rw [rub, wick_congr _ _ _ e, wick_combine (f := fun a => (F.tint (b a)).mosaic z),
    Finset.smul_sum]
  · exact sum_congr rfl fun _ _ => smul_comm ..
  intro a ha
  exact (h a ha).of_le (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (mem_range.mp hj).le))

theorem rub_zero :
    F.rub z 0 = F.sheen z • thread 0 (n+1)
      (fun i => F.tile z i 0) (fun i => F.tilt z i 0) := by
  simp only [rub, wick_zero, mosaic, map_zero]

@[simp] theorem shade_zero (i : ℕ) :
    F.shade z i 0 = Real.exp (-F.light z i) := by
  unfold shade swirl Negative.cloud
  simp [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]

@[simp] theorem atP_zero (i : ℕ) : F.atP z i 0 = focusP i (F.center z) := by
  simp [atP]

private theorem thread_scaled (n : ℕ) (u d : ℕ → Proc) (c : ℕ → ℂ) :
    thread 0 (n+1) u d - (1 + ∑ i ∈ range (n+1), c i) • strand 0 (n+1) u =
      thread 0 (n+1) u (fun i => d i - c i • u i) - strand 0 (n+1) u := by
  simp only [thread, add_sub_cancel_left, add_smul, one_smul, sum_smul,
    add_sub_add_left_eq_sub, Nat.Ico_zero_eq_range, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [strand_split u (Nat.zero_le (i+1)) (mem_range.mp hi), strand_succ u (Nat.zero_le i),
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

end

variable [Scale] {n : Hy ℕ}

/-- Response in the leading term: if the orientation correction in each
slot is nearly scalar-multiplication of the base by `c`, these add. -/
theorem lead_thread {X : Hy ℝ} (hn : ↑(n+1 : ℕ) ≲[sub] 1)
    {u d : Hy (ℕ → Proc)} (hu : Held n u) (c : Hy (ℕ → ℂ))
    (hd : ∀ i : Hy ℕ, Ev (i ≤ n) → ‖d i - c i • u i‖ ≲[sub] X) :
    ‖thread 0 (n+1) u d - (1 + ∑ i ∈ Finset.range (n+1), c i) • strand 0 (n+1) u‖ ≲[sub] X := by
  simp only [thread_scaled]
  exact (Threaded.thread_minus (g := fun _ : ℝ => u) (d := fun _ i => d i - c i • u i)
    (sub_powers (.const 0)) hn (fun _ _ e => JetAt.const (hu _ _ e))
    (fun _ e => JetAt.const (hd _ (e.mono Nat.lt_succ_iff.mp)))).val

variable {F : Family (Reel n)} {z : Hy W} {σ : Hy ℝ} {k : Hy ℕ}

theorem Grain.rubs_tail (g : Grain F z σ k) (hg : F.gain⁻¹ ≲[sub] 1)
    {j d : Hy ℕ} (h : Ev (d + 2*j ≤ k)) (hj : Ev (0 < j)) :
    JetAt sub d F.gain⁻¹ (fun x => F.rubs (zoom z σ x) j - F.rub (zoom z σ x) 0) 0 := by
  have sj := g.depth.of_le (n := j) (h.mono fun e => by omega)
  have sc := (sj.map (fun j => (((Finset.range j).erase 0).card : ℝ))).level_bound
  refine (mend_sum (f := fun i x => F.rub (zoom z σ x) i) (sc.mono level_le_sub) ?_).congr ?_
  · intro i hi
    have v := hi.mono Finset.mem_erase.mp
    have a := v.mono fun e => Finset.mem_range.mp e.2
    refine (g.rub (by filter_upwards [a,h]; omega)).mono ?_
    have b := sj.of_le (n := i - 1) (a.mono fun e => by omega)
    refine .trans (.of_ev_eq ?_) (.mul_left (sub_powers b hg) .rfl)
    filter_upwards [v] with _ e
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero e.1)]
  · exact hj.mono fun e => .of_forall fun _ =>
      (Finset.sum_erase_eq_sub (Finset.mem_range.mpr e)).symm

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
