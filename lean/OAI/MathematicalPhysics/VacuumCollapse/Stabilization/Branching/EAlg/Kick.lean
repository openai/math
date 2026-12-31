module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Interaction
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Quadratic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.TransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Palatini.PalatiniGeom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg

open scoped Names

open_stabilization_methods

/-!
# The quadratic term in interactions and transport

We apply the formulas of `Quadratic` twice:

* `Cd4API`: the kick calculation explained below;
* `RateAPI`: the polarized transport calculation on a single ray
  (second half of this file).

## Kick and shear (Cd4)

Here is our calculation of the second-order eikonal interaction `beta`.
It uses the metric wave interaction directly, at the level of symbols; no
actual family of diffeomorphisms or solutions needs to be constructed.

* Use `leg` (the test null vector in physical variables) to differentiate
  the eikonal equation two times, in the momentum-corrected variations.
  This gives beta in terms of a physical mixed metric amplitude and
  two leg variations (`recoil`).
* On the other hand, evaluate the quadratic metric interaction on that leg.
  Use the harmonic reduction formula of `Quadratic`, expressed through two
  squares (`tangent_bil` below). A completion, related to shifting into
  a gauge transverse to the test direction, absorbs the extra terms
  from variation of principal coefficients.
* Of the completed squares, one cancels the recoil pair; the
  other survives as the TT pairing in the slid screens.

In particular the final formula doesn't require us to start with the
incoming amplitudes in a special gauge; we directly see independence of
their non-TT parts. For the notation of the statement see `Cd4API`.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg

open Matrix SmoothBranching.WJ Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

namespace Varies
open SmoothBranching.EAlg.Varies
open Reduced

variable {u k : ℝ → G} {a da b db : G}

public theorem lift_mv (h : Varies u a da) (hk : Varies k b db) :
    Varies (fun t => lift (u t) *ᵥ k t) (lift a *ᵥ b)
      (Reaction.bendLift a b da + lift a *ᵥ db) := by
  simp only [lift_mulVec, Reaction.bendLift, _root_.add_apply,
    _root_.smul_apply, size]
  refine (((h.map' (dBody_deriv _)).clm_apply hk).add (((hk.clm sizeL).const_mul 2).smul
    (h.map' (body_deriv _)))).change_deriv ?_
  rw [ddBody_symm a b da]; abel

public theorem exp_map {p : ℝ → ℝ} {x v} (h : Varies p x v) :
    Varies (fun t => Real.exp (p t)) (Real.exp x) (Real.exp x * v) :=
  ⟨congrArg _ h.value, by rw [← h.value]; exact h.deriv.exp⟩

public theorem exp_theta (h : Varies u a da) (σ) :
    Varies (fun t => Real.exp (theta σ (u t))) (Real.exp (theta σ a))
      (Real.exp (theta σ a) * (2 * size da)) := by
  have v := ((const σ).add ((h.clm sizeL).const_mul 2)).exp_map
  rw [zero_add] at v
  exact v

public theorem vary_const (h : Varies u a da) (σ b) :
    Varies (fun t => vary σ (u t) b) (vary σ a b)
      (Real.exp (theta σ a) • Reaction.second a da b) := by
  refine ((h.exp_theta σ).smul (h.lift_mv (const b))).change_deriv ?_
  rw [mulVec_zero, add_zero, mul_smul, ← smul_add]
  rfl

theorem phys_map (h : Varies u a da) (σ) :
    Varies (fun t => phys σ (u t)) (phys σ a) (vary σ a da) := by
  have cd : ContDiffAt ℝ 1 (phys σ) a := phys_cd contDiffAt_const contDiffAt_id
  exact (h.map (cd.differentiableAt one_ne_zero)).change_deriv (fderiv_phys ..)

public theorem ray_map (h : Varies u a da) {p : ℝ → X} {ξ dξ} (hp : Varies p ξ dξ)
    (hd : (mat a).det ≠ 0) :
    Varies (fun t => rayVec (u t) (p t)) (rayVec a ξ)
      (rayVec a (dξ - mat da *ᵥ rayVec a ξ)) := by
  refine (((h.clm mat).minv hd).mv hp).change_deriv ?_
  rw [neg_mulVec, rayVec, rayVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    sub_eq_neg_add]

public theorem neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} {x v} (h : Varies p x v) :
    Varies (fun t => -p t) (-x) (-v) :=
  ⟨congrArg _ h.value, h.deriv.neg⟩

end Varies

namespace Reduced.Interaction

open Reaction

local notation "Y" => G × V 3
local notation "Pair" => Fin 2 → V 4

def leg (σ : ℝ) (y : Y) : X :=
  rayVec (phys σ y.1) (testCov y)

def kick (y v : Y) : X :=
  tx (-droot y v) v.2

def motion (σ : ℝ) (y v : Y) : X :=
  kick y v - mat (vary σ y.1 v.1) *ᵥ leg σ y

variable {y : Y} {ξ η : X}

/-! ### Two variations of the characteristic -/

section

variable {f : ℝ → Y} {v : Y} (h : Test y) (hf : Varies f y v)
include h hf

theorem varies_cov :
    Varies (fun t => testCov (f t)) (testCov y) (kick y v) := by
  simp only [testCov_tx]
  exact (((hf.map ((root_cd h).differentiableAt one_ne_zero)).neg).prodMk hf.snd).clm
    (txCLE 3).toContinuousLinearMap

theorem varies_leg (σ) :
    Varies (fun t => leg σ (f t)) (leg σ y) (rayVec (phys σ y.1) (motion σ y v)) :=
  (hf.fst.phys_map σ).ray_map (varies_cov h hf) (h.good.phys_det _)

theorem varies_kick (w) :
    Varies (fun t => kick (f t) w) (kick y w) (tx (-ddroot y v w) 0) := by
  have hd := (hf.map ((droot_cd h).differentiableAt one_ne_zero)).clm_apply (Varies.const w)
  rw [map_zero, add_zero] at hd
  exact (hd.neg.prodMk (Varies.const _)).clm
    (txCLE 3).toContinuousLinearMap

end

theorem first (h : Test y) (σ v) :
    2 * (leg σ y ⬝ᵥ kick y v) = bil (mat (vary σ y.1 v.1)) (leg σ y) (leg σ y) := by
  have u := Varies.line y v
  have eq := (((varies_cov h u).dot (varies_leg h u σ)).congr ?_).unique (Varies.const (0 : ℝ))
  · rw [dotProduct_comm, dot_rayVec, ← leg, motion, dotProduct_comm (_ - _),
      dotProduct_sub] at eq
    unfold bil
    linear_combination eq
  filter_upwards [u.tendsto.eventually h.eventually] with t ht
  change quadChar (phys _ _) _ = 0
  rw [phys, quadChar_smul_left, ht.null, mul_zero]

theorem twice (h : Test y) (σ v w) :
    2 * (leg σ y 0) * ddroot y v w =
      2 * (motion σ y w ⬝ᵥ rayVec (phys σ y.1) (motion σ y v)) -
      bil (mat (Real.exp (theta σ y.1) • second y.1 v.1 w.1)) (leg σ y) (leg σ y) := by
  have u := Varies.line y v
  have L := varies_leg h u σ
  have a := (L.dot (varies_kick h u w)).const_mul 2
  have b := L.dot (((u.fst.vary_const σ w.1).clm mat).mv L)
  have eq := (a.congr ((u.tendsto.eventually h.eventually).mono
    fun _ ht => first ht σ w)).unique b
  rw [Bichar.dot_tx, dotProduct_zero, dotProduct_add] at eq
  rw [motion, dotProduct_comm, dotProduct_sub]
  have c := bil_comm (isSymm_mat (vary σ y.1 w.1)) (leg σ y)
    (rayVec (phys σ y.1) (motion σ y v))
  unfold bil at c ⊢
  rw [c] at eq
  linear_combination -eq

/-! ### Single-wave data -/

def ray (y : Y) : X :=
  rayVec (body y.1) (testCov y)

def scaleAt (y : Y) : ℝ := -(2 * size y.1)

theorem scale_norm (y) : Real.exp (theta (scaleAt y) y.1) = 1 := by
  simp [theta, scaleAt]

theorem phys_norm (y) : phys (scaleAt y) y.1 = body y.1 := by
  rw [phys, scale_norm, one_smul]

theorem vary_norm (y k) : vary (scaleAt y) y.1 k = lift y.1 *ᵥ k := by
  rw [vary, scale_norm, one_smul]

theorem leg_norm (y) : leg (scaleAt y) y = ray y := by
  rw [leg, phys_norm]; rfl

theorem ray_eq (h : Test y) : ray y = testQ y • T y := h.vec

theorem ray_time (y) : ray y 0 = testQ y := rfl

structure Probe (y : Y) where
  test : Test y
  ξ : X
  k : G
  null : quadChar (body y.1) ξ = 0
  trans : freq y ξ ≠ 0
  constraint : sC y.1 ξ *ᵥ k = 0

namespace Probe

variable (p : Probe y)

def h : G := lift y.1 *ᵥ p.k
def x : X := rayVec (body y.1) p.ξ
def d : ℝ := p.ξ ⬝ᵥ ray y
def s : ℝ := ratio y p.ξ p.k

def recoil : X := mat p.h *ᵥ ray y + p.s • p.ξ

theorem lor : lorenz (body y.1) p.ξ *ᵥ p.h = 0 := by
  rw [h, mulVec_mulVec]; exact p.constraint

theorem d_eq : p.d = testQ y * freq y p.ξ := by
  rw [d, ray_eq p.test, dotProduct_smul]; rfl

theorem d_ne : p.d ≠ 0 := by
  rw [p.d_eq]; exact mul_ne_zero p.test.neg.ne p.trans

theorem kick_eq : kick y (corrected y p.ξ p.k) = -p.s • p.ξ := by
  rw [kick, droot_corrected p.test p.trans, ← neg_mul, corrected, tx_smul, tx_sp]; rfl

theorem motion_eq : motion (scaleAt y) y (corrected y p.ξ p.k) = -p.recoil := by
  rw [motion, p.kick_eq, vary_norm, leg_norm, recoil, neg_smul, neg_add_rev, sub_eq_add_neg]
  rfl

theorem strain : bil (mat p.h) (ray y) (ray y) = -2 * p.s * p.d := by
  have e := first p.test (scaleAt y) (corrected y p.ξ p.k)
  rw [leg_norm, vary_norm, p.kick_eq, dotProduct_comm, smul_dotProduct, smul_eq_mul] at e
  refine e.symm.trans ?_
  unfold d
  ring

end Probe

variable (p q : Probe y)

/-- Physical mixed metric amplitude. -/
def mixed : G :=
  lift y.1 *ᵥ cross y.1 p.ξ q.ξ p.k q.k + second y.1 p.k q.k

theorem droot_metric (h : Test y) (k) :
    2 * testQ y * droot y (k, 0) = -bil (mat (lift y.1 *ᵥ k)) (ray y) (ray y) := by
  have e := first h (scaleAt y) (k, 0)
  rw [leg_norm, vary_norm, kick, Bichar.dot_tx, dotProduct_zero, ray_time] at e
  linear_combination -e

def recoilPair : ℝ :=
  p.recoil ⬝ᵥ rayVec (body y.1) q.recoil

theorem beta_balance :
    2 * testQ y * beta y p.ξ q.ξ p.k q.k =
      2 * recoilPair p q - bil (mat (mixed p q)) (ray y) (ray y) := by
  rw [beta, mul_add, droot_metric p.test]
  have e := twice p.test (scaleAt y) (corrected y p.ξ p.k) (corrected y q.ξ q.k)
  rw [leg_norm, ray_time, dot_rayVec, phys_norm, p.motion_eq, q.motion_eq,
    rayVec, mulVec_neg, neg_dotProduct_neg, scale_norm, one_smul] at e
  rw [e, mixed, map_add, add_bil, ← rayVec, ← recoilPair, add_comm, ← sub_eq_add_neg,
    sub_sub, add_comm (bil _ (ray y) _)]
  rfl

/-! ### Metric interaction -/

def beat : ℝ :=
  quadChar (body y.1) (p.ξ + q.ξ)

def Probe.wave (p : Probe y) : Ix → G := modGrad p.ξ p.h

theorem Probe.trace_wave : traceCov (body y.1) p.wave = 0 := by
  rw [Probe.wave, traceCov_mod p.test.good.det_ne, p.lor]

theorem beat_eq : beat p q = 2 * (p.ξ ⬝ᵥ q.x) := by
  change bil (mat (body y.1))⁻¹ _ _ = _
  rw [bil_add_self (isSymm_mat _).inv]
  rw [show bil _ _ _ = 0 from p.null, show bil _ _ _ = 0 from q.null, zero_add, add_zero]
  rfl

theorem beat_psym :
    beat p q = den y.1 * bil (psym y.1) (p.ξ + q.ξ) (p.ξ + q.ξ) := by
  rw [psym, smul_bil, mul_inv_cancel_left₀ p.test.good.den_pos.ne']
  rfl

theorem dpsym :
    den y.1 * bil (fderiv ℝ psym y.1 q.k) p.ξ p.ξ = -bil (mat q.h) p.x p.x := by
  rw [fderiv_psym_null p.test.good p.null, neg_mul, mul_neg,
    mul_inv_cancel_left₀ p.test.good.den_pos.ne']
  rfl

theorem metric_balance (hoff : beat p q ≠ 0) :
    beat p q • mixed p q =
      ten (tangent 0 (body y.1) p.wave q.wave) +
      bil (mat p.h) q.x q.x • q.h + bil (mat q.h) p.x p.x • p.h := by
  rw [beat_psym] at hoff
  have hn := (mul_ne_zero_iff.mp hoff).2
  rw [mixed, cross, smul_add, beat_psym, mul_smul, mulVec_smul, smul_inv_smul₀ hn,
    crossNum, mulVec_sub, mulVec_sub, smul_sub, smul_sub, quad_mod p.test.good,
    ← beat_psym, beat_eq]
  rw [mulVec_smul, mulVec_smul, ← mul_smul, dpsym q p, ← mul_smul, dpsym p q]
  simp only [neg_smul, sub_neg_eq_add, Probe.h, Probe.wave, Probe.x]
  abel

def Probe.rot := ∑ i, ray y i • turn p.wave i

def Probe.conn := ∑ i, ray y i • K p.wave i

def gap :=
  pair (body y.1) p.rot q.rot - pair (body y.1) p.conn q.conn

theorem pair_sum (g : G) (m : Ix → M) (n : M) :
    pair g (∑ i, m i) n = ∑ i, pair g (m i) n := by
  let f : M →ₗ[ℝ] ℝ :=
    ⟨⟨fun x => pair g x n, fun _ _ => pair_add ..⟩, fun _ _ => pair_smul ..⟩
  exact map_sum f _ _

theorem pair_sum' (g : G) (m : M) (n : Ix → M) :
    pair g m (∑ i, n i) = ∑ i, pair g m (n i) := by
  rw [pair_sym, pair_sum]
  exact Finset.sum_congr rfl fun _ _ => pair_sym ..

theorem gap_sym : gap p q = gap q p := by
  rw [gap, gap, pair_sym, pair_sym _ p.conn]

theorem harm_bil :
    bil (harm (body y.1) p.wave q.wave) (ray y) (ray y) = 2 * gap p q := by
  rw [harm, p.trace_wave, contract, mulVec_zero, map_zero, sub_zero, smul_bil]
  congr 1
  simp only [gap, Probe.rot, Probe.conn, pair_sum]
  simp only [pair_sum', pair_smul, pair_smul',
    bil, mulVec, dotProduct, exchange, of_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem tangent_bil :
    bil (mat (ten (tangent 0 (body y.1) p.wave q.wave))) (ray y) (ray y) =
      4 * gap p q := by
  rw [mat_ten, symmMat_apply, smul_bil, add_bil, bil_transpose,
    tangent_zero, add_bil, harm_bil, harm_bil, gap_sym]
  ring

/-! ### Completion -/

namespace Probe

def adjust := p.s • vecMulVec p.ξ p.ξ

/-- A scaled version of the probe wave amplitude, in a gauge
transverse to the test ray. -/
def shear :=
  (1/2 : ℝ) • (symGauge p.ξ *ᵥ p.recoil) - (p.d / 2) • p.h

theorem conn_eq :
    p.conn = symmMat p.rot - (p.d / 2) • mat p.h := by
  simp only [conn, K, smul_sub, Finset.sum_sub_distrib, rot, map_sum, map_smul]
  congr 1
  simp only [wave, field_mod, d, dotProduct, Finset.sum_div, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by module

theorem adj_symm : p.adjust.IsSymm := by
  apply IsSymm.smul
  exact transpose_vecMulVec ..

theorem complete_rot :
    p.rot + p.adjust = vecMulVec p.ξ p.recoil := by
  ext i j
  simp only [rot, wave, turn_mod, adjust, recoil, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.add_apply, Pi.smul_apply]
  simp only [mulVec, dotProduct, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [(isSymm_mat p.h).apply]
    ring
  · ring

theorem complete_conn :
    p.conn + p.adjust = mat p.shear := by
  rw [conn_eq, sub_add_eq_add_sub, ← symmMat_of_isSymm p.adj_symm, ← map_add,
    complete_rot, shear, map_sub, map_smul, map_smul]
  congr 1
  ext i j
  rw [symmMat_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    vecMulVec_apply, vecMulVec_apply, Matrix.smul_apply, one_div]
  congr 1
  exact (symGauge_ix ..).symm

end Probe

/-- At resonance the two extra terms in metric balance (principal coefficient
variations) are exactly the price of completing the square. -/
theorem pay (hs : p.d + q.d = 0) :
    bil (mat q.h) p.x p.x * bil (mat p.h) (ray y) (ray y) =
      4 * (pair (body y.1) q.rot p.adjust - pair (body y.1) q.conn p.adjust) := by
  rw [p.strain, q.conn_eq, pair_sub, pair_symmMat p.adj_symm, sub_sub_cancel,
    pair_smul, pair_sym, Probe.adjust, pair_smul, pair_outer, ← bil, ← Probe.x,
    eq_neg_of_add_eq_zero_left hs]
  ring

def completed :=
  pair (body y.1) (p.rot + p.adjust) (q.rot + q.adjust) -
  pair (body y.1) (p.conn + p.adjust) (q.conn + q.adjust)

theorem paid (hs : p.d + q.d = 0) (hoff : beat p q ≠ 0) :
    beat p q * bil (mat (mixed p q)) (ray y) (ray y) = 4 * completed p q := by
  rw [← smul_bil, ← map_smul, metric_balance p q hoff]
  simp only [map_add, map_smul, add_bil, smul_bil, tangent_bil,
    gap, completed, pair_add, pair_add']
  rw [pay p q hs, pay q p ((add_comm ..).trans hs)]
  rw [pair_sym _ q.rot, pair_sym _ q.conn]
  ring

def shearPair :=
  pair (body y.1) (mat p.shear) (mat q.shear)

theorem completed_eq :
    completed p q = beat p q / 2 * recoilPair p q - shearPair p q := by
  rw [completed, p.complete_conn, q.complete_conn, ← shearPair,
    p.complete_rot, q.complete_rot, pair_sym, pair_outer, ← bil, bil_vecMulVec,
    beat_eq, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

theorem kick_shear (hs : p.d + q.d = 0) (hoff : beat p q ≠ 0) :
    testQ y * beat p q * beta y p.ξ q.ξ p.k q.k = 2 * shearPair p q := by
  have e := paid p q hs hoff
  rw [completed_eq] at e
  linear_combination (beat p q * beta_balance p q - e) / 2

/-! ### The shear is transverse-traceless -/

namespace Probe

theorem recoil_dot : p.recoil ⬝ᵥ ray y = - p.s * p.d := by
  rw [recoil, add_dotProduct, dotProduct_comm, ← bil, p.strain,
    smul_dotProduct, smul_eq_mul, ← d]
  ring

theorem shear_bil (v) : bil (mat p.shear) v (ray y) = 0 := by
  rw [shear, map_sub, map_smul, map_smul, sub_bil, smul_bil, smul_bil,
    bil, eval_symGauge, dotProduct_comm (ray y), recoil_dot,
    dotProduct_comm (ray y), ← d, recoil, dotProduct_add, dotProduct_smul, smul_eq_mul, bil]
  ring

theorem shear_ray : mat p.shear *ᵥ ray y = 0 := by
  funext i
  simpa [bil] using p.shear_bil (Pi.single i 1)

theorem trace_zero : tr (body y.1) p.shear = 0 := by
  have hl : lorenz (body y.1) p.ξ *ᵥ p.shear = 0 := by
    rw [shear, mulVec_sub, mulVec_smul, mulVec_smul, p.lor, mulVec_mulVec,
      lorenz_symGauge p.test.good.det_ne, p.null, zero_smul, zero_mulVec,
      smul_zero, smul_zero, sub_self]
  have he := p.shear_bil p.x
  rw [bil_eq_dot (isSymm_mat _), x, mv_rayVec p.test.good.det_ne hl, smul_dotProduct,
    ← d, smul_eq_mul, mul_eq_zero] at he
  simpa using he.resolve_right p.d_ne

theorem transverse : lorenz (body y.1) (testCov y) *ᵥ p.shear = 0 := by
  rw [lorenz_formula p.test.good.det_ne, p.trace_zero, zero_div, zero_smul, sub_zero]
  exact p.shear_ray

theorem shear_T (v) : bil (mat p.shear) v (T y) = 0 := by
  have he := p.shear_bil v
  rw [ray_eq p.test, bil_smul_right, mul_eq_zero] at he
  exact he.resolve_left p.test.neg.ne

def readTT (e : Pair) := face y.1 (slide y p.ξ e) *ᵥ p.k

theorem screen_shear {e} (he : IsScreen (body y.1) (testCov y) e) :
    screen e *ᵥ p.shear = (-(p.d / 2)) • p.readTT e := by
  have left (v) : bil (mat p.shear) (T y) v = 0 :=
    (bil_comm (isSymm_mat _) ..).trans (p.shear_T v)
  calc
    _ = screen (slide y p.ξ e) *ᵥ p.shear := by
      have Bil (m : M) (v w) : v ⬝ᵥ m *ᵥ w = bil m v w := rfl
      simp only [screen_mulVec, Bil, slide, bil_sub_left, bil_sub_right,
        bil_smul_left, bil_smul_right, p.shear_T, left, mul_zero, sub_zero]
    _ = _ := by
      rw [shear, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec,
        screen_symGauge (p.test.screen he p.trans).trans, zero_mulVec, smul_zero, zero_sub,
        readTT, face, ← mulVec_mulVec, neg_smul]
      rfl

end Probe

variable {e : Pair}

theorem trace_pair (he : IsScreen (body y.1) (testCov y) e) :
    2 * shearPair p q = p.d * q.d * (p.readTT e ⬝ᵥ q.readTT e) := by
  have hd := p.test.good.det_ne
  have a := dewitt_pair hd p.shear q.shear
  rw [he.dewitt_dot hd p.test.spec.ne p.test.null p.transverse q.transverse,
    mul_div_cancel_left₀ _ (dvol_pos hd).ne', p.screen_shear he, q.screen_shear he,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, p.trace_zero, ← shearPair] at a
  linear_combination -4 * a

theorem result (h : Resonance y p.ξ q.ξ) (he : IsScreen (body y.1) (testCov y) e) :
    beta y p.ξ q.ξ p.k q.k = factor y p.ξ q.ξ * (p.readTT e ⬝ᵥ q.readTT e) := by
  have hs : p.d + q.d = 0 := by rw [p.d_eq, q.d_eq, ← mul_add, h.stationary, mul_zero]
  have off : beat p q ≠ 0 := h.off
  apply mul_left_cancel₀ (mul_ne_zero p.test.neg.ne off)
  rw [kick_shear p q hs off, trace_pair p q he, factor, p.d_eq, q.d_eq,
    ← beat, ← mul_assoc _ (_ / _), mul_assoc (testQ y) (beat p q), mul_div_cancel₀ _ off]
  ring

public theorem makeCd4API : Cd4API where
  beta_eq {y ξ η k l _} h hk hl :=
    result
      (y := y)
      ⟨h.toTest, ξ, k, h.null₁, h.trans₁, hk⟩
      ⟨h.toTest, η, l, h.null₂, h.trans₂, hl⟩ h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.Interaction.makeCd4API

end Reduced.Interaction

/-! ## Transport rates

Here the interaction comes from the linearization (compare
`tangent_mod`). We put the amplitudes through a number of
transformations to recognize their invariant parts and the damping
of the other components.

* Weight by `exp (σ / 2) * flux` (rate `drift`). This cancels
  scalar terms in all three evolution equations.
* Change from chart variables to physical metric variations
  (lift). Look also at the bodies themselves and the phase covector.
* The rates are now connection rates plus a multiple of scale
  change, plus (for metric amplitudes only) an extra term `scatter`.
  Factor out the first two parts by working in a moving frame of
  reference. This uses just curve variations, not integrated ODEs.
* `scatter` hits only the gauge as long as the constraint is zero.
  And it gives precisely the terms needed (on top of connection rates)
  so the rates for the two auxiliary equations are consistent too.

We also redo the TT calculation in a form that reads off polarization
data (not just norms), given a screen.
-/

namespace Reduced.Rates
open SmoothBranching.Extensions
open scoped SmoothBranching.TensorRing.Gen

open Reaction

local notation "Z" => Param × Jet1 G

/-! ### Recovering the density term -/

def weight (σ : ℝ) (u : G) : ℝ := Real.exp σ * (flux u * flux u)

open SmoothBranching.EAlg.Palatini (hdens mat_hdens hdens_lorenz hdens_cd)

theorem weight_eq {u} (h : Good u) (σ) :
    weight σ u = Real.exp (theta σ u) * (den u * dvol (body u)) := by
  rw [weight, flux, theta, Real.exp_add, two_mul, Real.exp_add, ← sq (_ * _), mul_pow,
    Real.sq_sqrt (mul_pos h.den_pos (dvol_pos h.det_ne)).le, sq, mul_assoc (Real.exp σ)]

theorem hdens_phys {u} (h : Good u) (σ) :
    weight σ u • psym u = mat (hdens (phys σ u)) := by
  rw [weight_eq h, psym, mat_hdens, phys, map_smul, mat_inv_real_smul, dvol_smul, invG,
    ← mul_smul, ← mul_smul]
  congr 1
  have := h.den_pos
  field_simp

variable {z : Z} {ζ : X}

local notation "u" => z.snd.fst
local notation "g" => body u
local notation "D" => Prod.snd (state z)
local notation "s" => z.fst.fst.fst
local notation "σ'" => z.fst.snd.fst.fst
local notation "ℓ" => rayVec g ζ
local notation "q" => ℓ 0

variable (z) in
def logGrad : X := fun i => σ' i + 2 * fderiv ℝ flux u (z.2.2 i) / flux u

theorem density_var (h : Good u) (i) :
    (den u * dvol g) • (rayDA z i + logGrad z i • psym u) =
      mat (fderiv ℝ hdens g (D i)) := by
  let σ := -(2 * size u)
  have hu := Varies.line u (z.2.2 i)
  have hσ := Varies.line σ (σ' i)
  have hθ := (hσ.add ((hu.clm sizeL).const_mul 2)).exp_map
  have hb := hθ.smul (hu.map' (body_deriv u))
  have he : Real.exp (theta σ u) = 1 := by simp [σ, theta]

  let U := fun r : ℝ => u + r • z.2.2 i
  let S := fun r : ℝ => σ + r • σ' i
  change Varies (fun r => phys (S r) (U r)) (Real.exp (theta σ u) • g)
    ((Real.exp (theta σ u) * rho z i) • g + Real.exp (theta σ u) • (_ : G)) at hb
  rw [he, one_smul, one_mul, one_smul, add_comm] at hb
  have hd : ContDiffAt ℝ 1 hdens g := hdens_cd contDiffAt_id h.det_ne
  have hr := (hb.map (hd.differentiableAt one_ne_zero)).clm mat

  have hw : Varies (fun r => weight (S r) (U r)) (weight σ u)
      (weight σ u * logGrad z i) := by
    have hf := hu.map ((flux_cd contDiffAt_id h).differentiableAt one_ne_zero)
    simp only [id_eq] at hf
    refine (hσ.exp_map.smul (hf.smul hf)).change_deriv ?_
    simp only [smul_eq_mul, logGrad, weight]
    have := flux_pos h
    field_simp
    ring
  rw [weight_eq h, he, one_mul] at hw
  rw [smul_add, ← mul_smul, add_comm]
  have hl := hw.smul (hu.map (psym_diff h))
  exact (hl.congr ((hu.tendsto.eventually (isOpen_good.mem_nhds h)).mono
    fun _ hy => hdens_phys hy _)).unique hr

theorem bil_def (m : M) (v w) : bil m v w = v ⬝ᵥ m *ᵥ w := rfl

theorem density_bil (h : Good u) (i ξ) :
    den u * bil (rayDA z i) ξ ζ + logGrad z i * (ξ ⬝ᵥ ℓ) =
      -((lorenz g ξ *ᵥ D i) ⬝ᵥ ℓ) := by
  have e := congrArg (fun m => bil m ξ ζ) (density_var h i)
  rw [smul_bil, add_bil, smul_bil, bil_def (psym u), psym_mulVec, dotProduct_smul, smul_eq_mul,
    bil_comm (isSymm_mat _), bil_def (mat _), hdens_lorenz h.det_ne, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, ← rayVec, dot_rayVec _ ζ] at e
  rw [mul_comm (den u), mul_assoc, mul_add, mul_left_comm (den u) (logGrad _ _),
    mul_inv_cancel_left₀ h.den_pos.ne', ← mul_neg] at e
  exact mul_left_cancel₀ (dvol_pos h.det_ne).ne' e

theorem drift_logGrad (h : RayNull u ζ) : 2 * q * drift z ζ = logGrad z ⬝ᵥ ℓ := by
  unfold drift rayDU
  rw [map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, Finset.sum_div, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rayVel, Pi.smul_apply, smul_eq_mul, logGrad]
  have := h.q
  have := flux_pos h.good
  field_simp

theorem drift_div (h : RayNull u ζ) :
    den u * (rayDiv z ⬝ᵥ ζ) + 2 * q * drift z ζ = -(H z ⬝ᵥ ℓ) := by
  have a : rayDiv z ⬝ᵥ ζ = ∑ i, (rayDA z i *ᵥ ζ) i := by
    simp only [dotProduct, rayDiv, Finset.sum_mul]
    rw [Finset.sum_comm]; rfl
  have b : H z = ∑ i, lorenz g (Pi.single i 1) *ᵥ D i := gaugePrincipal_eq_sum h.good.det_ne _
  rw [a, b, drift_logGrad h, Finset.mul_sum, dotProduct, ← Finset.sum_add_distrib,
    sum_dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [bil_single_left, single_dotProduct, one_mul] using
    density_bil (ζ := ζ) h.good i (Pi.single i 1)

theorem denom_eq (h : Good u) :
    2 * q = den u * (2 * (psym u *ᵥ ζ) 0) := by
  rw [psym_mulVec, Pi.smul_apply, smul_eq_mul, mul_left_comm (den u),
    mul_inv_cancel_left₀ h.den_pos.ne']

/-! ### Half-weight generators -/

theorem factor_ne (h : RayNull u ζ) : 2 * q ≠ 0 :=
  mul_ne_zero two_ne_zero h.q

theorem rate_mul {I : Type} [Fintype I] [DecidableEq I] (h : RayNull u ζ)
    (b : Ix → Matrix I I ℝ) (v) :
    (2 * q) • (LC.rate (psym u) (rayDiv z) b ζ *ᵥ v + drift z ζ • v) =
      (-(H z ⬝ᵥ ℓ)) • v - den u • ∑ i, b i *ᵥ modGrad ζ v i := by
  rw [← drift_div h, smul_add, LC.rate, smul_mulVec]
  nth_rw 1 [denom_eq h.good]
  rw [mul_smul, smul_inv_smul₀ (mul_ne_zero two_ne_zero h.time),
    sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec]
  simp only [smul_mulVec, modGrad, mulVec_smul]
  rw [add_smul, mul_smul (den u), mul_smul (2 * _), smul_sub, sub_add_eq_add_sub]

theorem lc_mul (h : RayNull u ζ) (L : LC Ix ℝ) (v) :
    (2 * q) • (LC.rate (psym u) (rayDiv z) L.b ζ *ᵥ v + drift z ζ • v) =
      (-(H z ⬝ᵥ ℓ)) • v - den u • L.lower (0, modGrad ζ v) := by
  rw [rate_mul h, LC.lower, mulVec_zero, add_zero]

theorem genC (h : RayNull u ζ) (v) :
    rayGenCW z ζ *ᵥ v + drift z ζ • v = rateC s g (H z) ζ v := by
  rw [rateC, eq_inv_smul_iff₀ (factor_ne h), rayGenCW, lc_mul h, cw_lower, cLower_eq]
  rw [neg_smul, neg_smul, smul_neg, smul_inv_smul₀ h.good.den_pos.ne',
    Q_mod h.good.det_ne, ← H_eq, sub_neg_eq_add, add_assoc, neg_add_cancel_left]

theorem lie_mod (a : Jet1 G) (ξ v) :
    lie a (0, modGrad ξ v) = symGauge ξ *ᵥ mat a.1 *ᵥ v := by
  simp only [lie, Pi.zero_apply, zero_smul, zero_add, modGrad, mulVec_smul]
  rw [← sum_symGauge, sum_mulVec]
  simp only [smul_mulVec]

theorem mod_mv (ξ v w : X) :
    of (modGrad ξ v) *ᵥ w = (w ⬝ᵥ v) • ξ := by
  funext i
  change (ξ i • v) ⬝ᵥ w = _ * _
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, mul_comm]

theorem genX (h : RayNull u ζ) (v) :
    rayGenXW z ζ *ᵥ v + drift z ζ • v = rateX s g (H z) ζ v := by
  rw [rateX, eq_inv_smul_iff₀ (factor_ne h), rayGenXW, lc_mul h, xw_lower]
  simp only [xLower, lie_mod, mod_mv, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [neg_smul, psym, smul_mulVec, smul_inv_smul₀ h.good.den_pos.ne']
  rfl

/-! ### Evolution in physical variables

Use variations along the ray, speeded by twice the zeroth component
of the ray vector. The amplitudes are scalar-weighted (generator plus
drift). After factoring out parallel transport and the change in scale,
the metric and frequency hold still, and the physical metric amplitude
changes at rate `scatter`. -/

local notation "Q" => (2 * q)
local notation "r" => (rho z ⬝ᵥ ℓ)
local notation "Γ" => along g D ℓ
local notation "A" => rayGen z ζ
local notation "L" => lift u

variable (z ζ)

def fastU := Q • rayDU z ζ

def fast (k : G) := Q • (A *ᵥ k + drift z ζ • k)

def carry (m : G) := (2 : ℝ) • slot Γ m - (2 * r) • m

def scatter (m : G) :=
  -(symGauge ζ *ᵥ correction s g D m) -
    (2 : ℝ) • response s g D (lorenz g ζ *ᵥ m)

variable {z ζ}

theorem fastU_sum (h : RayNull u ζ) :
    fastU z ζ = (2 : ℝ) • ∑ i, ℓ i • z.2.2 i := by
  rw [fastU, mul_smul, rayDU, Finset.smul_sum]
  simp only [rayVel, Pi.smul_apply, smul_eq_mul, ← mul_smul, mul_inv_cancel_left₀ h.q]

theorem carry_body (h : RayNull u ζ) : dBody u (fastU z ζ) = carry z ζ g := by
  rw [carry, along_metric h.good.det_ne, dotProduct_comm, dotProduct, mul_smul,
    ← smul_sub, Finset.sum_smul, ← Finset.sum_sub_distrib, fastU_sum h,
    map_smul, map_sum]
  simp only [state, map_smul, smul_add, mul_smul, add_sub_cancel_right]

theorem fast_eq (h : RayNull u ζ) (k) :
    fast z ζ k =
      (-(H z ⬝ᵥ ℓ)) • k + den u • rhsTangent z (modGrad ζ k) := by
  rw [fast, rayGen, rate_mul h, Form.linB_contract,
    fderiv_form_rhs h.good, smul_neg, sub_neg_eq_add]

theorem fast_lift (h : RayNull u ζ) (k) :
    bendLift u k (fastU z ζ) + L *ᵥ fast z ζ k =
      carry z ζ (L *ᵥ k) + scatter z ζ (L *ᵥ k) := by
  rw [fast_eq h, mulVec_add, mulVec_smul, mulVec_smul,
    rhsTangent_lift h.good, srcTangent, lift_mod, corrTangent_mod,
    tangent_mod h.good.det_ne, ten_mat, ← H_eq, scatter, carry, fastU_sum h,
    map_smul, neg_smul]
  abel

theorem along_swap (a : G) (d : Ix → G) (ξ l v) :
    bil (along a d v) ξ l = bil (along a d l)ᵀ v ξ := by
  rw [← bil_transpose, bil_def, bil_def, ← contract_mv, ← contract_mv]
  exact bil_comm (isSymm_mat _) l v

theorem along_leg (h : RayNull u ζ) (i) :
    bil (mat (D i)) ℓ ℓ = 2 * (Γᵀ *ᵥ ζ) i := by
  have e := along_metric h.good.det_ne D (Pi.single i 1)
  simp [Pi.single_apply] at e
  rw [← e, mat_slot, add_bil, bil_transpose, ← two_mul, ← bil_mulVec_right]
  congr 1
  rw [rayVec, bil_raise_left (isSymm_mat _) h.good.det_ne, ← rayVec, ← bil_def,
    along_swap, bil_single_left]

theorem rayDK_fast (h : RayNull u ζ) :
    Q • rayDK z ζ = (2 : ℝ) • (Γᵀ *ᵥ ζ) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, rayDK]
  have hd := density_bil (ζ := ζ) h.good i ζ
  have hp : ζ ⬝ᵥ ℓ = 0 := h.null
  rw [hp, mul_zero, add_zero, lorenz_formula h.good.det_ne, sub_dotProduct, smul_dotProduct,
    hp, smul_zero, sub_zero, dotProduct_comm, ← bil_def, ← rayVec, along_leg h] at hd
  rw [denom_eq h.good, mul_assoc, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.time),
    mul_neg, hd, neg_neg]

variable (z ζ)

def frame (t : ℝ) := (1 : M) + t • ((-2 : ℝ) • Γ)
def gain (t : ℝ) := 1 + t • (2 * r)
def strip (t : ℝ) (m : G) := gain z ζ t • (pullMat (frame z ζ t) *ᵥ m)
def curve (t : ℝ) := (u, ζ) + t • (Q • rayD z ζ)
def amp (k : G) (t : ℝ) := k + t • fast z ζ k

local notation "F" => frame z ζ
local notation "T" => strip z ζ
local notation "c" => curve z ζ

theorem varies_curve : Varies c (u, ζ) (Q • rayD z ζ) := Varies.line ..

theorem varies_u : Varies (fun t => (c t).1) u (fastU z ζ) := (varies_curve z ζ).fst

theorem varies_amp (k) : Varies (amp z ζ k) k (fast z ζ k) := Varies.line ..

theorem varies_frame : Varies F 1 ((-2 : ℝ) • Γ) := Varies.line ..

theorem varies_gain : Varies (gain z ζ) 1 (2 * r) := Varies.line ..

theorem varies_strip {f : ℝ → G} {m v} (hf : Varies f m v) :
    Varies (fun t => T t (f t)) m (v - carry z ζ m) := by
  have h := varies_frame z ζ
  simp only [strip, pullMat_mulVec]
  have hm := ((h.transp.matmul (hf.clm mat)).matmul h).clm ten
  rw [transpose_one, one_mul, mul_one, ten_mat, mul_one, one_mul] at hm
  have hv := (varies_gain z ζ).smul hm
  rw [one_smul, one_smul] at hv
  refine hv.change_deriv ?_
  simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, carry, slot, map_add, map_smul,
    ten_mat]
  module

theorem varies_local : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ gain z ζ t ≠ 0 :=
  (((continuous_id.matrix_det.tendsto _).comp (varies_frame z ζ).tendsto).eventually
    (eventually_ne_nhds (by simp))).and
      ((varies_gain z ζ).tendsto.eventually (eventually_ne_nhds one_ne_zero))

theorem varies_stripLift {f : ℝ → G} {k v} (hf : Varies f k v) :
    Varies (fun t => T t (lift (c t).1 *ᵥ f t)) (L *ᵥ k)
      (bendLift u k (fastU z ζ) + L *ᵥ v - carry z ζ (L *ᵥ k)) :=
  varies_strip z ζ ((varies_u z ζ).lift_mv hf)

variable {z ζ}
variable (h : RayNull z.2.1 ζ)
include h

theorem varies_restAmp (k) :
    Varies (fun t => T t (lift (c t).1 *ᵥ amp z ζ k t)) (L *ᵥ k)
      (scatter z ζ (L *ᵥ k)) := by
  refine (varies_stripLift z ζ (varies_amp z ζ k)).change_deriv ?_
  rw [fast_lift h, add_sub_cancel_left]

theorem varies_restMetric :
    Varies (fun t => T t (body (c t).1)) g 0 := by
  refine (varies_strip z ζ ((varies_u z ζ).map' (body_deriv u))).change_deriv ?_
  rw [carry_body h, sub_self]

theorem varies_restCov :
    Varies (fun t => (F t)ᵀ *ᵥ (c t).2) ζ 0 := by
  have hk : Varies (fun t => (c t).2) ζ (Q • rayDK z ζ) := (varies_curve z ζ).snd
  simpa only [transpose_one, transpose_smul, smul_mulVec, rayDK_fast h,
    one_mulVec, neg_smul, transpose_neg, neg_mulVec, neg_add_cancel] using
    (varies_frame z ζ).transp.mv hk

/-! ### Constraint symbol -/

theorem constraint_var (k) :
    Varies (fun t => (F t)ᵀ *ᵥ sC (c t).1 (c t).2 *ᵥ amp z ζ k t)
      (lorenz g ζ *ᵥ L *ᵥ k) (lorenz g ζ *ᵥ scatter z ζ (L *ᵥ k)) := by
  have hd : ContDiffAt ℝ 1 (fun x : G × X => lorenz x.1 x.2) (g, ζ) :=
    lorenz_cd contDiffAt_fst contDiffAt_snd h.good.det_ne
  have v := ((varies_restMetric h).prodMk (varies_restCov h)).map
    (hd.differentiableAt one_ne_zero)
  have w := v.mv (varies_restAmp h k)
  rw [Prod.mk_zero_zero, map_zero, zero_mulVec, zero_add] at w
  apply w.congr
  filter_upwards [varies_local z ζ] with t ht
  rw [strip, strip, lorenz_smul_left ht.2, smul_mulVec, mulVec_smul, inv_smul_smul₀ ht.2,
    lorenz_pullCov ht.1, sC, ← mulVec_mulVec]

theorem scatterC (k) :
    lorenz g ζ *ᵥ scatter z ζ (L *ᵥ k) =
      (-2 : ℝ) • (Γᵀ *ᵥ sC u ζ *ᵥ k) + Q • rateC s g (H z) ζ (sC u ζ *ᵥ k) := by
  rw [scatter, mulVec_sub, mulVec_neg, mulVec_mulVec, lorenz_symGauge h.good.det_ne,
    h.null, zero_smul, zero_mulVec, mulVec_smul, sC, ← mulVec_mulVec, H_eq,
    ← response_rate h.good.det_ne h.q, smul_sub, neg_smul]
  abel

theorem constraint_ray :
    fderiv ℝ (fun x : G × X => sC x.1 x.2) (u, ζ) (rayD z ζ) + sC u ζ * A =
      rayGenCW z ζ * sC u ζ := by
  suffices ∀ k, fderiv ℝ (fun x : G × X => sC x.1 x.2) (u, ζ) (rayD z ζ) *ᵥ k +
      sC u ζ *ᵥ A *ᵥ k = rayGenCW z ζ *ᵥ sC u ζ *ᵥ k by
    apply ext_of_mulVec_single
    intro i
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact this _
  intro k
  have hd : ContDiffAt ℝ 1 (fun x : G × X => sC x.1 x.2) (u, ζ) :=
    sC_cd contDiffAt_fst contDiffAt_snd h.good
  have v := ((varies_curve z ζ).map (hd.differentiableAt one_ne_zero)).mv (varies_amp z ζ k)
  have e := ((varies_frame z ζ).transp.mv v).unique (constraint_var h k)
  dsimp only at e
  rw [transpose_one, one_mulVec, transpose_smul, smul_mulVec, scatterC h,
    add_right_inj, map_smul, smul_mulVec, fast, mulVec_smul, ← smul_add,
    smul_right_inj (factor_ne h), ← genC h, mulVec_add, mulVec_smul,
    ← add_assoc, add_left_inj] at e
  exact e

omit h in
theorem scatter_gauge {m} (hm : lorenz g ζ *ᵥ m = 0) :
    scatter z ζ m = -(symGauge ζ *ᵥ correction s g D m) := by
  rw [scatter, hm, response_zero, smul_zero, sub_zero]

/-! ### Gauge symbol -/

variable (z ζ)
omit h in
def restFast (v) := Q • rateX s g (H z) ζ v + (2 : ℝ) • (Γ *ᵥ v)
omit h in
def restVec (v) (t : ℝ) := v + t • restFast z ζ v
variable {z ζ}

theorem scatterJ (v) :
    scatter z ζ (L *ᵥ sJ u ζ *ᵥ v) =
      symGauge ζ *ᵥ mat g *ᵥ restFast z ζ v := by
  rw [mulVec_mulVec, lift_sJ h.good, ← mulVec_mulVec, scatter_gauge]
  · rw [restFast, H_eq, ← correction_rate h.good.det_ne h.q, mulVec_neg, neg_neg]
  rw [mulVec_mulVec, lorenz_symGauge h.good.det_ne, h.null, zero_smul,
    zero_mulVec]

omit h in
theorem gauge_vel (v) :
    Varies (fun t => F t *ᵥ restVec z ζ v t) v (Q • rateX s g (H z) ζ v) := by
  have w := (varies_frame z ζ).mv (Varies.line v (restFast z ζ v))
  rw [smul_mulVec, one_mulVec, one_mulVec] at w
  refine w.change_deriv ?_
  rw [restFast, neg_smul]
  abel

theorem gauge_var (v) :
    Varies (fun t =>
        T t (lift (c t).1 *ᵥ sJ (c t).1 (c t).2 *ᵥ F t *ᵥ restVec z ζ v t))
      (symGauge ζ *ᵥ mat g *ᵥ v)
      (scatter z ζ (L *ᵥ sJ u ζ *ᵥ v)) := by
  have hd : ContDiffAt ℝ 1 symGauge ζ := symGauge_cd contDiffAt_id
  have vh := (varies_restCov h).map (hd.differentiableAt one_ne_zero)
  have vv : Varies (restVec z ζ v) v (restFast z ζ v) := Varies.line ..
  have w := vh.mv (((varies_restMetric h).clm mat).mv vv)
  rw [map_zero, map_zero, zero_mulVec, zero_mulVec, zero_add, zero_add] at w
  rw [scatterJ h]
  apply w.congr
  refine ((varies_u z ζ).tendsto.eventually (isOpen_good.eventually_mem h.good)).mono fun t ht => ?_
  dsimp only
  rw [mulVec_mulVec _ (lift _), lift_sJ ht, strip, strip, map_smul, mat_pullMat]
  simp only [smul_mulVec, mulVec_smul, ← mulVec_mulVec, symGauge_pullCov]

theorem gauge_ray :
    fderiv ℝ (fun x : G × X => sJ x.1 x.2) (u, ζ) (rayD z ζ) + sJ u ζ * rayGenXW z ζ =
      A * sJ u ζ := by
  suffices ∀ v, fderiv ℝ (fun x : G × X => sJ x.1 x.2) (u, ζ) (rayD z ζ) *ᵥ v +
      sJ u ζ *ᵥ rayGenXW z ζ *ᵥ v = A *ᵥ sJ u ζ *ᵥ v by
    apply ext_of_mulVec_single
    intro i
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact this _
  intro v
  have hd : ContDiffAt ℝ 1 (fun x : G × X => sJ x.1 x.2) (u, ζ) :=
    sJ_cd contDiffAt_fst contDiffAt_snd h.good
  have hv := ((varies_curve z ζ).map (hd.differentiableAt one_ne_zero)).mv (@gauge_vel z ζ v)
  have e := (varies_stripLift z ζ hv).unique (gauge_var h v)
  dsimp only at e
  rw [sub_eq_iff_eq_add', ← fast_lift h, add_right_inj] at e
  have a := mv_inj (lift_det h.good) e
  rw [fast, map_smul, smul_mulVec, mulVec_smul, ← smul_add, smul_right_inj (factor_ne h),
    ← genX h, mulVec_add, mulVec_smul, ← add_assoc, add_left_inj] at a
  exact a

/-! ### Polarization pairing -/

def innerMat (a : G) := (dvol a)⁻¹ • dewitt a

omit h in
theorem inner_app (a k l) :
    k ⬝ᵥ innerMat a *ᵥ l = (k ⬝ᵥ dewitt a *ᵥ l) / dvol a := by
  rw [innerMat, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]

omit h in
theorem inner_rest {t} (hf : (F t).det ≠ 0) (ht : gain z ζ t ≠ 0) (a k l) :
    T t k ⬝ᵥ innerMat (T t a) *ᵥ T t l = k ⬝ᵥ innerMat a *ᵥ l := by
  rw [inner_app, inner_app]
  unfold strip
  rw [dewitt_smul ht, mulVec_smul, dewitt_pullMat hf, smul_dotProduct, dotProduct_smul,
    dotProduct_comm, weigh_dot_pullMat hf, dotProduct_comm, dvol_smul, dvol_pullMat,
    smul_eq_mul, smul_eq_mul, sq, ← mul_assoc,
    mul_div_mul_left _ _ (mul_ne_zero ht ht),
    mul_div_mul_left _ _ (abs_ne_zero.mpr hf)]

omit h in
theorem scatter_null {k l}
    (hk : lorenz g ζ *ᵥ k = 0) (hl : lorenz g ζ *ᵥ l = 0) :
    scatter z ζ k ⬝ᵥ innerMat g *ᵥ l = 0 := by
  rw [inner_app, scatter_gauge hk, neg_dotProduct, mv_dot, mulVec_mulVec,
    transpose_symGauge_dewitt, smul_mulVec, ← mulVec_mulVec, hl, mulVec_zero, smul_zero,
    dotProduct_zero, neg_zero, zero_div]

theorem tt_constant {k l} (hk : sC u ζ *ᵥ k = 0) (hl : sC u ζ *ᵥ l = 0) :
    Varies (fun t => amp z ζ k t ⬝ᵥ tt (c t).1 *ᵥ amp z ζ l t)
      ((L *ᵥ k) ⬝ᵥ innerMat g *ᵥ L *ᵥ l) 0 := by
  have hd : ContDiffAt ℝ 1 innerMat g :=
    ((dvol_cd contDiffAt_id h.good.det_ne).inv (dvol_pos h.good.det_ne).ne').smul
      (dewitt_cd contDiffAt_id h.good.det_ne)
  have sym : (innerMat g).IsSymm := (dewitt_sym h.good.det_ne).smul _
  have vm := (varies_restMetric h).map (hd.differentiableAt one_ne_zero)
  have v := (varies_restAmp h k).dot (vm.mv (varies_restAmp h l))
  rw [sC, ← mulVec_mulVec] at hk hl
  rw [map_zero, zero_mulVec, zero_add, scatter_null hk hl, zero_add,
    dot_mv _ (innerMat g) (scatter z ζ _), sym.eq] at v
  refine (v.change_deriv ?_).congr ?_
  · rw [dotProduct_comm]; exact scatter_null hl hk
  filter_upwards [varies_local z ζ] with t ht
  rw [inner_rest ht.1 ht.2, inner_app, tt_lift]

theorem tt_ray {k l} (hk : sC u ζ *ᵥ k = 0) (hl : sC u ζ *ᵥ l = 0) :
    k ⬝ᵥ (fderiv ℝ tt u (rayDU z ζ) + Aᵀ * tt u + tt u * A +
      (2 * drift z ζ) • tt u) *ᵥ l = 0 := by
  have hd : ContDiffAt ℝ 1 tt u := tt_cd contDiffAt_id h.good
  have vm := (varies_u z ζ).map (hd.differentiableAt one_ne_zero)
  have e := ((varies_amp z ζ k).dot (vm.mv (varies_amp z ζ l))).unique (tt_constant h hk hl)
  rw [fast, fastU, fast, smul_dotProduct, add_dotProduct, mv_dot, smul_dotProduct,
    map_smul, smul_mulVec, mulVec_smul, mulVec_add, mulVec_smul, ← smul_add,
    dotProduct_smul, ← smul_add, smul_eq_zero_iff_right (factor_ne h)] at e
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at e ⊢
  linear_combination e

/-! ### Polarization in a moving screen -/

def shapeJet (w : Z) : Ix → G := fun i => dBody w.2.1 (w.2.2 i)

local notation "Υ" => along g (shapeJet z) ℓ

theorem connect_diff (v) :
    (2 : ℝ) • (Γ *ᵥ v) =
      (2 : ℝ) • (Υ *ᵥ v) + r • v + (rho z ⬝ᵥ v) • ℓ -
        bil (mat g) ℓ v • rayVec g (rho z) := by
  generalize rayVec g ζ = w
  nth_rw 4 [← rayVec_mv h.good.det_ne w]
  nth_rw 3 [← rayVec_mv h.good.det_ne v]
  funext i
  simp only [shapeJet, along, conn, PDE.Ein.gamma, field, state, map_add, map_smul,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, bil, rayVec, mulVec, dotProduct, of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  tensor_ring! [(isSymm_mat g).apply]

section
variable {m : G} (hm : lorenz (body z.2.1) ζ *ᵥ m = 0)
include hm

theorem leg_transverse {v} (hv : ζ ⬝ᵥ v = 0) :
    bil (mat m) ℓ v = 0 := by
  rw [bil_eq_dot (isSymm_mat _), mv_rayVec h.good.det_ne hm, smul_dotProduct, hv, smul_zero]

theorem bil_connect {v w} (hv : ζ ⬝ᵥ v = 0) (hw : ζ ⬝ᵥ w = 0) :
    2 * bil (mat m) (Γ *ᵥ v) w - r * bil (mat m) v w =
      2 * bil (mat m) (Υ *ᵥ v) w := by
  have hz : bil (mat g) ℓ v = 0 :=
    (bil_raise_left (isSymm_mat _) h.good.det_ne ζ v).trans hv
  rw [← bil_smul_left, connect_diff h, hz, zero_smul, sub_zero, bil_add_left, bil_add_left,
    bil_smul_left, bil_smul_left, bil_smul_left, leg_transverse h hm hw, mul_zero, add_zero,
    add_sub_cancel_right]

theorem bil_rate {v w} (hv : ζ ⬝ᵥ v = 0) (hw : ζ ⬝ᵥ w = 0) :
    bil (mat (carry z ζ m + scatter z ζ m)) v w =
      2 * bil (mat m) (Υ *ᵥ v) w + 2 * bil (mat m) (Υ *ᵥ w) v := by
  have hs : bil (mat (scatter z ζ m)) v w = 0 := by
    rw [scatter_gauge hm, map_neg, neg_bil, bil, eval_symGauge, dotProduct_comm _ ζ, hv,
      dotProduct_comm _ ζ, hw, zero_mul, mul_zero, add_zero, neg_zero]
  rw [map_add, add_bil, hs, add_zero, carry, map_sub, map_smul, map_smul, sub_bil,
    smul_bil, smul_bil, mat_slot, add_bil, bil_transpose, ← bil_mulVec_right, ← bil_mulVec_right,
    ← bil_connect h hm hv hw, ← bil_connect h hm hw hv]
  have sym := bil_comm (isSymm_mat m)
  rw [sym v, sym w (Γ *ᵥ v), sym w v]
  ring

theorem varies_bil {p : ℝ → G} (hp : Varies p m (carry z ζ m + scatter z ζ m))
    {v w : ℝ → X} {x y dx dy} {bx by' : ℝ}
    (hv : Varies v x (dx - (2 : ℝ) • (Υ *ᵥ x) + bx • ℓ))
    (hw : Varies w y (dy - (2 : ℝ) • (Υ *ᵥ y) + by' • ℓ))
    (hx : ζ ⬝ᵥ x = 0) (hy : ζ ⬝ᵥ y = 0) :
    Varies (fun t => bil (mat (p t)) (v t) (w t))
      (bil (mat m) x y) (bil (mat m) dx y + bil (mat m) x dy) := by
  refine (hv.dot ((hp.clm mat).mv hw)).change_deriv ?_
  rw [dotProduct_add, ← bil, ← bil, ← bil, bil_rate h hm hx hy,
    bil_comm (isSymm_mat m) x (_ + _), bil_comm (isSymm_mat m) x dy]
  simp only [bil_add_left, bil_sub_left, bil_smul_left,
    leg_transverse h hm hx, leg_transverse h hm hy, mul_zero, add_zero]
  abel

def turnPair (a : ℝ) (e : Spin.Pair) : Spin.Pair := ![-(a • e 1), a • e 0]

def skew (a : ℝ) : Mat 2 2 := (2 * a) • !![0, -1; 1, 0]

theorem varies_spin {p : ℝ → G} (hp : Varies p m (carry z ζ m + scatter z ζ m))
    {f : ℝ → Spin.Pair} {a : ℝ} {e : Spin.Pair} {b : Fin 2 → ℝ}
    (he : ∀ i, Varies (fun t => f t i) (e i)
      (turnPair a e i - (2 : ℝ) • (Υ *ᵥ e i) + b i • ℓ))
    (ht : ∀ i, ζ ⬝ᵥ e i = 0) :
    Varies (fun t => screen (f t) *ᵥ p t) (screen e *ᵥ m) (skew a *ᵥ screen e *ᵥ m) := by
  have v (i j) := varies_bil h hm hp (he i) (he j) (ht i) (ht j)
  have sym := bil_comm (isSymm_mat m) (e 1) (e 0)
  apply Varies.pi
  intro i
  fin_cases i
  · simp only [screen_mulVec, Fin.zero_eta, ite_true, ← bil_def, div_eq_mul_inv]
    refine (((v 0 0).sub (v 1 1)).mul_const _).change_deriv ?_
    simp [skew, turnPair, mulVec, dotProduct, Fin.sum_univ_two,
      bil_neg_left, bil_neg_right, bil_smul_left, bil_smul_right, sym]
    ring
  · simp only [screen_mulVec, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, ← bil_def]
    refine (v 0 1).change_deriv ?_
    simp [skew, turnPair, mulVec, dotProduct, Fin.sum_univ_two,
      bil_neg_left, bil_smul_left, bil_smul_right]
    ring

end

open SmoothBranching.Bichar (wav tang)

omit h in
theorem speedup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} {t v} (hp : HasDerivAt p v t) (a : ℝ) :
    Varies (fun w => p (t + w * a)) (p t) (a • v) := by
  have d : HasDerivAt (fun w => t + w * a) a 0 := (Varies.line t a).deriv
  refine ⟨by simp, ?_⟩
  exact HasDerivAt.scomp 0 (show HasDerivAt p v (t + 0 * a) from by simpa) d

variable {U : X → G} {x : ℝ → X} {p : ℝ → V 3} {e : ℝ → Spin.Pair} {t a : ℝ}

def metric (U : X → G) := fun y => mat (body (U y))

omit h in
theorem christ_shape (hj : z.2 = j1 U (x t)) (hd : DifferentiableAt ℝ U (x t)) (v) :
    Coord.christApply (metric U) (x t) ℓ v = Υ *ᵥ v := by
  have d (i) : pd i (metric U) (x t) = mat (shapeJet z i) := by
    rw [shapeJet, hj]
    exact DFunLike.congr_fun
      ((mat.hasFDerivAt.comp _ (body_deriv _)).comp _ hd.hasFDerivAt).fderiv _
  have m : metric U (x t) = mat g := by rw [hj]; rfl
  funext i
  simp only [Coord.christApply, Coord.christ, m, d, along, conn, PDE.Ein.gamma, field,
    mulVec, dotProduct, of_apply]
  tensor_ring!

theorem varies_axes (hj : z.2 = j1 U (x t)) (hd : DifferentiableAt ℝ U (x t))
    (hw : ζ = wav (metric U (x t)) (p t))
    (hx : HasDerivAt x (rayVel g ζ) t) (he : Spin.Turns (metric U) x p e t a) (i) :
    Varies (fun w => e (t + w * Q) i) (e t i)
      (turnPair (Q * a) (e t) i - (2 : ℝ) • (Υ *ᵥ e t i) +
        (2 * Spin.covariant (metric U) x (fun y => e y i) t 0) • ℓ) := by
  have m : metric U (x t) = mat g := by rw [hj]; rfl
  have hp : turnPair (Q * a) (e t) i = Q •
      Spin.proj (metric U (x t)) (p t) (Spin.covariant (metric U) x (fun y => e y i) t) := by
    fin_cases i <;> simp [turnPair, he.first, he.second, mul_smul]
  have hr : q • tang (metric U (x t)) (p t) = ℓ := by
    rw [hw, m]
    exact (Bichar.raise_wav h.good.sliced he.pos.ne).symm
  refine (speedup (he.diff i).hasDerivAt Q).change_deriv ?_
  rw [hp, Spin.proj, Spin.covariant, hx.deriv, rayVel,
    Coord.christApply_smul_left, christ_shape hj hd, smul_sub, smul_add,
    mul_smul (2 : ℝ) q (_ • _), smul_inv_smul₀ h.q,
    mul_smul (2 : ℝ) q (_ • _), smul_comm q, hr, ← mul_smul]
  abel

omit h in
theorem varies_shape (hj : z.2 = j1 U (x t)) (hd : DifferentiableAt ℝ U (x t))
    (hx : HasDerivAt x (rayVel g ζ) t) :
    Varies (fun w => U (x (t + w * Q))) u (fastU z ζ) := by
  rw [fastU, rayDU, hj]
  have v := speedup (hd.hasFDerivAt.comp_hasDerivAt t hx) Q
  rw [fderiv_apply_eq_sum_pd, hj] at v
  exact v

theorem screen_ray (hj : z.2 = j1 U (x t)) (hd : DifferentiableAt ℝ U (x t))
    (hw : ζ = wav (metric U (x t)) (p t))
    (hx : HasDerivAt x (rayVel g ζ) t) (he : Spin.Turns (metric U) x p e t a) {k}
    (hk : sC u ζ *ᵥ k = 0) :
    let b := fun w => screen (e w) * lift (U (x w))
    (deriv b t + b t * A + drift z ζ • b t - skew a * b t) *ᵥ k = 0 := by
  intro b
  have db : DifferentiableAt ℝ b t := by
    have ds : ContDiffAt ℝ 1 screen (e t) := screen_cd contDiffAt_id
    have dl : ContDiffAt ℝ 1 lift (U (x t)) := lift_cd contDiffAt_id
    exact without_expected_type ((ds.differentiableAt one_ne_zero).comp t (differentiableAt_pi.mpr he.diff)).matrix_mul
      ((dl.differentiableAt one_ne_zero).comp (f := U ∘ x) t (hd.comp t hx.differentiableAt))
  have vh := (varies_shape hj hd hx).lift_mv (varies_amp z ζ k)
  rw [fast_lift h] at vh
  rw [sC, ← mulVec_mulVec] at hk
  have vp := varies_spin h hk vh (varies_axes h hj hd hw hx he)
  have ht (i) : ζ ⬝ᵥ e t i = 0 := by
    rw [hw, Spin.wav_dot _ _ (he.pos.trans i).time, (he.pos.trans i).ker]
  have vb := (speedup db.hasDerivAt Q).mv (varies_amp z ζ k)
  have eq := vb.unique ((vp ht).congr (Eventually.of_forall fun _ => mulVec_mulVec ..))
  have sk : skew (Q * a) = Q • skew a := by
    rw [skew, skew, mul_left_comm, mul_smul]
  have b0 : screen (e t) * L = b t := by rw [hj]; rfl
  rw [sk, smul_mulVec, mulVec_mulVec k, b0, fast, smul_mulVec, mulVec_smul,
    ← smul_add, smul_right_inj (factor_ne h), mulVec_add, mulVec_smul] at eq
  rw [sub_mulVec, add_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec k (skew a), add_assoc, eq, sub_self]

end Reduced.Rates

namespace Reduced

public theorem makeRateAPI : RateAPI where
  rate_cw := Rates.genC
  rate_xw := Rates.genX
  rate_sC := Rates.constraint_ray
  rate_sJ := Rates.gauge_ray
  rate_tt := Rates.tt_ray
  rate_screen {u x _ _ t _ ζ _} p hd hg hw hx he hk := by
    have h : RayNull (u (x t)) ζ := by
      rw [hw]
      have hv := Bichar.wav_spec hg.sliced he.pos.ne
      exact ⟨hg, hv.ne, hv.null⟩
    exact Rates.screen_ray (z := (p, j1 u (x t))) h rfl hd hw hx he hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.EAlg.Reduced.makeRateAPI

end Reduced

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg
