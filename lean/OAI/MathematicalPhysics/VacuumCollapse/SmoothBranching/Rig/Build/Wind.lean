module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build.WindAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Winding from circular flashes

Two nearly co-propagating (but distinct) plane waves with circular polarizations chosen
so the curvature scalar-pseudoscalar pair winds. See Ap. Calculate the limiting algebra
in an arbitrary frame; retrieve the strict turns test from focus limits.
See WindAPI for the interface.

Use the common screen (orthogonal to both null wave covectors) to synchronize
polarizations, adjusting within gauge so the metric waves use spatial TT as
required. The adjustment vanishes from the curvature symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open scoped TensorRing.Gen

section
namespace Circular

open Real
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev M := Mat 4 4
abbrev T := T4 4

/-! ## Mixed contractions factor on simple bivectors -/

def kernel (g : M) : T :=
  fun i j a b => g⁻¹ i a * g⁻¹ j b

def pf (g : M) : T :=
  fun i j a b => (-(√|g.det|)⁻¹ / 2) * Curvature.epsilon i j a b

def raw (g : M) (H r s : T) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    (∑ a, ∑ b, H i j a b * r a b k l) * (∑ c, ∑ d, kernel g k l c d * s i j c d)

/-- Bilinear contraction with an arbitrary kernel on the first pair. This
captures both the ordinary contraction and the pseudoscalar. -/
def mix (g : M) (H : T) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (raw g H) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [raw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    tensor_ring

lemma mix_eq (g : M) (H r s : T) : mix g H r s = raw g H r s := rfl

lemma k_eq (g : M) (r : T) : Curvature.k g r = mix g (kernel g) r r := rfl

lemma p_eq (g : M) (r : T) : Curvature.p g r = mix g (pf g) r r := by
  simp only [mix_eq, raw, pf, Curvature.p, Curvature.dual, Curvature.contract,
    ← Finset.mul_sum, mul_assoc]
  rfl

/-- Pair, homogeneous in curvature at fixed metric. -/
def pair (g : Mat 4 4) (r : T4 4) : ℂ := ⟨Curvature.k g r, Curvature.p g r⟩

lemma pair_smul (g : Mat 4 4) (c : ℝ) (r : T4 4) :
    pair g (c • r) = (c ^ 2) • pair g r := by
  apply Complex.ext <;> simp [pair, k_eq, p_eq, pow_two, mul_assoc]

def box (a b : M) : T := fun i j k l => a i j * b k l

def br (H : T) (a b : M) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, H i j k l * a i j * b k l

lemma mix_box (g : M) (H : T) (a b c d : M) :
    mix g H (box a b) (box c d) = br H c a * br (kernel g) b d := by
  simp only [mix_eq, raw, box, br]
  tensor_ring

def wedge (u v : V 4) : M := Matrix.of fun i j => u i * v j - u j * v i

lemma br_kernel (g : M) (u v w z : V 4) :
    br (kernel g) (wedge u v) (wedge w z)
      = 2 * (bil g⁻¹ u w * bil g⁻¹ v z - bil g⁻¹ u z * bil g⁻¹ v w) := by
  simp only [br, wedge, Matrix.of_apply, kernel, bil, Matrix.mulVec, dotProduct]
  tensor_ring!

/-! ## Evaluation of the alternating symbol -/

open Curvature

lemma sum4 (f : (Fin 4 → Fin 4) → ℝ) :
    ∑ a, f a = ∑ i, ∑ j, ∑ k, ∑ l, f ![i, j, k, l] := by
  let e : Fin 4 × Fin 4 × Fin 4 × Fin 4 ≃ (Fin 4 → Fin 4) := {
    toFun := fun (i,j,k,l) => ![i,j,k,l]
    invFun := fun a => (a 0, a 1, a 2, a 3)
    left_inv := fun _ => rfl
    right_inv := fun a => by funext i; fin_cases i <;> rfl
  }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def rows (u v w z : V 4) : M := Matrix.of ![u,v,w,z]

def D (u v w z : V 4) : ℝ := (rows u v w z).det

abbrev d : MultilinearMap ℝ (fun _ : Fin 4 => V 4) ℝ :=
  Matrix.detRowAlternating.toMultilinearMap

lemma det_eq (m : M) : m.det = d m := rfl

lemma D_eq (u v w z : V 4) :
    D u v w z = ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * z l * epsilon i j k l := by
  let r := ![u,v,w,z]
  let e := (1 : M)
  simp only [D, epsilon, det_eq]
  -- Expand by multilinearity; keep determinant opaque to definitional equality.
  generalize d = d
  change d r = _
  have h : r = fun i => ∑ j, r i j • e j := by
    funext i k
    simp [e, Matrix.one_apply]
  rw [h, d.map_sum, sum4]
  simp only [d.map_smul_univ, Fin.prod_univ_four, smul_eq_mul]
  rfl

lemma D_swap {u v w z u' v' w' z' : V 4} (i j : Fin 4) (h : i ≠ j)
    (he : ![u,v,w,z] = ![u',v',w',z'] ∘ Equiv.swap i j) :
    D u v w z = - D u' v' w' z' := by
  have hq : rows u v w z = (rows u' v' w' z').submatrix (Equiv.swap i j) id := by
    rw [rows, he]
    rfl
  rw [D, hq, Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp [D]

lemma D01 (u v w z : V 4) :
    D u v w z = -D v u w z :=
  D_swap 0 1 (by decide) (by funext t; fin_cases t <;> rfl)

lemma D23 (u v w z : V 4) :
    D u v w z = -D u v z w :=
  D_swap 2 3 (by decide) (by funext t; fin_cases t <;> rfl)

lemma D13 (u v w z : V 4) :
    D u v w z = -D u z w v :=
  D_swap 1 3 (by decide) (by funext t; fin_cases t <;> rfl)

lemma br_pf (g : M) (u v w z : V 4) :
    br (pf g) (wedge u v) (wedge w z) =
      -2 * (√|g.det|)⁻¹ * D u v w z := by
  trans -(√|g.det|)⁻¹ / 2 * (D u v w z - D u v z w - D v u w z + D v u z w)
  · simp only [br, wedge, pf, D_eq, Matrix.of_apply]
    tensor_ring
  rw [D01 v, D01 v, D23 u v z w]
  ring

lemma D02 (u v w z : V 4) :
    D u v w z = -D w v u z :=
  D_swap 0 2 (by decide) (by funext t; fin_cases t <;> rfl)

lemma D13_zero (u v w : V 4) : D u v w v = 0 := by linarith [D13 u v w v]

/-! ## Circularly polarized symbols -/

/-- A null wave covector and orthonormal polarization axes. -/
structure Screen (g : M) (k a b : V 4) : Prop where
  symm : g.IsSymm
  kk : bil g⁻¹ k k = 0
  ka : bil g⁻¹ k a = 0
  kb : bil g⁻¹ k b = 0
  aa : bil g⁻¹ a a = 1
  ab : bil g⁻¹ a b = 0
  bb : bil g⁻¹ b b = 1

/-- Circularly polarized Riemann symbol when (c,s)=(cos,sin). -/
def spin (k a b : V 4) (c s : ℝ) : T :=
  let X := wedge k a
  let Y := wedge k b
  c • (box X X - box Y Y) + s • (box X Y + box Y X)

namespace Screen

variable {g : M} {k q a b : V 4}

lemma ak (h : Screen g k a b) : bil g⁻¹ a k = 0 := (bil_comm h.symm.inv ..).trans h.ka
lemma bk (h : Screen g k a b) : bil g⁻¹ b k = 0 := (bil_comm h.symm.inv ..).trans h.kb
lemma ba (h : Screen g k a b) : bil g⁻¹ b a = 0 := (bil_comm h.symm.inv ..).trans h.ab

variable (hk : Screen g k a b) (hq : Screen g q a b)
include hk hq

lemma mix_k (c s e t : ℝ) :
    mix g (kernel g) (spin k a b c s) (spin q a b e t)
      = 8 * (bil g⁻¹ k q)^2 * (c*e + s*t) := by
  simp [spin, mix_box, br_kernel, bil_comm hk.symm.inv q k,
    hk.ka, hk.kb, hq.ka, hq.kb, hk.aa, hk.bb, hk.ab, hk.ba]
  ring

omit hq in
lemma mix_p (c s e t : ℝ) :
    mix g (pf g) (spin k a b c s) (spin q a b e t)
      = 8 * bil g⁻¹ k q * ((√|g.det|)⁻¹ * D k a q b) * (s*e - c*t) := by
  simp [spin, mix_box, br_kernel, hk.ka, hk.kb, hk.aa, hk.bb, hk.ab, hk.ba,
    br_pf, D13_zero, D13 q b k a, D02 q a k b]
  ring

/-- Reverse one sense to take the phase sum (rather than difference):
for our waves the summed wave covector does not annihilate any null vector. -/
lemma pair_spin (u v : ℝ) :
    pair g (spin k a b (cos u) (sin u) + spin q a b (cos v) (-sin v)) =
    ⟨16 * (bil g⁻¹ k q)^2 * cos (u+v),
      16 * bil g⁻¹ k q * ((√|g.det|)⁻¹ * D k a q b) * sin (u+v)⟩ := by
  simp only [pair, k_eq, p_eq, map_add, LinearMap.add_apply,
    hk.mix_k hk, hq.mix_k hq, hk.mix_k hq, hq.mix_k hk, hk.mix_p, hq.mix_p,
    bil_comm hk.symm.inv q k, hk.kk, hq.kk, D02 q a k b, cos_add, sin_add]
  congr 1 <;> ring

def gram (x : ℝ) : M := !![0,0,x,0; 0,1,0,0; x,0,0,0; 0,0,0,1]

lemma gram_eq :
    rows k a q b * g⁻¹ * (rows k a q b)ᵀ = gram (bil g⁻¹ k q) := by
  rw [Matrix.mul_assoc]
  refine Matrix.ext fun i j => ?_
  change bil g⁻¹ (![k,a,q,b] i) (![k,a,q,b] j) = _
  fin_cases i <;> fin_cases j <;>
    simp [gram, bil_comm hk.symm.inv q k, hk.kk, hk.ka, hk.kb, hk.ak, hk.bk,
      hq.kk, hq.ka, hq.kb, hq.ak, hq.bk, hk.aa, hk.bb, hk.ab, hk.ba]

omit hk hq in
lemma gram_det (x : ℝ) : (gram x).det = -(x^2) := by
  rw [Matrix.det_succ_row _ 0]
  simp [Fin.sum_univ_four, gram, Matrix.det_fin_three]
  change x * (-(1*x*1) + 0*x*0) = _
  ring

lemma oriented (hg : g.det < 0) :
    (√|g.det|)⁻¹ * D k a q b = bil g⁻¹ k q ∨ (√|g.det|)⁻¹ * D k a q b = -bil g⁻¹ k q := by
  have h := gram_det (bil g⁻¹ k q)
  rw [← hk.gram_eq hq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, Matrix.det_transpose] at h
  rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, inv_pow, sq_sqrt (abs_nonneg _),
    abs_of_neg hg, inv_neg, D]
  linear_combination -h

omit hq in
lemma transform {A : M} (h : A.det ≠ 0) :
    Screen (pull g A) (Aᵀ *ᵥ k) (Aᵀ *ᵥ a) (Aᵀ *ᵥ b) := by
  have hs : (pull g A).IsSymm := by
    simp [Matrix.IsSymm, pull, hk.symm.eq, mul_assoc]
  constructor <;> simp only [hs, bil_inv_pull _ h, hk.kk, hk.ka, hk.kb, hk.aa, hk.ab, hk.bb]

end Screen

/-! ## Change of frame -/

lemma pull4_add (r s : T) (A : M) : pull4 (r+s) A = pull4 r A + pull4 s A := by
  funext i j k l
  simp only [pull4, eval4, Pi.add_apply]
  tensor_ring

lemma pull4_spin (k a b : V 4) (c s : ℝ) (A : M) :
    pull4 (spin k a b c s) A = spin (Aᵀ *ᵥ k) (Aᵀ *ᵥ a) (Aᵀ *ᵥ b) c s := by
  funext i j p q
  simp only [pull4, eval4, spin, wedge, box, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply, Matrix.col_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  tensor_ring!

def field (k q a b z : V 4) : T :=
  spin k a b (cos (k ⬝ᵥ z)) (sin (k ⬝ᵥ z)) + spin q a b (cos (q ⬝ᵥ z)) (-sin (q ⬝ᵥ z))

def circle (P ω t : ℝ) : ℂ :=
  ⟨P * cos (ω*t), P * sin (ω*t)⟩

lemma winds {g : M} {k q a b Z : V 4}
    (hk : Screen g k a b) (hq : Screen g q a b)
    (hg : g.det < 0) (hm : bil g⁻¹ k q ≠ 0)
    (hz : (k+q) ⬝ᵥ Z ≠ 0) {A : M} (h : A.det ≠ 0) :
    ∃ P > 0, ∃ ω ≠ 0, ∀ t, pair (pull g A) (pull4 (field k q a b (t • Z)) A) =
      circle P ω t := by
  refine ⟨16 * (bil g⁻¹ k q)^2, by positivity, ?_⟩
  have hg' : (pull g A).det < 0 := by
    rw [det_pull]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hg
  have hk' := hk.transform h
  have hq' := hq.transform h
  rcases hk'.oriented hq' hg' with he | he
  · refine ⟨_, hz, fun t => ?_⟩
    rw [field, pull4_add, pull4_spin, pull4_spin, hk'.pair_spin hq', he, bil_inv_pull _ h,
      ← add_dotProduct, dotProduct_smul, smul_eq_mul, mul_comm t, circle,
      pow_two, ← mul_assoc 16 (bil g⁻¹ k q)]
  · refine ⟨_, neg_ne_zero.mpr hz, fun t => ?_⟩
    rw [field, pull4_add, pull4_spin, pull4_spin, hk'.pair_spin hq', he, bil_inv_pull _ h,
      ← add_dotProduct, dotProduct_smul, smul_eq_mul, mul_comm t, circle, neg_mul, cos_neg,
      sin_neg, mul_neg, mul_neg, pow_two, ← mul_assoc 16 (bil g⁻¹ k q), neg_mul]

/-! ## Constructing a shared screen -/

lemma perpendicular (u v : V 3) : ∃ w, w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 := by
  let A := Matrix.of ![u,v]
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simp))
  have h : A *ᵥ dir w = 0 := LinearMap.mem_ker.mp (Submodule.smul_mem _ _ hw)
  exact ⟨dir w, rad_eq_one.mp (rad_dir hne), congrFun h 0, congrFun h 1⟩

def cov (n : V 3) : V 4 := tx 1 (-n)
local notation "η" => eta 4

lemma angle (n n' : V 3) : bil η⁻¹ (cov n) (cov n') = -1 + n ⬝ᵥ n' := by
  rw [inv_eta, bil_eta]
  simp [cov]

lemma null {n : V 3} (hn : rad n = 1) : bil η⁻¹ (cov n) (cov n) = 0 := by
  rw [angle, rad_eq_one.mp hn, neg_add_cancel]

lemma initial {n : V 3} (hn : rad n = 1) :
    ∃ a b, Screen η (cov n) a b := by
  obtain ⟨a, aa, ha, _⟩ := perpendicular n n
  obtain ⟨b, bb, hb, ab⟩ := perpendicular n a
  refine ⟨tx 0 a, tx 0 b, isSymm_eta _, null hn, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [inv_eta, bil_eta]; simp [cov, aa, ab, bb, ha, hb]

open Filter Topology in
lemma second {n : V 3} (hn : rad n = 1) {U : Set (V 3)} (hU : U ∈ 𝓝 n) :
    ∃ n' ∈ U, rad n' = 1 ∧ bil η⁻¹ (cov n) (cov n') < 0 := by
  obtain ⟨a, aa, ha, _⟩ := perpendicular n n
  let f (t : ℝ) := cos t • n + sin t • a
  have hf : Tendsto f (𝓝[>] 0) (𝓝 n) := by
    have : Continuous f := by unfold f; fun_prop
    simpa [f] using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0))
  obtain ⟨t, hmem, ht⟩ := ((hf.eventually_mem hU).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT pi_pos))).exists
  refine ⟨f t, hmem, rad_eq_one.mpr ?_, ?_⟩
  · simp only [f, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      rad_eq_one.mp hn, dotProduct_comm a n, ha, aa, smul_eq_mul]
    linear_combination sin_sq_add_cos_sq t
  rw [angle]
  simp [f, dotProduct_add, dotProduct_smul, ha, rad_eq_one.mp hn]
  nlinarith [sin_sq_add_cos_sq t, sin_pos_of_pos_of_lt_pi ht.1 ht.2]

namespace Screen

variable {g : M} {k q a b : V 4}

/-- Change gauge. This does not change wedges against the wave covector. -/
lemma adjust (h : Screen g k a b) (s t : ℝ) :
    Screen g k (a - s • k) (b - t • k) := by
  refine ⟨h.symm, h.kk, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, h.ka, h.kb, h.ak, h.bk,
      h.kk, h.aa, h.ab, h.bb]

lemma common (h : Screen g k a b) (hq : bil g⁻¹ q q = 0)
    (hm : bil g⁻¹ k q ≠ 0) :
    ∃ a' b', Screen g k a' b' ∧ Screen g q a' b' := by
  let c (u : V 4) := bil g⁻¹ q u / bil g⁻¹ k q
  have hp (u) : bil g⁻¹ q (u - c u • k) = 0 := by
    rw [bil_sub_right, bil_smul_right, bil_comm h.symm.inv q k]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hm).symm
  have hg := h.adjust (c a) (c b)
  exact ⟨_, _, hg, h.symm, hq, hp a, hp b, hg.aa, hg.ab, hg.bb⟩

lemma nonvanish (hk : Screen η k a b) (hq : Screen η q a b) (hm : bil η⁻¹ k q < 0) :
    SpacelikeKer η (k+q) := by
  rw [(lorentz_eta _).spacelikeKer_iff, bil_add_left, bil_add_right, bil_add_right,
    hk.kk, hq.kk, bil_comm hk.symm.inv q k]
  linarith

end Screen

/-! ## Spatial TT representatives -/

open EAlg

def axial (n : V 3) (a : V 4) : V 4 := a - a 0 • cov n

lemma axial_zero (n : V 3) (a : V 4) : axial n a 0 = 0 := by simp [axial, cov]

lemma wedge_axial (n : V 3) (a : V 4) :
    wedge (cov n) (axial n a) = wedge (cov n) a := by
  ext
  simp [axial, wedge]
  ring

open Matrix (vecMulVec) in
def pol (a b : V 4) (c s : ℝ) : M :=
  (2*c) • (vecMulVec a a - vecMulVec b b) + (2*s) • (vecMulVec a b + vecMulVec b a)

lemma mat_pol (a b : V 4) (c s : ℝ) :
    mat (ten (pol a b c s)) = pol a b c s := by
  apply mat_ten_of_isSymm
  simp [Matrix.IsSymm, pol, Matrix.transpose_vecMulVec, add_comm]

lemma pol_mulVec {a b x : V 4} (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0) (c s : ℝ) :
    pol a b c s *ᵥ x = 0 := by
  simp [pol, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    ha, hb]

lemma spatial_dot {a : V 4} (ha : a 0 = 0) (b : V 4) :
    a ⬝ᵥ b = sp a ⬝ᵥ sp b := by
  rw [dotProduct, Fin.sum_univ_succ, ha, zero_mul, zero_add]
  rfl

lemma Screen.tt {n : V 3} {a b : V 4} (h : Screen η (cov n) a b)
    (ha : a 0 = 0) (hb : b 0 = 0) (c s : ℝ) :
    Pulse.TT n (ten (pol a b c s)) := by
  have dot {v : V 4} (hv : v 0 = 0) (w : V 4) : v ⬝ᵥ w = bil η⁻¹ v w := by
    rw [inv_eta, bil_eta, spatial_dot hv, hv]; ring
  have perp {v : V 4} (hv : v 0 = 0) (hp : bil η⁻¹ v (cov n) = 0) :
      v ⬝ᵥ tx 0 n = 0 := by
    rw [spatial_dot hv, sp_tx]
    rw [← dot hv, spatial_dot hv, cov, sp_tx, dotProduct_neg, neg_eq_zero] at hp
    exact hp
  constructor <;> rw [mat_pol]
  · apply pol_mulVec <;> simp [spatial_dot ha, spatial_dot hb, Pulse.e₀]
  · exact pol_mulVec (perp ha h.ak) (perp hb h.bk) c s
  · simp [pol, Matrix.trace_vecMulVec, dot ha, dot hb, h.aa, h.bb, h.ab, h.ba]

def lamp (n : V 3) (a b : V 4) (s : ℝ) : Flash :=
  let x := axial n a
  let y := axial n b
  ⟨n, ten (pol x y 1 0), ten (pol x y 0 (-s))⟩

lemma lamp_dir {n : V 3} (hn : rad n = 1) (a b : V 4) (s : ℝ) :
    dir (lamp n a b s).ξ = n := by simp [lamp, dir, hn]

lemma Screen.good {n : V 3} {a b : V 4} (h : Screen η (cov n) a b)
    (hn : rad n = 1) (s : ℝ) : (lamp n a b s).Good := by
  have h' : Screen η (cov n) (axial n a) (axial n b) := h.adjust ..
  constructor
  · change n ≠ 0
    rintro rfl; simp at hn
  · rw [lamp_dir hn]
    exact h'.tt (axial_zero ..) (axial_zero ..) 1 0
  · rw [lamp_dir hn]
    exact h'.tt (axial_zero ..) (axial_zero ..) 0 (-s)

lemma mat_lamp {n : V 3} (hn : rad n = 1) (a b : V 4) (s : ℝ) (z : V 4) :
    mat ((lamp n a b s).wave z) =
      pol (axial n a) (axial n b) (cos (cov n ⬝ᵥ z)) (s * sin (cov n ⬝ᵥ z)) := by
  simp only [Flash.wave, lamp, hn, map_sub, map_smul, mat_pol, cov]
  unfold pol
  module

/-! ## Plane wave Hessian -/

def tone (u v : M) (t : ℝ) : M := cos t • u - sin t • v

def phase (k : V 4) : V 4 →L[ℝ] ℝ := (dotProductBilin ℝ ℝ k).toContinuousLinearMap

lemma tone_pd (k : V 4) (u v : M) (i : Fin 4) :
    pd i (tone u v ∘ phase k) = tone ((-k i) • v) (k i • u) ∘ phase k := by
  funext x
  let t := phase k x
  have h : HasDerivAt (tone u v) ((-sin t) • u - cos t • v) t :=
    ((hasDerivAt_cos t).smul_const u).sub ((hasDerivAt_sin t).smul_const v)
  have he : phase k (Pi.single i 1) = k i := (dotProduct_single k 1 i).trans (mul_one _)
  rw [pd_comp h.differentiableAt (phase k).differentiableAt, pd_clm, he, h.hasFDerivAt.fderiv]
  change k i • ((-sin t) • u - cos t • v) = cos t • _ - sin t • _
  module

def hess (k : V 4) (u : M) : Coord.DDG 4 := fun i j => (-(k i * k j)) • u

lemma tone_hess (k : V 4) (u v : M) (z : V 4) :
    (Coord.jet2 (tone u v ∘ phase k) z).2 = hess k (tone u v (phase k z)) := by
  funext i j
  change pd i (pd j _) z = _
  rw [tone_pd, tone_pd]
  simp only [Function.comp_apply, tone, hess]
  module

lemma flash_hess (c : Flash) (z : V 4) :
    (Coord.jet2 (mat ∘ c.wave) z).2 =
      hess (tx (rad c.ξ) (-c.ξ)) (mat (c.wave z)) := by
  have e : mat ∘ c.wave =
      tone (mat c.re) (mat c.im) ∘ phase (tx (rad c.ξ) (-c.ξ)) := by
    funext x
    simp only [Function.comp_apply, Flash.wave, map_sub, map_smul]
    rfl
  rw [← Function.comp_apply (f := mat), e, tone_hess]
  rfl

lemma riem_pol (k a b : V 4) (c s : ℝ) :
    Coord.riem2 (hess k (pol a b c s)) = spin k a b c s := by
  funext i j p q
  simp [Coord.riem2_apply, hess, pol, Matrix.vecMulVec_apply, spin, box, wedge]
  tensor_ring!

/-- Identification of the curvature symbol. -/
lemma lamp_curvature {n : V 3} (hn : rad n = 1) (a b : V 4) (s : ℝ) (z : V 4) :
    Coord.riem2 (Coord.jet2 (mat ∘ (lamp n a b s).wave) z).2 =
    spin (cov n) a b (cos (cov n ⬝ᵥ z)) (s * sin (cov n ⬝ᵥ z)) := by
  rw [flash_hess, mat_lamp hn, show (lamp n a b s).ξ = n from rfl, hn, riem_pol]
  change spin (cov n) _ _ _ _ = _
  simp only [spin, wedge_axial]

lemma wave_cd (c : Flash) : ContDiff ℝ 2 c.wave := by
  unfold Flash.wave dotProduct
  fun_prop

/-- Riemann symbol for a pair of flashes. -/
def form (c d : Flash) (z : V 4) : T4 4 :=
  Coord.riem2 (Coord.jet2 (mat ∘ (c.wave + d.wave)) z).2

lemma lamp_form {n n' : V 3} (hn : rad n = 1) (hn' : rad n' = 1) (a b z : V 4) :
    form (lamp n a b 1) (lamp n' a b (-1)) z = field (cov n) (cov n') a b z := by
  have e (c d : Flash) : mat ∘ (c.wave + d.wave) = mat ∘ c.wave + mat ∘ d.wave :=
    funext fun _ => map_add mat _ _
  have h (c : Flash) : ContDiffAt ℝ 2 (mat ∘ c.wave) z :=
    (mat.contDiff.comp (wave_cd c)).contDiffAt
  rw [form, e, Coord.jet2_add (h _) (h _), Prod.snd_add, map_add, lamp_curvature hn,
    lamp_curvature hn', one_mul, neg_one_mul, field]

/-- In every frame the curvature pair travels around a circle along each nonzero
null direction. The sign of the rotation is irrelevant. -/
structure Shines (c d : Flash) : Prop where
  left : c.Good
  right : d.Good
  orbit {Z : V 4} {A : Mat 4 4} : bil η Z Z ≤ 0 → Z ≠ 0 → A.det ≠ 0 →
    ∃ P > 0, ∃ ω ≠ 0, ∀ t,
      pair (pull η A) (pull4 (form c d (t • Z)) A) = circle P ω t

theorem exists_shines {U : Set (V 3)} (hu : IsOpen U) (hne : ∃ n ∈ U, rad n = 1) :
    ∃ c d : Flash, dir c.ξ ∈ U ∧ dir d.ξ ∈ U ∧ Shines c d := by
  obtain ⟨n, h, hn⟩ := hne
  obtain ⟨n', h', hn', hm⟩ := second hn (hu.mem_nhds h)
  obtain ⟨_, _, hs⟩ := initial hn
  obtain ⟨a, b, hk, hq⟩ := hs.common (null hn') hm.ne
  refine ⟨lamp n a b 1, lamp n' a b (-1), by rwa [lamp_dir hn], by rwa [lamp_dir hn'],
    hk.good hn _, hq.good hn' _, ?_⟩
  intro Z A hc hz hA
  simp only [lamp_form hn hn']
  exact winds hk hq (by rw [det_eta]; norm_num) hm.ne ((hk.nonvanish hq hm).dot_ne hc hz) hA

end Circular
end

section
namespace WindTest
open SmoothBranching.Extensions

open Cal Cyl Ultra _root_.Set Real _root_.Filter Coord
open Circular (circle pair form Shines)
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## The station metric and red path -/

def signal (s : Shell) (t : ℝ) : ℂ :=
  let y := s.redPoint t
  pair (s.contractingI y) (riemann s.contractingI y)

section Header
open scoped Ultra.UPar

lemma physical (s : Shell) :
    s.contractingI = pullback ofI (met s.g) := by
  funext y
  simpa [Shell.contractingI, contracting, stamp, scaleLog, Shell.i, gi]
    using exp_back .i s.g y

variable [SiteCore] {φ : Farm} {s : Shell} (hs : Header φ 0.197 s)
include hs

lemma shell_cd {x : V 4} (hx : x ∈ X) : ContDiffAt ℝ 2 s.g x := by
  have ht := hs.farm.turf.tower
  exact (hs.isCd.contDiffAt hx).of_le (by exact_mod_cast show 2 ≤ φ.j from by upar at ht)

lemma shell_metric {x : V 4} (hx : x ∈ X) : IsMetricAt 2 (met s.g) x where
  contDiffAt := EAlg.mat.contDiff.contDiffAt.comp x (shell_cd hs hx)
  eventually_isSymm := Eventually.of_forall fun _ => EAlg.isSymm_mat _
  det_ne := (hs.base.good x hx).det_ne

lemma station_metric (y : V 4) : IsMetricAt 2 s.contractingI y := by
  rw [physical]
  exact (shell_metric hs (ofI_ne y)).pullback
    (contDiff_ofI.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top (a := 3)))) (jac_place_det .i _)

variable [HeaderFace]

lemma red_velocity (t : ℝ) : ∃ v, HasDerivAt s.redPoint v t ∧ v ≠ 0 ∧
    bil (s.contractingI (s.redPoint t)) v v = 0 := by
  have h := hs.lives_red 0 t
  have e (u) : s.redPoint u = tx u (Bichar.ray s.i 0 (s.red 0) u).1 := by
    conv_lhs => rw [Shell.redPoint, ← hs.pRay_red 0 u]
    rfl
  rw [funext e]
  refine ⟨_, h.base_deriv, ?_, ?_⟩
  · intro hv
    exact one_ne_zero (α := ℝ) (congrFun hv 0)
  · rw [Shell.contractingI, contracting, smul_bil,
      Bichar.tang_null h.finish.1.sliced h.finish.2, mul_zero]

lemma signal_continuous : Continuous (signal s) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨_, hd, -⟩ := red_velocity hs t
  have hg := station_metric hs (s.redPoint t)
  exact Curvature.tends_complex (hg.K_continuousAt.comp hd.continuousAt)
    (hg.P_continuousAt.comp hd.continuousAt)

end Header

/-! ## Pulling camera curvature back to station

Camera scale m is bigger than the focus scale by inverse square root of
the amplitude. This makes camera curvature order one.
-/

def aim (m : ℝ) (v : Vertex) (x : V 4) : V 4 := v.x + m • (v.E *ᵥ x)

def cam (m : ℝ) (v : Vertex) (g : Fabric) (x : V 4) : Mat 4 4 :=
  pull (met g (aim m v x)) v.E

def transition (v : Vertex) (y : V 4) : Mat 4 4 := v.E⁻¹ * jacmat ofI y

lemma E_transition {v : Vertex} (hv : v.E.det ≠ 0) (y : V 4) :
    v.E * transition v y = jacmat ofI y := by
  rw [transition, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv), one_mul]

lemma jac_aim (m : ℝ) (v : Vertex) (x : V 4) :
    jacmat (aim m v) x = m • v.E := by
  let L := (Matrix.toLin' (m • v.E)).toContinuousLinearMap
  have h : aim m v = fun w => v.x + L w := by
    funext w; change _ = v.x + (m • v.E) *ᵥ w
    rw [Matrix.smul_mulVec, aim]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec, h, fderiv_const_add, L.fderiv]
  rfl

lemma pull_cam (m : ℝ) (v : Vertex) (g : Fabric) :
    pullback (aim m v) (met g) = (m ^ 2) • cam m v g := by
  funext x
  rw [pullback, jac_aim, pull_smul]
  rfl

lemma pull4_scale (r : T4 4) (A : Mat 4 4) (c : ℝ) :
    pull4 r (c • A) = (c ^ 4) • pull4 r A := by
  funext i j k l
  simp only [pull4, eval4, Matrix.col_apply, Matrix.smul_apply, Pi.smul_apply]
  tensor_ring!

lemma pull4_weight (r : T4 4) (A : Mat 4 4) (c : ℝ) :
    pull4 (c • r) A = c • pull4 r A := by
  funext i j k l
  simp only [pull4, eval4, Pi.smul_apply]
  tensor_ring!

lemma riemann_cam [CurvatureAPI] {m : ℝ} (hm : m ≠ 0)
    {v : Vertex} (hv : v.E.det ≠ 0) {g : Fabric} {x : V 4}
    (hg : IsMetricAt 2 (met g) (aim m v x)) :
    IsMetricAt 2 (cam m v g) x ∧
    riemann (cam m v g) x = (m ^ 2) • pull4 (riemann (met g) (aim m v x)) v.E := by
  have ha : ContDiffAt ℝ 3 (aim m v) x :=
    contDiffAt_const.add
      (contDiffAt_const.fun_smul (contDiffAt_const.matrix_mulVec contDiffAt_id))
  have hn : (jacmat (aim m v) x).det ≠ 0 := by
    rw [jac_aim, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hm) hv
  have h2 := pow_ne_zero 2 hm
  constructor
  · have h := (hg.pullback ha hn).smul (inv_ne_zero h2)
    rwa [pull_cam, inv_smul_smul₀ h2] at h
  · apply smul_right_injective _ h2
    have h := hg.riemann_pullback ha hn
    rw [pull_cam, riemann_smul h2, Pi.smul_apply, jac_aim, pull4_scale] at h
    dsimp only
    rw [h, smul_smul, ← pow_add]

lemma physical_eq {m : ℝ} {v : Vertex} (hv : v.E.det ≠ 0)
    {s : Shell} {x y : V 4} (e : aim m v x = ofI y) :
    s.contractingI y = pull (cam m v s.g x) (transition v y) := by
  rw [physical, pullback, cam, e, ← pull_mul, E_transition hv]

/-- Scale camera curvature back into the station pair.
Curvature naturality twice starting with Cartesian components. -/
lemma bridge [CurvatureAPI] [SiteCore] {φ : Farm} {s : Shell}
    (hs : Header φ 0.197 s) {m : ℝ} (hm : m ≠ 0) {v : Vertex} (hv : v.E.det ≠ 0)
    {x : V 4} {t : ℝ} (e : aim m v x = ofI (s.redPoint t)) :
    IsMetricAt 2 (cam m v s.g) x ∧
    (m ^ 2)^2 • signal s t =
      pair (pull (cam m v s.g x) (transition v (s.redPoint t)))
        (pull4 (riemann (cam m v s.g) x) (transition v (s.redPoint t))) := by
  have hg := shell_metric hs (ofI_ne (s.redPoint t))
  obtain ⟨h, hr⟩ := riemann_cam hm hv (e.symm ▸ hg)
  refine ⟨h, ?_⟩
  simp only [signal]
  rw [← physical_eq hv e, hr, pull4_weight, ← pull4_mul, E_transition hv, e, physical,
    hg.riemann_pullback _ (jac_place_det .i _), Circular.pair_smul]
  exact contDiff_ofI.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top (a := 3)))

/-! ## Ultralimits -/

variable [SiteCore] {φ : Farm} {c d : Flash} {s₀ : Shell} {s T : Hy Shell}
  {v₀ : Vertex} {v : Hy Vertex} {b r L : Hy ℝ}
  (h : WindTest c d φ s₀ s T v₀ v b r L)
include h

lemma small : Near (𝓝 (0 : ℝ)) r := h.shrink.of_within
lemma positive : Ev (0 < (r : ℝ)) := h.shrink.mem_of_within
lemma punctured : Near (𝓝[≠] (0 : ℝ)) r := h.shrink.mono (nhdsGT_le_nhdsNE _)

lemma vertex_x : Near (𝓝 v₀.x) v.x := h.near.map_nhds Vertex.continuous_x.continuousAt
lemma vertex_E : Near (𝓝 v₀.E) v.E := h.near.map_nhds Vertex.continuous_E.continuousAt
lemma vertex_L : Near (𝓝 v₀.L) v.L := h.near.map_nhds Vertex.continuous_L.continuousAt

lemma inv : v₀.E.det ≠ 0 := by
  have e := congrArg Matrix.det h.frame.pull
  rw [det_pull, det_eta] at e
  intro he; rw [he] at e; norm_num at e

lemma nonsing : Ev (v.E.det ≠ 0) :=
  (h.vertex_E.map_nhds continuous_id.matrix_det.continuousAt).ev_ne (.const 0) h.inv

lemma curve0 : TendsCAt 1 uf (fun i => (@s i).redPoint) s₀.redPoint 0 :=
  (tendsCAt_id.prodMk (h.curve _ (mem_univ (0 : ℝ))).fst).post
    (contDiffAt_fst.tx contDiffAt_snd)

lemma point_error (t : Hy ℝ) :
    Near (𝓝 (0 : V 4)) (r⁻¹ • (T.redPoint t - s.redPoint t)) := by
  have h' := (h.red t).fst.map_nhds ((continuous_const (y := (0 : ℝ))).tx continuous_id).continuousAt
  simpa [Shell.redPoint, ← tx_sub, ← tx_smul] using h'

lemma red_slope {u₀ : ℝ} {u : Hy ℝ} (hu : Near (𝓝 u₀) u)
    {Y : V 4} (hy : HasDerivAt s₀.redPoint Y 0) :
    Near (𝓝 (u₀ • Y)) (r⁻¹ • (T.redPoint (r*u) - s.redPoint 0)) := by
  have hc : Near (𝓝 (u₀ • Y)) (r⁻¹ • (s.redPoint (r*u) - s.redPoint 0)) := by
    have hg := h.curve0.tendsto_slope tendsto_const_nhds hu.tendsto h.punctured.tendsto
    rw [hy.hasFDerivAt.fderiv] at hg
    simp only [zero_add] at hg
    exact hg
  simpa only [← smul_add, sub_add_sub_cancel, zero_add] using (h.point_error (r*u)).add hc

/-- Final red at time ru lies, on focus scale, at coordinate u on
the limiting tangent line to the base red (Cartesian coordinates). -/
lemma physical_slope {u₀ : ℝ} {u : Hy ℝ} (hu : Near (𝓝 u₀) u)
    {Y : V 4} (hy : HasDerivAt s₀.redPoint Y 0) :
    Near (𝓝 (s₀.redPoint 0)) (T.redPoint (r*u)) ∧
    Near (𝓝 (u₀ • (jacmat ofI (s₀.redPoint 0) *ᵥ Y)))
      (r⁻¹ • (ofI (T.redPoint (r*u)) - v.x)) := by
  let p : Hy (V 4) := s.redPoint 0
  let q : Hy (V 4) := T.redPoint (r*u)
  let a : Hy (V 4) := r⁻¹ • (q-p)
  have hp : Near (𝓝 (s₀.redPoint 0)) p := h.curve0.near (.const _)
  have ha : Near (𝓝 (u₀ • Y)) a := h.red_slope hu hy
  have he : Ev (p + r • a = (q : V 4)) := by
    filter_upwards [h.positive] with _ hr
    rw [show (a : V 4) = r⁻¹ • (q-p) from rfl, smul_inv_smul₀ hr.ne', add_sub_cancel]
  refine ⟨?_, ?_⟩
  · simpa only [zero_smul, add_zero] using (hp.add (h.small.smul ha)).congr he
  · have hg : TendsCAt 1 uf (fun _ => ofI) ofI (s₀.redPoint 0) :=
      (contDiff_ofI.contDiffAt.of_le (by simp)).tendsCAt
    have hs := hg.tendsto_slope hp.tendsto ha.tendsto h.punctured.tendsto
    rw [map_smul, ← jacmat_mulVec] at hs
    refine hs.congr' ?_
    filter_upwards [he, h.centered] with _ he hc
    rw [he, hc]

/-! Camera/focus scales and point matching -/

section
omit h [SiteCore]

def ε (r : ℝ) : ℝ := r ^ (0.734 : ℝ)

def scale (r : ℝ) (v : Vertex) : ℝ := v.L * r ^ (0.266 : ℝ)

lemma ε_pos {r : ℝ} (hr : 0 < r) : 0 < ε r := by unfold ε; positivity

lemma ε_sq {r : ℝ} (hr : 0 < r) : ε r ^ 2 = r ^ (1.468 : ℝ) := by
  rw [sq, ε, ← rpow_add hr]; norm_num

lemma scale_ε {r : ℝ} (hr : 0 < r) (v : Vertex) : scale r v * ε r = v.L * r := by
  rw [scale, ε, mul_assoc, ← rpow_add hr]; norm_num

lemma aim_ε {r : ℝ} (hr : 0 < r) (v : Vertex) (z : V 4) :
    aim (scale r v) v (ε r • z) = aim (v.L*r) v z := by
  rw [aim, Matrix.mulVec_smul, smul_smul, scale_ε hr, aim]

end

lemma ε_small : Near (𝓝 0) (ε r) := by
  have hc : ContinuousAt ε 0 := continuousAt_id.rpow_const (Or.inr (by norm_num))
  simpa [ε, zero_rpow (show (0.734 : ℝ) ≠ 0 by norm_num)] using h.small.map_nhds hc

lemma scale_small : Near (𝓝 0) (scale r v) := by
  have hc : ContinuousAt (fun x : ℝ => x ^ (0.266 : ℝ)) 0 :=
    continuousAt_id.rpow_const (Or.inr (by norm_num))
  simpa [scale, zero_rpow (show (0.266 : ℝ) ≠ 0 by norm_num)] using
    h.vertex_L.mul (h.small.map_nhds hc)

lemma length : Ev (0 < v.L) := h.vertex_L.ev_pos h.frame.pos

lemma scale_pos : Ev (0 < scale r v) := by
  filter_upwards [h.length, h.positive] with _ hl hr
  unfold scale; positivity

/-- In camera coordinates the final readout point lies at εz,
with z (focus coordinates) approaching that same line in frame. -/
lemma spot {u₀ : ℝ} {u : Hy ℝ} (hu : Near (𝓝 u₀) u)
    {Y : V 4} (hy : HasDerivAt s₀.redPoint Y 0) :
    Near (𝓝 (s₀.redPoint 0)) (T.redPoint (r*u)) ∧
    ∃ z : Hy (V 4), Near (𝓝 (u₀ • (v₀.L⁻¹ • (transition v₀ (s₀.redPoint 0) *ᵥ Y)))) z ∧
      Ev (aim (scale r v) v (ε r • z) = ofI (T.redPoint (r*u))) := by
  obtain ⟨hp, hs⟩ := h.physical_slope hu hy
  refine ⟨hp, v.L⁻¹ • (v.E⁻¹ *ᵥ (r⁻¹ • (ofI (T.redPoint (r*u)) - v.x))), ?_, ?_⟩
  · rw [transition, smul_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul v₀.E⁻¹]
    exact (h.vertex_L.inv h.frame.pos.ne').smul
      ((h.vertex_E.tendsto.matrix_inv h.inv).matrix_mulVec hs.tendsto)
  · filter_upwards [h.length, h.positive, h.nonsing] with _ hl hr hv
    rw [aim_ε hr, aim, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv), Matrix.one_mulVec,
      mul_comm, mul_smul, smul_inv_smul₀ hl.ne', smul_inv_smul₀ hr.ne', add_sub_cancel]

lemma station_zero :
    s₀.contractingI (s₀.redPoint 0) = pull (eta 4) (transition v₀ (s₀.redPoint 0)) := by
  rw [physical, pullback, ← h.frame.pull, ← pull_mul, E_transition h.inv, h.center]

lemma det_transition : (transition v₀ (s₀.redPoint 0)).det ≠ 0 := by
  have hn := (station_metric h.base (s₀.redPoint 0)).det_ne
  rw [h.station_zero, det_pull] at hn
  intro e; rw [e] at hn; simp at hn

/-! ## Focus reading -/

abbrev tends2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Hy (V 4 → F)) (f₀ : V 4 → F) (a : V 4) := TendsCAt 2 uf (@f) f₀ a

lemma aim_limit {m : Hy ℝ} (hm : Near (𝓝 0) m) (a : V 4) :
    tends2 (aim m v) (fun _ => v₀.x) a := by
  have hl : tends2 (fun y => v.E *ᵥ y) (fun y => v₀.E *ᵥ y) a :=
    ((tendsCAt_const h.vertex_E.tendsto).prodMk tendsCAt_id).post
      (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  simpa only [zero_smul, add_zero] using!
    (tendsCAt_const h.vertex_x.tendsto).add ((tendsCAt_const hm.tendsto).smul hl)

lemma background :
    tends2 (cam (scale r v) v s.g) (fun _ => eta 4) 0 := by
  rw [← h.frame.pull]
  have hc := ((h.aim_limit h.scale_small 0).andThen (h.tends _ h.frame.mem)).post
    EAlg.mat.contDiff.contDiffAt
  exact (hc.prodMk (tendsCAt_const h.vertex_E.tendsto)).post (contDiffAt_fst.pull contDiffAt_snd)

/-- Perturbation in focus coordinates, divided by amplitude. -/
def delta (r : ℝ) (v : Vertex) (s T : Shell) : Fabric :=
  (ε r ^ 2)⁻¹ • Optic.inFrame r v (T.g - s.g)

lemma delta_cd {z₀ : V 4} {z : Hy (V 4)} (hz : Near (𝓝 z₀) z) :
    Ev (ContDiffAt ℝ 2 (delta r v s T) z) := by
  have hm : Near (𝓝 0) (v.L*r) := by simpa using h.vertex_L.mul h.small
  have ha := h.aim_limit hm z₀
  have hx := ha.near hz
  filter_upwards [ha.ev_contDiffAt hz (by decide), hx.ev_ne (.const _) h.frame.mem,
    (h.tends _ h.frame.mem).ev_contDiffAt hx (by decide), h.goal] with _ ha hx hs hT
  exact ((contDiffAt_const (c := Pulse.action v.E)).matrix_mulVec
    (((shell_cd hT hx).sub hs).comp _ ha)).const_smul ((ε r ^ 2)⁻¹)

lemma read_small {z₀ : V 4} {z : Hy (V 4)} (hz : Near (𝓝 z₀) z) :
    Ev (jnorm 2 (delta r v s T - (c.wave + d.wave)) z ≤ b) := by
  obtain ⟨C, -, hzC⟩ := hz.bounded
  filter_upwards [hzC, h.window.mem (eventually_ge_atTop C), h.read, h.positive, h.delta_cd hz]
    with _ hz hC he hr hd
  specialize he z (hz.le.trans hC)
  have hp : 0 < ε r ^ 2 := sq_pos_of_pos (ε_pos hr)
  apply le_of_mul_le_mul_left _ hp
  have hh := jnorm_const_smul (ε r ^ 2) (k := 2)
    (f := delta r v s T - (c.wave + d.wave))
    (hd.sub ((Circular.wave_cd c).add (Circular.wave_cd d)).contDiffAt)
  rw [Real.norm_of_nonneg hp.le] at hh
  rw [← hh, smul_sub, delta, smul_inv_smul₀ hp.ne', mul_comm _ b, ε_sq hr]
  exact he

lemma delta_limit (a : V 4) : tends2 (delta r v s T) (c.wave + d.wave) a := by
  refine TendsCAt.of_tendsto_jnorm_sub (k := 2)
    (((Circular.wave_cd c).add (Circular.wave_cd d)).contDiffAt) ?_ ?_
  · exact (eventually_prod_near (l := 𝓝 a)
      (fun z => ContDiffAt ℝ 2 (delta r v s T) z)).mpr fun _ hz => h.delta_cd hz
  · exact (tendsto_prod_near (l := 𝓝 a)
      (jnorm 2 (delta r v s T - (c.wave + d.wave))) (𝓝 0)).mpr fun z hz =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.accuracy
        (Eventually.of_forall fun _ => jnorm_nonneg ..) (h.read_small hz)

section
omit h [SiteCore]

/-! ## Camera jets

Camera metric is background plus focused perturbation zoomed back with the
scale ratio ε. At a matching point only the second derivative of the latter
survives. -/

abbrev Metric := V 4 → Mat 4 4

def packet (t : ℝ) (g : Metric) : Metric := t^2 • fun y => g (t⁻¹ • y)

lemma decompose {r : ℝ} (hr : 0 < r) (v : Vertex) (s T : Shell) :
    cam (scale r v) v T.g =
      cam (scale r v) v s.g + packet (ε r) (met (delta r v s T)) := by
  funext y
  have hp := (ε_pos hr).ne'
  simp only [Pi.add_apply, packet, Pi.smul_apply, met, delta, map_smul,
    smul_inv_smul₀ (pow_ne_zero 2 hp), Optic.inFrame]
  rw [Pulse.mat_action, Pi.sub_apply, map_sub, sub_pull]
  change _ = cam (scale r v) v s.g y + (cam (v.L*r) v T.g ((ε r)⁻¹ • y) -
    cam (v.L*r) v s.g ((ε r)⁻¹ • y))
  simp only [cam, ← aim_ε hr, smul_inv_smul₀ hp, add_sub_cancel]

lemma pd_dilate (t : ℝ) (g : Metric) (i : Fin 4) :
    pd i (fun y => g (t • y)) = t • fun y => pd i g (t • y) := by
  funext y; rw [pd, fderiv_comp_smul]; rfl

def resize (t : ℝ) (w : G2 4) : G2 4 :=
  ((t ^ 2 • w.1.1, t • w.1.2), w.2)

lemma jet_packet {t : ℝ} (ht : t ≠ 0) (g : Metric) (x : V 4) :
    jet2 (packet t g) (t • x) = resize t (jet2 g x) := by
  rw [packet, jet2_smul, resize]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [jet2, inv_smul_smul₀ ht]
  · funext i
    change t ^ 2 • pd i (fun y => g (t⁻¹ • y)) _ = t • pd i g x
    rw [pd_dilate, Pi.smul_apply, inv_smul_smul₀ ht, sq, mul_smul, smul_inv_smul₀ ht]
  · funext i j
    change t ^ 2 • pd i (pd j (fun y => g (t⁻¹ • y))) _ = pd i (pd j g) x
    rw [pd_dilate, pd_const_smul, pd_dilate, Pi.smul_apply, inv_smul_smul₀ ht, sq, mul_smul,
      smul_inv_smul₀ ht, smul_inv_smul₀ ht]

lemma packet_cd {t : ℝ} (ht : t ≠ 0) {g : Metric} {x : V 4}
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (packet t g) (t • x) :=
  ((show ContDiffAt ℝ 2 g (t⁻¹ • (t • x)) from (inv_smul_smul₀ ht x).symm ▸ hg).comp _
    (contDiffAt_id.const_smul t⁻¹)).const_smul (t ^ 2)

lemma near_jet {x : Hy (V 4)} {x₀ : V 4} {g : Hy Metric} {g₀ : Metric}
    (hx : Near (𝓝 x₀) x) (hg : tends2 g g₀ x₀) :
    Near (𝓝 (jet2 g₀ x₀)) (jet2 g x) := by
  have h1 (i : Fin 4) : TendsCAt 1 uf (fun j => pd i (@g j)) (pd i g₀) x₀ :=
    (hg.fderiv_right le_rfl).clm_apply (tendsCAt_const tendsto_const_nhds)
  unfold jet2
  refine ((hg.near hx).prodMk (near_pi.mpr fun i => (h1 i).near hx)).prodMk
    (near_pi.mpr fun i => near_pi.mpr fun j => ?_)
  exact (((h1 j).fderiv_right (m := 0) le_rfl).near hx).clm_apply (.const _)

lemma resize_near {t : Hy ℝ} {w : Hy (G2 4)} {w₀ : G2 4}
    (ht : Near (𝓝 (0 : ℝ)) t) (hw : Near (𝓝 w₀) w) :
    Near (𝓝 ((0, 0), w₀.2)) (resize t w) := by
  simpa [resize] using
    ((((ht.pow 2).smul hw.fst.fst).prodMk (ht.smul hw.fst.snd)).prodMk hw.snd)

lemma jet_const (a : Mat 4 4) (z : V 4) : jet2 (fun _ => a) z = ((a, 0), 0) := by
  have h (a : Mat 4 4) (i : Fin 4) : pd i (fun _ => a) = fun _ => 0 := funext fun _ => pd_const _
  simp only [jet2, h]
  rfl

end

/-- Survival of the focus Hessian at that camera scale. -/
lemma camera_jet {z : Hy (V 4)} {z₀ : V 4} (hz : Near (𝓝 z₀) z) :
    Near (𝓝 ((eta 4, 0), (jet2 (met (c.wave + d.wave)) z₀).2))
      (jet2 (cam (scale r v) v T.g) (ε r • z)) := by
  have hz' : Near (𝓝 0) (ε r • z) := by simpa using h.ε_small.smul hz
  have hb := near_jet hz' h.background
  rw [jet_const] at hb
  have hd : tends2 (met (delta r v s T)) (met (c.wave + d.wave)) z₀ :=
    (h.delta_limit z₀).post EAlg.mat.contDiff.contDiffAt
  have hsum := hb.add (resize_near h.ε_small (near_jet hz hd))
  simp only [Prod.mk_add_mk, add_zero, zero_add] at hsum
  refine hsum.congr ?_
  filter_upwards [h.positive, h.background.ev_contDiffAt hz' (by decide),
    hd.ev_contDiffAt hz (by decide)] with _ hr hb hd
  have he := (ε_pos hr).ne'
  rw [decompose hr v s T, jet2_add hb (packet_cd he hd), jet_packet he]

/-! ## Camera to station limit -/

section
omit h [SiteCore]

lemma near_pull4 {R : Hy (T4 4)} {A : Hy (Mat 4 4)} {R₀ : T4 4} {A₀ : Mat 4 4}
    (hr : Near (𝓝 R₀) R) (ha : Near (𝓝 A₀) A) :
    Near (𝓝 (pull4 R₀ A₀)) (pull4 R A) := by
  have hc : Continuous (fun w : T4 4 × Mat 4 4 => pull4 w.1 w.2) := by
    unfold pull4 eval4; simp only [Matrix.col_apply]
    fun_prop
  exact (hr.prodMk ha).map_nhds hc.continuousAt

lemma near_riem {w : Hy (G2 4)} {g : Mat 4 4} {H : DDG 4}
    (hw : Near (𝓝 ((g, 0), H)) w) (hg : g.det ≠ 0) :
    Near (𝓝 (riem2 H)) (riemExpr w) := by
  have hi : Near (𝓝 g⁻¹) w.1.1⁻¹ := hw.fst.fst.tendsto.matrix_inv hg
  have hc : Near (𝓝 (christL g⁻¹ 0)) (christExpr w) :=
    (hi.map_nhds (@christL 4).continuous.continuousAt).clm_apply hw.fst.snd
  have hb := (hc.map_nhds (@riemPair 4).continuous.continuousAt).clm_apply hw.fst.snd
  simpa only [map_zero, add_zero] using!
    (hw.snd.map_nhds (@riem2 4).continuous.continuousAt).add hb

lemma near_pair {g : Hy (Mat 4 4)} {R : Hy (T4 4)} {g₀ : Mat 4 4} {R₀ : T4 4}
    (hn : g₀.det ≠ 0) (hg : Near (𝓝 g₀) g) (hr : Near (𝓝 R₀) R) :
    Near (𝓝 (pair g₀ R₀)) (pair g R) :=
  Curvature.tends_complex (Curvature.tends_k hn hg hr) (Curvature.tends_p hn hg hr)

end

lemma transition_limit {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 (transition v₀ y₀)) (transition v y) :=
  (h.vertex_E.tendsto.matrix_inv h.inv).mul
    (hy.map_nhds (contDiff_ofI.contDiffAt.jacmat (r := 0) (by simp)).continuousAt)

def scan (s : Shell) (r : ℝ) (v : Vertex) (u : ℝ) : ℂ :=
  (scale r v ^ 2)^2 • signal s (r*u)

/-- Camera curvature symbol determines the limit of the scaled station pair. -/
lemma stable_scan [CurvatureAPI] {u : Hy ℝ} {z : Hy (V 4)} {z₀ : V 4}
    (hp : Near (𝓝 (s₀.redPoint 0)) (T.redPoint (r*u))) (hz : Near (𝓝 z₀) z)
    (he : Ev (aim (scale r v) v (ε r • z) = ofI (T.redPoint (r*u)))) :
    Near (𝓝 (pair
      (pull (eta 4) (transition v₀ (s₀.redPoint 0)))
      (pull4 (form c d z₀) (transition v₀ (s₀.redPoint 0))))) (scan T r v u) := by
  have ha := h.transition_limit hp
  have hj := h.camera_jet hz
  have hn : (pull (eta 4) (transition v₀ (s₀.redPoint 0))).det ≠ 0 := by
    rw [← h.station_zero]
    exact (station_metric h.base _).det_ne
  have hr := near_riem hj (lorentz_eta _).det_ne
  refine (near_pair hn (hj.fst.fst.tendsto.pull ha.tendsto) (near_pull4 hr ha)).congr ?_
  filter_upwards [he, h.goal, h.scale_pos, h.nonsing] with _ he hT hm hv
  obtain ⟨hg, eq⟩ := bridge hT hm.ne' hv he
  rw [scan, eq, hg.riemann_eq_expr]
  rfl

lemma scan_circle [CurvatureAPI] [HeaderFace] (hs : Shines c d) :
    ∃ P > 0, ∃ ω ≠ 0, ∀ u₀ (u : Hy ℝ), Near (𝓝 u₀) u →
      Near (𝓝 (circle P ω u₀)) (scan T r v u) := by
  obtain ⟨Y, hy, hne, hnull⟩ := red_velocity h.base 0
  let A := transition v₀ (s₀.redPoint 0)
  let Z := v₀.L⁻¹ • (A *ᵥ Y)
  have hn : bil (eta 4) Z Z ≤ 0 := by
    rw [h.station_zero, bil_pull] at hnull
    unfold Z A
    rw [bil_smul_left, bil_smul_right, hnull, mul_zero, mul_zero]
  have hz : Z ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero h.frame.pos.ne') ?_
    intro he
    have ha : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_transition)
    exact hne (by rw [← Matrix.one_mulVec Y, ← ha, ← Matrix.mulVec_mulVec,
      he, Matrix.mulVec_zero])
  obtain ⟨P, hp, ω, hw, ht⟩ := hs.orbit hn hz h.det_transition
  refine ⟨P, hp, ω, hw, fun u₀ u hu => ?_⟩
  rw [← ht u₀]
  obtain ⟨hy, z, hz, he⟩ := h.spot hu hy
  exact h.stable_scan hy hz he

/-! ## Passing the strict turns test -/

open Emitter

section
omit h [SiteCore]

lemma circle_turns {P ω : ℝ} (hp : 0 < P) (hw : ω ≠ 0) :
    ∃ t, Turns (circle P ω) 0 t := by
  have e : circle P ω = fun t => P • Complex.exp (↑(ω*t) * Complex.I) := by
    funext t
    apply Complex.ext <;>
      simp [circle, Complex.real_smul, Complex.exp_mul_I, -Complex.ofReal_mul] <;> exact .inl rfl
  rw [e]
  refine ⟨3 * π / |ω|, by positivity, fun t _ => ?_, fun t _ => ?_,
    fun t => ω*t, by fun_prop, fun t _ => ?_, ?_⟩
  · fun_prop
  · exact smul_ne_zero hp.ne' (Complex.exp_ne_zero _)
  · rw [phase_smul hp, phase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
  · dsimp only
    rw [mul_zero, sub_zero, abs_mul, abs_of_pos (show 0 < 3 * π / |ω| by positivity),
      mul_div_cancel₀ _ (abs_ne_zero.mpr hw)]
    linarith [pi_pos]

lemma unscale {f : ℝ → ℂ} (hf : Continuous f) {r c a : ℝ} (hr : 0 < r) (hc : 0 < c)
    (ht : Turns (fun u => c • f (r*u)) 0 a) :
    Turns f 0 (r*a) := by
  obtain ⟨ha, -, hn, θ, hθ, hp, hw⟩ := ht
  let φ (x : ℝ) := x / r
  have hφ : MapsTo φ (Icc 0 (r*a)) (Icc 0 a) := fun x h =>
    ⟨div_nonneg h.1 hr.le, (div_le_iff₀' hr).mpr h.2⟩
  have e (x : ℝ) : r * φ x = x := mul_div_cancel₀ _ hr.ne'
  refine ⟨mul_pos hr ha, fun _ _ => hf.continuousAt, ?_, θ ∘ φ, hθ.comp ?_ hφ, ?_, ?_⟩
  · rintro x hx he
    apply hn _ (hφ hx)
    dsimp only
    rw [e, he, smul_zero]
  · exact (continuous_id.div_const r).continuousOn
  · intro x hx
    rw [Function.comp_apply, ← hp _ (hφ hx), phase_smul hc, e]
  · simpa [φ, mul_div_cancel_left₀ _ hr.ne'] using hw

end

lemma winds [HeaderFace] [CurvatureAPI] (hs : Shines c d) : Ev T.Winds := by
  obtain ⟨P, hp, ω, hw, ht⟩ := h.scan_circle hs
  obtain ⟨a, ha⟩ := circle_turns hp hw
  let F : Hy (ℝ → ℂ) := scan T r v
  have hcont : Ev (∀ u ∈ Icc 0 a, ContinuousAt F u) := by
    filter_upwards [h.goal] with _ hT u _
    exact (continuous_const.smul
      ((signal_continuous hT).comp (continuous_const.mul continuous_id))).continuousAt
  obtain ⟨_, -, he⟩ := ha.stable (F := @F)
    (fun u _ => (tendsto_prod_near F _).mpr (ht u)) hcont
  have hlog : 0 < log 2 := by positivity
  have hn : Near (𝓝 0) (r*a) := by simpa using h.small.mul (.const a)
  filter_upwards [he, h.goal, h.positive, h.scale_pos, hn.mem (ge_mem_nhds hlog)]
    with _ he hT hr hm ht
  have hp₁ : 1 ≤ ((T.p : ℤ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hT.p_pos
  have hP : r*a ≤ T.P := le_trans ht (le_mul_of_one_le_left hlog.le hp₁)
  refine ⟨0, r*a, Icc_subset_Icc_right hP, ?_⟩
  exact unscale (signal_continuous hT) hr (sq_pos_of_pos (sq_pos_of_pos hm)) he.2

end WindTest
end

public section

/-- Curvature reading implies the winding test for a suitable pair of flashes. -/
theorem windAPI [CurvatureAPI] : WindAPI where
  radiant _ hu hne := by
    obtain ⟨c, d, hc, hd, hs⟩ := Circular.exists_shines hu hne
    exact ⟨c, d, hc, hd, hs.left, hs.right, fun h => h.winds hs⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Build.windAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build
