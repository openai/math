module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilMantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Schwarzschild comparison for the pencil

The reflecting proof (ADS ggeo and gend). Elementary algebra and
geometry leading to the metric comparison on the pencil lane. The
compactified metric can be compared with `shield`, a Schwarzschild
algebraic model written in the compact coordinates. As a first
application we get nondegeneracy (`Mantle`).
The comparison is then used for studying the roots of the null
condition, including a high-precision estimate for the Hamiltonian
on the far region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith

open ZoomCalc AxK Wave Screen Screen.Pulse
open scoped Matrix FastAdd

section
variable [Zoom]

lemma matrix_ktx_ext {M N : KMat 4 4}
    (h : ∀ t x, M *ᵥ ktx t x = N *ᵥ ktx t x) : M = N :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [← ktx_ksp (Pi.single i _)]
    exact h ..

lemma dt_eq : dt = ktx 1 0 := by funext i; fin_cases i <;> rfl

lemma square_action (v x : KV 4) : KerrK.square v *ᵥ x = (v ⬝ᵥ x) • v := by
  rw [KerrK.square, Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

lemma enlarge_ktx (M : KMat 3 3) (t x) :
    enlarge M *ᵥ ktx t x = ktx t (M *ᵥ x) := by
  funext i
  change (Fin.cons (α := fun _ => KV 4) (ktx 1 0) (fun j => ktx 0 (M j)) i ⬝ᵥ ktx t x) = _
  cases i using Fin.cases <;> simp [ktx_dotProduct, Matrix.mulVec]

lemma transpose_enlarge (M : KMat 3 3) : (enlarge M)ᵀ = enlarge Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [enlarge]

lemma enlarge_one : enlarge 1 = 1 :=
  matrix_ktx_ext fun t x => by rw [enlarge_ktx, Matrix.one_mulVec, Matrix.one_mulVec]

lemma enlarge_mul (M N : KMat 3 3) : enlarge (M * N) = enlarge M * enlarge N :=
  matrix_ktx_ext fun t x => by
    rw [← Matrix.mulVec_mulVec, enlarge_ktx, enlarge_ktx, enlarge_ktx, Matrix.mulVec_mulVec]

/-- Orthogonal matrix. -/
def Ortho {n : ℕ} (M : KMat n n) : Prop := Mᵀ * M = 1

namespace Ortho

variable {n : ℕ} {M N : KMat n n}

lemma tm (h : Ortho M) : Mᵀ * M = 1 := h
lemma mt (h : Ortho M) : M * Mᵀ = 1 := mul_eq_one_comm.mpr h

lemma trans (h : Ortho M) : Ortho Mᵀ := h.mt

lemma tmv (h : Ortho M) (v) : Mᵀ *ᵥ M *ᵥ v = v := by
  rw [Matrix.mulVec_mulVec,h.tm,Matrix.one_mulVec]

lemma mtv (h : Ortho M) (v) : M *ᵥ Mᵀ *ᵥ v = v := h.trans.tmv v

lemma mul (h : Ortho M) (k : Ortho N) : Ortho (M*N) := by
  rw [Ortho,Matrix.transpose_mul,mul_assoc,← mul_assoc Mᵀ,h.tm,one_mul,k.tm]

lemma dot (h : Ortho M) (x y) : M *ᵥ x ⬝ᵥ M *ᵥ y = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,h.tmv]

lemma larger {M : KMat 3 3} (h : Ortho M) : Ortho (enlarge M) := by
  rw [Ortho,transpose_enlarge,← enlarge_mul,h.tm,enlarge_one]

end Ortho

/-! ## Radially symmetric matrix algebra -/

/-- Rotational form with time, transverse and radial weights. -/
def tripod (a b c : K) (n : KV 3) : KMat 4 4 :=
  Matrix.diagonal (ktx a (fun _ => b)) + (c-b) • KerrK.square (ktx 0 n)

section Tripod
variable (a b c : K) (n : KV 3)

lemma tripod_ktx (t x) : tripod a b c n *ᵥ ktx t x =
    ktx (a*t) (b • x + ((c-b)*(n ⬝ᵥ x)) • n) := by
  have d : Matrix.diagonal (ktx a (fun _ => b)) *ᵥ ktx t x = ktx (a*t) (b • x) := by
    funext i; cases i using Fin.cases <;> simp [Matrix.mulVec_diagonal]
  rw [tripod, Matrix.add_mulVec,d,Matrix.smul_mulVec,square_action,ktx_dotProduct,zero_mul,
    zero_add,smul_smul,← ktx_smul,mul_zero,← ktx_add,add_zero]

lemma tripod_pull (d : K) {O : KMat 3 3} (h : Ortho O) :
    (enlarge (d • O))ᵀ * tripod a b c (O *ᵥ n) * enlarge (d • O) =
      tripod a (d^2*b) (d^2*c) n := by
  refine matrix_ktx_ext fun t x => ?_
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transpose_enlarge,
    Matrix.transpose_smul,enlarge_ktx,Matrix.smul_mulVec,tripod_ktx,
    dotProduct_smul,h.dot,enlarge_ktx,Matrix.smul_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
    h.tmv,h.tmv,tripod_ktx,smul_eq_mul]
  congr 1
  module

lemma tripod_one : tripod 1 1 1 n = 1 :=
  matrix_ktx_ext fun t x => by simp [tripod_ktx]

variable {n}

lemma tripod_mul (a' b' c' : K) (hn : n ⬝ᵥ n = 1) :
    tripod a b c n * tripod a' b' c' n = tripod (a*a') (b*b') (c*c') n := by
  refine matrix_ktx_ext fun t x => ?_
  rw [← Matrix.mulVec_mulVec,tripod_ktx,tripod_ktx,tripod_ktx,dotProduct_add,
    dotProduct_smul,dotProduct_smul,hn,mul_assoc]
  simp only [smul_eq_mul]; congr 1; module

lemma tripod_inv {a b c : K} (hn : n ⬝ᵥ n = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (tripod a b c n)⁻¹ = tripod a⁻¹ b⁻¹ c⁻¹ n :=
  Matrix.inv_eq_right_inv <| by
    rw [tripod_mul _ _ _ _ _ _ hn,mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,
      mul_inv_cancel₀ hc,tripod_one]

lemma spatial_det (d : K) (v : KV 3) :
    (Matrix.diagonal (fun _ => b) + d • Matrix.vecMulVec v v).det = b^2*(b+d*(v ⬝ᵥ v)) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vecMulVec]
  simp only [dotProduct,Fin.sum_univ_three]
  ring

lemma tripod_det (hn : n ⬝ᵥ n = 1) :
    (tripod a b c n).det = a * (b^2*c) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h₀ : tripod a b c n 0 0 = a := by simp [tripod,KerrK.square,Matrix.vecMulVec]
  have h₁ (i : Fin 3) : tripod a b c n 0 i.succ = 0 := by
    simp [tripod,KerrK.square,Matrix.vecMulVec,Ne.symm i.succ_ne_zero]
  simp only [Fin.val_zero,pow_zero,one_mul,h₀,h₁,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have m : (tripod a b c n).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.diagonal (fun _ => b) + (c-b) • Matrix.vecMulVec n n := by
    ext; simp [tripod,KerrK.square,Matrix.vecMulVec,Matrix.diagonal_apply]
  rw [m,spatial_det,hn,mul_one,add_sub_cancel]

end Tripod

namespace Pair
variable {p : ℝ} {n : ℕ}

lemma ktx_pair {a b : K} {x y : KV n} (h : Pair p a b) (g : Pair p x y) :
    Pair p (ktx a x) (ktx b y) :=
  ⟨h.left.ktx g.left,h.right.ktx g.right,ktx_sub .. ▸ h.diff.ktx g.diff⟩

lemma matrix_mul {M M' N N' : KMat n n} (h : Pair p M M') (g : Pair p N N') :
    Pair p (M*N) (M'*N') :=
  mat fun i j => by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact sum fun _ _ => (h.entry i _).mul (g.entry _ j)

lemma larger {M M' : KMat 3 3} (h : Pair p M M') :
    Pair p (enlarge M) (enlarge M') := by
  refine mat fun i j => ?_
  cases i using Fin.cases with
  | zero => exact (ktx_pair .one .zero).atIdx j
  | succ i =>
    simp only [enlarge,Matrix.of_apply,Fin.cons_succ]
    exact (ktx_pair .zero (arr (h.entry i))).atIdx j

lemma tripod_pair {a b c a' b' c' : K} {x y : KV 3}
    (ha : Pair p a a') (hb : Pair p b b') (hc : Pair p c c') (hx : Pair p x y) :
    Pair p (tripod a b c x) (tripod a' b' c' y) := by
  refine add (mat fun i j => ?_) ((hc.sub hb).smul (mat fun i j => ?_))
  · rw [Matrix.diagonal_apply,Matrix.diagonal_apply]
    split
    · exact (ha.ktx_pair (arr fun _ => hb)).atIdx i
    · exact .zero
  · have h := ktx_pair .zero hx
    exact (h.atIdx i).mul (h.atIdx j)

end Pair

lemma unit_price {d : ℕ} {v : KV d} (h : v ⬝ᵥ v = 1) : Price 0 v := by
  intro i
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  rw [one_pow,← h,sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)

lemma sphere_price (n : KS2) : Price 0 n.val := unit_price n.prop

lemma Ortho.price {d : ℕ} {M : KMat d d} (h : Ortho M) : Price 0 M := by
  intro i
  apply unit_price
  change (M * Mᵀ) i i = _
  rw [h.mt,Matrix.one_apply_eq]

lemma srad_ktx {r : K} (hr : 0 < r) (t : K) {x : KV 3} (hx : x ⬝ᵥ x = 1) :
    srad (ktx t (r • x)) = r := by
  rw [srad,ksp_ktx,dotProduct_smul,smul_dotProduct,hx,smul_eq_mul,smul_eq_mul,
    mul_one,← sq,K.sqrt_sq hr.le]

lemma sdir_ktx {r : K} (hr : 0 < r) (t : K) {x : KV 3} (hx : x ⬝ᵥ x = 1) :
    sdir (ktx t (r • x)) = x := by
  rw [sdir,srad_ktx hr t hx,ksp_ktx,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

/-- Conformal factor of the spatial chart. -/
def stereo (χ : K) : K := 1 + K.cos χ

end

/-! ## Schwarzschild shield -/

variable [Request] [Design] [Block]

/-- Schwarzschild lapse coefficient with mass one. -/
def black (χ : K) : K := 1 - 2 * (bodyR χ)⁻¹

/-- Mass in angular units. -/
def cost (χ : K) : K := massUnit / K.sin χ

def shield (χ : K) (n : KV 3) : KMat 4 4 :=
  tripod (-black χ) ((stereo χ)^2) ((stereo χ)^2 * (black χ)⁻¹) n

/-- Empty metric in these coordinates. -/
def cloud (χ : K) : KMat 4 4 :=
  Matrix.diagonal (ktx (-1) (fun _ => (stereo χ)^2))

lemma tripod_cloud (χ n) :
    tripod (-1) ((stereo χ)^2) ((stereo χ)^2) n = cloud χ := by
  rw [tripod,cloud,sub_self,zero_smul,add_zero]

abbrev Clear (χ : K) := Afloat χ

namespace Clear
variable {χ : K} (h : Clear χ)
include h

lemma stereo_pos : 0 < stereo χ := one_add_cos_pos h.sector
lemma stereo_exact : ExactPrice 0 (stereo χ) := sector_exact_factor h.sector
lemma body_pos : 0 < bodyR χ := lt_trans (by norm_num) h.safe
lemma body_low : Low 0 (bodyR χ) := by zprice +sign [h.safe]

lemma black_fifth : 1/5 < black χ := by
  rw [black, ← div_eq_mul_inv, lt_sub_comm, div_lt_iff₀ h.body_pos]
  karith [h.safe]

lemma black_pos : 0 < black χ := lt_trans (by norm_num) h.black_fifth
lemma black_exact : ExactPrice 0 (black χ) := by
  have a : Price 0 (black χ) := by rw [black]; zprice [h.body_low]
  zprice +sign [a,h.black_fifth]

lemma cost_eq : cost χ = 2 * (bodyR χ)⁻¹ / stereo χ := by
  rw [cost,sin_eq h.sector,bodyR,stereo]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma cost_pos : 0 < cost χ := div_pos massUnit_pos h.sin_pos
lemma cost_price : Price 0 (cost χ) := by
  rw [h.cost_eq]; zprice [h.body_low,h.stereo_exact]
lemma cost_low : Low (s 800) (cost χ) := by
  rw [h.cost_eq]
  zprice [val_bodyR h.sector,h.body_low,h.price,h.stereo_exact]

lemma one_sub_black : 1 - black χ = cost χ * stereo χ := by
  rw [black,h.cost_eq,div_mul_cancel₀ _ h.stereo_pos.ne',sub_sub_cancel]

lemma background (t) (n : KS2) : kBg (pt t χ n) = cloud χ := by
  rw [kBg,cloud,stereo,factor_pt _ _ h.sector]
  congr 1; funext i; cases i using Fin.cases <;> simp

variable {n : KV 3} (hn : n ⬝ᵥ n = 1)
include hn

lemma shield_det : (shield χ n).det = - (stereo χ)^6 := by
  rw [shield,tripod_det _ _ _ hn]
  field_simp [h.black_pos.ne']

lemma shield_price : Price 0 (shield χ n) :=
  (Pair.tripod_pair (p := 0) (.same h.black_exact.price.neg)
    (.same (by zprice [h.stereo_exact])) (.same (by zprice [h.stereo_exact,h.black_exact]))
    (.same (unit_price hn))).left

lemma shield_det_exact : ExactPrice 0 (shield χ n).det := by
  rw [h.shield_det hn]; zprice [h.stereo_exact]

lemma shield_inverse : (shield χ n)⁻¹ =
    tripod (-(black χ)⁻¹) ((stereo χ)^2)⁻¹ (((stereo χ)^2)⁻¹ * black χ) n := by
  rw [shield,tripod_inv hn, inv_neg, mul_inv,inv_inv]
    <;> simp [h.stereo_pos.ne',h.black_pos.ne']

end Clear

variable {χ : K} {w : ℝ}

lemma clear_lane (hw : 0 ≤ w) (hx : χ ∈ lane w) : Clear χ := lane_afloat hw hx

lemma clear_near (hw : 0 ≤ w) (hx : χ ∈ near w) : Clear χ := near_afloat hw hx

section
variable [Loom] {P : Echo.Plan} (hp : 0 ≤ P.p) (hx : χ ∈ far P)
include hp hx

lemma clear_far : Clear χ := far_afloat hp hx

lemma far_body : Low (-(s 430 : ℝ)) (bodyR χ) := by
  zprice [far_low hp hx,val_bodyR (clear_far hp hx).sector]

lemma far_cost : Price (s 430) (cost χ) := by
  have h := clear_far hp hx
  rw [h.cost_eq]; zprice [h.stereo_exact,far_body hp hx]

lemma far_black : Pair (s 430) (black χ) 1 := by
  have h := clear_far hp hx
  refine ⟨h.black_exact.price,.one,Price.sub_symm ?_⟩
  rw [h.one_sub_black]; zprice [far_cost hp hx,h.stereo_exact]

lemma far_shield {n : KV 3} (hn : n ⬝ᵥ n = 1) :
    Pair (s 430) (shield χ n) (cloud χ) := by
  have sq := Pair.same (p := (s 430 : ℝ))
    (show Price 0 ((stereo χ)^2) by zprice [(clear_far hp hx).stereo_exact])
  have k := sq.mul ((far_black hp hx).inv (by price []) .one)
  rw [inv_one,mul_one] at k
  rw [shield,← tripod_cloud χ n]
  exact Pair.tripod_pair (far_black hp hx).neg sq k (.same (unit_price hn))

end

lemma lane_three (hw : 0 ≤ w) (hx : χ ∈ lane w) : 3 < bodyR χ := by
  have h := (halo_bodyR (sector_bottom hw) (clear_lane hw hx).sector).mp
    ((mem_lane hw).mp hx).1
  rw [bottomAngle, bodyR_bodyAngle, add_sub_cancel_right] at h
  rcases h with h|h
  · karith [mon_pos w,h]
  · have : bodyR χ - (3 + 5 * mon w) > -mon w := by zprice +sign [h]
    karith [mon_pos w,this]

section
variable (hw : 0 ≤ w) (hx : χ ∈ near w)
include hw hx

lemma near_body : Price (-(s 430 : ℝ)) (bodyR χ) := by
  zprice [near_price hw hx,val_bodyR (clear_near hw hx).sector]

lemma near_cost : Low (s 430) (cost χ) := by
  have h := clear_near hw hx
  rw [h.cost_eq]
  zprice [near_body hw hx,h.body_low,h.stereo_exact]

lemma near_stereo : Pair (s 800) 2 (stereo χ) := by
  have h := clear_near hw hx
  refine ⟨by zprice [],h.stereo_exact.price,?_⟩
  have e : stereo χ * (1 + (rho χ / 2)^2) = 2 :=
    (eq_div_iff (by positivity)).mp (factor_eq h.sector)
  have f : 2 - stereo χ = stereo χ * (rho χ / 2)^2 := by linear_combination -e
  rw [f]
  zprice [near_price hw hx, val_rho h.sector,h.stereo_exact]

end

/-! ## The stationary perturbation -/

/-- Pilot point sampled on this leg. -/
def core (Q : KMat 3 3) (χ : K) (n : KV 3) : KV 4 :=
  ktx 0 (bodyR χ • (Qᵀ *ᵥ n))

def coreMap (Q : KMat 3 3) : KMat 4 4 := enlarge ((2 : K) • Qᵀ)

/-- Deviation of the pullback of the pilot from the pullback of unit
Schwarzschild. -/
def chip (g : KV 4 → KMat 4 4) (Q : KMat 3 3) (χ : K) (n : KV 3) : KMat 4 4 :=
  let C := coreMap Q
  Cᵀ * (g - schwarz 1) (core Q χ n) * C

variable {Q : KMat 3 3} {n : KV 3}

lemma price_coreMap (ho : Ortho Q) : Price 0 (coreMap Q) :=
  (Pair.larger (p := 0) ((Pair.same (by zprice [])).smul (.same ho.trans.price))).left

lemma core_rad (h : Clear χ) (ho : Ortho Q) (hn : n ⬝ᵥ n = 1) :
    srad (core Q χ n) = bodyR χ :=
  srad_ktx h.body_pos 0 ((ho.trans.dot _ _).trans hn)

lemma core_ext (hw : 0 ≤ w) (hx : χ ∈ lane w) (ho : Ortho Q) (hn : n ⬝ᵥ n = 1) (w') :
    core Q χ n ∈ extAF w' :=
  .inl ((core_rad (clear_lane hw hx) ho hn).symm ▸ (lane_three hw hx).le)

lemma core_schwarz (h : Clear χ) (ho : Ortho Q) (hn : n ⬝ᵥ n = 1) :
    schwarz 1 (core Q χ n) = tripod (-black χ) 1 (black χ)⁻¹ (Qᵀ *ᵥ n) := by
  rw [schwarz, schwarzFar, core_rad h ho hn, core,
    sdir_ktx h.body_pos 0 ((ho.trans.dot _ _).trans hn),mul_one]
  have e : (black χ)⁻¹ - 1 = 2 * (bodyR χ)⁻¹ / (1 - 2 * (bodyR χ)⁻¹) := by
    rw [← black]
    field_simp [h.black_pos.ne']
    rw [black]; ring
  refine matrix_ktx_ext fun t x => ?_
  rw [Matrix.add_mulVec,Matrix.add_mulVec,keta_mulVec_ktx,
    Matrix.smul_mulVec,square_action,dt_eq,ktx_dotProduct,
    Matrix.smul_mulVec,square_action,ktx_dotProduct,
    tripod_ktx,e,smul_smul,smul_smul,← ktx_smul,← ktx_smul,← ktx_add,← ktx_add]
  simp only [smul_zero,add_zero,zero_dotProduct,mul_zero,zero_mul,zero_add,one_mul,
    one_smul,mul_one,black]
  congr 1
  ring

abbrev ClosePilot (p : Pilot) :=
  BoundAF p.width 2 1 (s 260) (p.g - schwarz 1)

lemma chip_price {p : Pilot} (hp : ClosePilot p)
    (hw : 0 ≤ w) (hx : χ ∈ lane w) (ho : Ortho Q) (hn : n ⬝ᵥ n = 1) :
    Price (s 260) (chip p.g Q χ n) := by
  have h := clear_lane hw hx
  obtain ⟨a, ha⟩ := exists_exact h.body_pos.ne'
  have hm := hp _ (core_ext hw hx ho hn p.width) (-a)
    (by rwa [core_rad h ho hn,neg_neg]) 0 (by decide) 0 .zero
  rw [iterZ_zero,Nat.cast_zero,add_zero,one_mul] at hm
  rw [chip]
  zprice [price_coreMap ho,hm,ha,h.body_low]

variable [Loom] {S : Stage}

lemma shape_chip (p : Pilot) (hw : 0 ≤ w) (hx : χ ∈ near w) (ho : Ortho S.Q) (n : KS2) :
    Price (s 800) (S.shape p χ n - (shield χ n.val + chip p.g S.Q χ n.val)) := by
  have h := clear_near hw hx
  change Price _ ((coreMap S.Q)ᵀ * p.g (core S.Q χ n.val) * coreMap S.Q - _)
  rw [add_comm (shield _ _), ← sub_sub, chip]
  rw [Pi.sub_apply,mul_sub,sub_mul,sub_sub_cancel,core_schwarz h ho n.prop,
    coreMap,tripod_pull _ _ _ _ _ ho.trans,mul_one]
  have t := near_stereo hw hx
  have e : Pair (s 800) (2^2 : K) ((stereo χ)^2) := by simpa only [sq] using t.mul t
  exact (Pair.tripod_pair (.same h.black_exact.price.neg) e
    (e.mul (.same (by zprice [h.black_exact]))) (.same (sphere_price n))).diff

/-! ## Applying the payload -/

structure Armed (S : Stage) (g₀ g : Lab.LabTen) (p : Pilot) : Prop
    extends Payload S g₀ g p where
  pilot_close : ClosePilot p

namespace Armed

variable {g₀ g : Lab.LabTen} {p : Pilot} (h : Armed S g₀ g p)
include h

lemma width : 0 ≤ S.w := le_trans (by norm_num) h.ready.good.width.1
lemma frame : Ortho S.Q := h.ready.good.ortho
lemma tier : 0 ≤ S.P.p :=
  let ⟨_,_,k⟩ := h.ready.good.valid
  le_trans (by norm_num) k.tier.1

lemma clear (hx : χ ∈ lane S.w) : Clear χ := clear_lane h.width hx

variable (θ : Phase) (t : K) (n : KS2)

lemma near_chip (hx : χ ∈ near S.w) :
    Price (s 500) (S.on g θ t χ n - (shield χ n.val + chip p.g S.Q χ n.val)) :=
  (h.model _ _ _ _ hx).sub_trans
    ((shape_chip _ h.width hx h.frame _).mono (by price []))

lemma cloud₀ (hx : χ ∈ lane S.w) :
    Price (s 570) (S.on g₀ θ t χ n - cloud χ) := by
  rw [← (h.clear hx).background t n]
  exact h.close θ t χ n hx

lemma on_far (hx : χ ∈ far S.P) :
    Price (s 430) (S.on g θ t χ n - cloud χ) := by
  refine Price.sub_trans ?_ ((h.cloud₀ θ t n (far_lane h.tier h.width hx)).mono (by price []))
  have v := h.light θ t χ n hx
  rw [Stage.stain] at v
  zprice [v,far_body h.tier hx]

lemma far_shield_pair (hx : χ ∈ far S.P) :
    Pair (s 430) (S.on g θ t χ n) (shield χ n.val) := by
  have a := (far_shield h.tier hx n.prop).symm
  exact (Pair.of_right (by price []) (h.on_far θ t n hx) a.left).trans a

lemma shield_pair (hx : χ ∈ lane S.w) :
    Pair (s 260) (S.on g θ t χ n) (shield χ n.val) := by
  rcases far_or_near S.P hx with hf|hn
  · exact (h.far_shield_pair θ t n hf).mono (by price [])
  refine Pair.of_right (by price []) ?_ ((h.clear hx).shield_price n.prop)
  refine ((h.near_chip θ t n hn).mono (by price [])).sub_trans ?_
  rw [add_sub_cancel_left]
  exact chip_price h.pilot_close h.width hx h.frame n.prop

end Armed

theorem mantle : Mantle where
  test {S g₀ g p} h k θ t χ n hx := by
    have a : Armed S g₀ g p := ⟨h,k⟩
    have f := a.shield_pair θ t n hx
    have c := a.clear hx
    have e := c.shield_det_exact n.prop
    have pos : 0 < (s 260 : ℝ) := by price []
    refine ⟨?_,f.det.unit pos e,f.left,(f.matInv pos e).left⟩
    apply neg_pos.mp (f.det.neg.pos pos e.neg _)
    rw [c.shield_det n.prop,neg_neg]
    exact pow_pos c.stereo_pos _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.RayChart.mantle

/-!
# The outgoing (or incoming) root and the far estimate

The reflecting proof (ADS ggeo and gend). Here is the algebraic
heart of the Hamiltonian estimates for launching a pencil. We treat
it pointwise. There will be *two* approximation mechanisms for the
Hamiltonian, because near and far behave quite differently:

* Near the stationary pilot: a description by cheap independent
  arguments (pilot perturbation divided by the mass-to-radius scale,
  etc.), to which we can apply annular two-jet bounds.
* Far: a comparison with a value *independent* of the direction and
  other state variables, to very high precision. Here it's crucial
  that it's the comparison of metric to associated regular metric
  that is controlled right down to the mass scale.

Here we develop the root and its elementary stability theory, an
estimate on inputs as in the first mechanism, then the sharp far
estimate.
-/

open ZoomCalc AxK Wave Screen Screen.Pulse
open Echo.Rays (Dir)
open scoped Matrix FastAdd

variable [Request] [Design] [Block]

/-- Radial covector dχ. -/
def stick (χ : K) (n : KV 3) := stereo χ • ktx 0 n

/-- Empty conormal. -/
def blank (σ : Dir) (χ : K) (n : KV 3) := dt - σ.val • stick χ n

/-- Schwarzschild conormal. -/
def blade (σ : Dir) (χ : K) (n : KV 3) := dt - (σ.val * (black χ)⁻¹) • stick χ n

/-- Scaled Schwarzschild radial delay. -/
def delay (σ : Dir) (χ : K) := σ.val * stereo χ * (black χ)⁻¹

/-- Covector product, using the given metric. -/
def bil (G : KMat 4 4) (u v : KV 4) := u ⬝ᵥ (G⁻¹ *ᵥ v)

def discr (ξ : KV 4) (G : KMat 4 4) (u : KV 4) :=
  (bil G u ξ)^2 - bil G ξ ξ * bil G u u

def den (σ : Dir) (ξ : KV 4) (G : KMat 4 4) (u : KV 4) :=
  bil G u ξ - σ.val * K.sqrt (discr ξ G u)

/-- Correction needed to make u null: u minus this multiple of ξ. -/
def fixup (σ : Dir) (ξ : KV 4) (G : KMat 4 4) (u : KV 4) :=
  bil G u u / den σ ξ G u

/-- Resulting covector. -/
def post (σ : Dir) (ξ : KV 4) (G : KMat 4 4) (u : KV 4) :=
  u - fixup σ ξ G u • ξ

/-- Algebraic formula for the Hamiltonian. -/
def root (σ : Dir) (χ : K) (n : KV 3) (G : KMat 4 4) (u : KV 4) :=
  delay σ χ + fixup σ (stick χ n) G u / cost χ

section
variable {G : KMat 4 4} (u v w : KV 4)

lemma bil_swap (hs : G.IsSymm) : bil G u v = bil G v u := by
  rw [bil,bil,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hs.inv.eq,dotProduct_comm]

lemma bil_add_left : bil G (u+v) w = bil G u w + bil G v w := add_dotProduct _ _ _
lemma bil_sub_left : bil G (u-v) w = bil G u w - bil G v w := sub_dotProduct _ _ _
lemma bil_smul_left (b) : bil G (b • u) v = b * bil G u v := smul_dotProduct _ _ _

lemma bil_gap (hs : G.IsSymm) : bil G u u - bil G v v = bil G (u-v) (u+v) := by
  rw [bil_swap (u-v) _ hs, bil_add_left,
    bil_swap u (u-v) hs,bil_swap v (u-v) hs,bil_sub_left,bil_sub_left,bil_swap u v hs]
  abel

end

lemma post_null {σ ξ G u} (hs : G.IsSymm)
    (hd : 0 ≤ discr ξ G u) (hn : den σ ξ G u ≠ 0) :
    bil G (post σ ξ G u) (post σ ξ G u) = 0 := by
  have e : (den σ ξ G u - bil G u ξ)^2 =
      (bil G u ξ)^2 - bil G ξ ξ * bil G u u := by
    rw [den, sub_right_comm,sub_self,zero_sub,neg_sq,mul_pow,
      σ.val_sq,one_mul,K.sq_sqrt hd]
    rfl
  rw [post,bil_sub_left,bil_smul_left,bil_swap u _ hs,bil_swap ξ _ hs,
    bil_sub_left,bil_sub_left,bil_smul_left,bil_smul_left,bil_swap ξ u hs,fixup]
  field_simp
  linear_combination bil G u u * e

variable {σ : Dir} {χ : K} {n : KV 3} {p r : ℝ} {G : KMat 4 4} {u : KV 4}

lemma price_dt : Price 0 dt := dt_eq ▸ Price.one.ktx .zero

namespace Clear
variable (h : Clear χ) (hn : n ⬝ᵥ n = 1)
include h

lemma delay_price (σ : Dir) : Price 0 (delay σ χ) := by
  rw [delay]; zprice [σ.price_val,h.stereo_exact,h.black_exact]

lemma blade_eq (σ n) :
    blade σ χ n = blank σ χ n - (cost χ * delay σ χ) • stick χ n := by
  rw [blade,blank,sub_sub,← add_smul]
  congr 2
  rw [delay]
  field_simp [h.black_pos.ne']
  linear_combination σ.val * h.one_sub_black

include hn

lemma stick_price : Price 0 (stick χ n) := by
  rw [stick]; zprice [h.stereo_exact, Price.zero.ktx (unit_price hn)]

lemma blade_price (σ) : Price 0 (blade σ χ n) := by
  rw [blade]; zprice [price_dt,σ.price_val,h.black_exact,h.stick_price hn]

lemma blank_price (σ) : Price 0 (blank σ χ n) := by
  rw [blank]; zprice [price_dt,σ.price_val,h.stick_price hn]

lemma lift_blade (σ) : (shield χ n)⁻¹ *ᵥ blade σ χ n =
    ktx (-(black χ)⁻¹) ((-σ.val / stereo χ) • n) := by
  rw [h.shield_inverse hn,blade,dt_eq,stick,smul_smul,← ktx_smul,mul_zero,
    ← ktx_sub, sub_zero,zero_sub,tripod_ktx,mul_one,
    ← neg_smul, dotProduct_smul, hn,smul_eq_mul,mul_one,smul_smul,← add_smul]
  congr 2
  field_simp [h.black_pos.ne',h.stereo_pos.ne']
  ring

omit h hn in
lemma shield_symm : (shield χ n).IsSymm := by
  unfold shield tripod; rw [Matrix.IsSymm, Matrix.transpose_add,Matrix.transpose_smul]
  simp [KerrK.square]

lemma blade_radial (σ) : bil (shield χ n) (blade σ χ n) (stick χ n) = -σ.val := by
  rw [bil_swap _ _ shield_symm,bil,h.lift_blade hn, stick,smul_dotProduct,
    ktx_dotProduct,dotProduct_smul,hn,smul_eq_mul,smul_eq_mul,mul_one,zero_mul,zero_add]
  field_simp [h.stereo_pos.ne']

lemma blade_null (σ) : bil (shield χ n) (blade σ χ n) (blade σ χ n) = 0 := by
  nth_rw 1 [blade]
  rw [bil_sub_left,bil_smul_left,bil_swap (stick _ _) _ shield_symm,h.blade_radial hn,
    bil,h.lift_blade hn,dt_eq,ktx_dotProduct,zero_dotProduct]
  linear_combination (black χ)⁻¹ * σ.val_sq

lemma blade_lateral {v : KV 3} (hv : v ⬝ᵥ n = 0) (σ) : bil (shield χ n) (ktx 0 v) (blade σ χ n) = 0 := by
  simp [bil,h.lift_blade hn,ktx_dotProduct,hv]

end Clear

/-- Perturbative regime, measured from the Schwarzschild data. -/
structure Trim (p : ℝ) (σ : Dir) (χ : K) (n : KV 3) (G : KMat 4 4) (u : KV 4) : Prop where
  clear : Clear χ
  unit : n ⬝ᵥ n = 1
  pos : 0 < p
  metric : Pair p G (shield χ n)
  input : Pair p u (blade σ χ n)

lemma Pair.bil_pair {G' : KMat 4 4} {u' v v' : KV 4}
    (h : Pair p G⁻¹ G'⁻¹) (a : Pair p u u') (b : Pair p v v') :
    Pair p (bil G u v) (bil G' u' v') :=
  a.dot (h.mulVec b)

lemma Pair.discr_pair {G' : KMat 4 4} {u' ξ ξ' : KV 4}
    (h : Pair p G⁻¹ G'⁻¹) (a : Pair p u u') (b : Pair p ξ ξ') :
    Pair p (discr ξ G u) (discr ξ' G' u') := by
  rw [discr,discr,sq,sq]
  have c := h.bil_pair a b
  exact (c.mul c).sub ((h.bil_pair b b).mul (h.bil_pair a a))

namespace Trim

variable (h : Trim p σ χ n G u)
include h

lemma inv : Pair p G⁻¹ (shield χ n)⁻¹ :=
  h.metric.matInv h.pos (h.clear.shield_det_exact h.unit)

lemma det : ExactPrice 0 G.det := h.metric.det.unit h.pos (h.clear.shield_det_exact h.unit)

lemma discr_one : Pair p (discr (stick χ n) G u) 1 := by
  apply (h.inv.discr_pair h.input (.same (h.clear.stick_price h.unit))).trans
  rw [discr,h.clear.blade_radial h.unit,h.clear.blade_null h.unit,mul_zero,sub_zero,neg_sq,
    σ.val_sq]
  exact .one

lemma discr_pos : 0 < discr (stick χ n) G u :=
  h.discr_one.pos h.pos .one zero_lt_one

lemma denom : Pair p (den σ (stick χ n) G u) (-2 * σ.val) := by
  have a := h.inv.bil_pair h.input (.same (h.clear.stick_price h.unit))
  have b := h.discr_one.sqrt h.pos .one zero_lt_one
  rw [h.clear.blade_radial h.unit] at a
  rw [K.sqrt_one] at b
  rw [show -2 * σ.val = -σ.val - σ.val * 1 from by ring]
  exact a.sub ((Pair.same σ.price_val).mul b)

lemma den_exact : ExactPrice 0 (den σ (stick χ n) G u) :=
  h.denom.unit h.pos (by zprice [σ.exactPrice_val])

lemma fixup_price : Price p (fixup σ (stick χ n) G u) := by
  have s := h.inv.bil_pair h.input h.input
  rw [h.clear.blade_null h.unit] at s
  rw [fixup]; zprice [s.value .zero, h.den_exact]

lemma post_pair : Pair p (post σ (stick χ n) G u) (blade σ χ n) := by
  refine Pair.of_right h.pos.le ?_ h.input.right
  rw [post,sub_right_comm]; zprice [h.input.diff,h.fixup_price,h.clear.stick_price h.unit]

lemma null (hs : G.IsSymm) :
    bil G (post σ (stick χ n) G u) (post σ (stick χ n) G u) = 0 :=
  post_null hs h.discr_pos.le h.den_exact.ne_zero

lemma fixup_compare {H : KMat 4 4} {v : KV 4} (hr : 0 < r)
    (hM : Price r (H-G)) (hv : Price r (v-u)) :
    Price r (fixup σ (stick χ n) H v - fixup σ (stick χ n) G u) := by
  have a := (Pair.of_right hr.le hM h.metric.left).matInv hr h.det
  have b := Pair.of_right hr.le hv h.input.left
  have s : Pair r (stick χ n) (stick χ n) := .same (h.clear.stick_price h.unit)
  have j := (a.discr_pair b s).sqrt hr (h.discr_one.unit h.pos .one) h.discr_pos
  exact ((a.bil_pair b b).div
    ((a.bil_pair b s).sub ((Pair.same σ.price_val).mul j)) hr h.den_exact).diff

lemma root_compare {a : ℝ} {H : KMat 4 4} {v : KV 4}
    (hc : Low a (cost χ)) (hr : 0 < r)
    (hM : Price r (H-G)) (hv : Price r (v-u)) :
    Price (r-a) (root σ χ n H v - root σ χ n G u) := by
  rw [root,root,add_sub_add_left_eq_sub,← sub_div]
  zprice [h.fixup_compare hr hM hv,hc]

end Trim

/-- Change of orthonormal frame. -/
def spin (O : KMat 3 3) (G : KMat 4 4) := enlarge O * G * (enlarge O)ᵀ

lemma stick_frame (O : KMat 3 3) :
    stick χ (O *ᵥ n) = enlarge O *ᵥ stick χ n := by
  rw [stick,stick,Matrix.mulVec_smul,enlarge_ktx]

lemma blade_frame (O : KMat 3 3) :
    blade σ χ (O *ᵥ n) = enlarge O *ᵥ blade σ χ n := by
  rw [blade,blade,stick_frame,Matrix.mulVec_sub,Matrix.mulVec_smul,dt_eq,enlarge_ktx,
    Matrix.mulVec_zero]

namespace Ortho

variable {O : KMat 3 3} (o : Ortho O)
include o

lemma spin_inv : (spin O G)⁻¹ = spin O G⁻¹ := by
  rw [spin,spin,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv o.larger.tm,Matrix.inv_eq_left_inv o.larger.mt,mul_assoc]

lemma spin_vec : spin O G *ᵥ enlarge O *ᵥ u = enlarge O *ᵥ G *ᵥ u := by
  rw [spin,← Matrix.mulVec_mulVec,o.larger.tmv,Matrix.mulVec_mulVec]

lemma bil_frame (v : KV 4) :
    bil (spin O G) (enlarge O *ᵥ u) (enlarge O *ᵥ v) = bil G u v := by
  rw [bil,bil,o.spin_inv,o.spin_vec,o.larger.dot]

lemma root_frame :
    root σ χ (O *ᵥ n) (spin O G) (enlarge O *ᵥ u) = root σ χ n G u := by
  simp only [root,fixup,den,discr,stick_frame,o.bil_frame]

lemma shield_frame :
    shield χ (O *ᵥ n) = spin O (shield χ n) := by
  have e := tripod_pull (-black χ) ((stereo χ)^2) ((stereo χ)^2 * (black χ)⁻¹)
    (O *ᵥ n) 1 o.trans
  rw [o.tmv,one_smul,transpose_enlarge,Matrix.transpose_transpose,← transpose_enlarge,
    one_pow,one_mul,one_mul] at e
  exact e.symm

end Ortho

/-! ## The near model -/

/-- Trial covector. `A` is the conormal at the reference graph;
`v` the angular momentum correction (a tangential vector at n, with
the scale `charge` included). -/
def trial (σ : Dir) (χ : K) (n : KV 3) (A : KV 4) (v : KV 3) : KV 4 :=
  A - (cost χ * delay σ χ) • stick χ n + cost χ • ktx 0 v

variable {A : KV 4} {v : KV 3}

lemma trial_frame (O : KMat 3 3) :
    trial σ χ (O *ᵥ n) (enlarge O *ᵥ A) (O *ᵥ v) = enlarge O *ᵥ trial σ χ n A v := by
  rw [trial,trial,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
    stick_frame,enlarge_ktx]

lemma trial_post (h : Clear χ) :
    post σ (stick χ n) G (trial σ χ n A v) =
      A + cost χ • (ktx 0 v - root σ χ n G (trial σ χ n A v) • stick χ n) := by
  rw [post,root,smul_sub,smul_smul,mul_add,mul_div_cancel₀ _ h.cost_pos.ne',add_smul,trial]
  abel

lemma trial_trim (h : Clear χ) (hn : n ⬝ᵥ n = 1) (hp : 0 < p)
    (hm : Price p (G - shield χ n))
    (ha : Price p (A - blank σ χ n))
    (hv : Price p (cost χ • ktx 0 v)) :
    Trim p σ χ n G (trial σ χ n A v) :=
  ⟨h,hn,hp,.of_right hp.le hm (h.shield_price hn),
   .of_right hp.le (by
     rw [trial,h.blade_eq,add_sub_right_comm,sub_sub_sub_cancel_right]
     exact ha.add hv)
     (h.blade_price hn σ)⟩

lemma trim_model (h : Clear χ) (hn : n ⬝ᵥ n = 1)
    (hm : Price 4000 (G - shield χ n)) (hv : Price 4000 v) :
    Trim 4000 σ χ n G (trial σ χ n (blank σ χ n) v) :=
  trial_trim h hn (by norm_num) hm (by rw [sub_self]; exact .zero)
    (by zprice [h.cost_price, Price.zero.ktx hv])

lemma shield_root (h : Clear χ) (hn : n ⬝ᵥ n = 1)
    (hv : Price 4000 v) (ht : v ⬝ᵥ n = 0) (σ) :
    Price 8000 (root σ χ n (shield χ n) (trial σ χ n (blank σ χ n) v) - delay σ χ) := by
  let u := trial σ χ n (blank σ χ n) v
  let S := shield χ n
  have t : Trim 4000 σ χ n S u := trim_model h hn (by simp [S]) hv
  have e : u = blade σ χ n + cost χ • ktx 0 v := by rw [h.blade_eq]; rfl
  have zero : bil S (blade σ χ n) u = 0 := by
    rw [bil_swap _ _ Clear.shield_symm,e,bil_add_left,h.blade_null hn,bil_smul_left,
      h.blade_lateral hn ht,mul_zero,add_zero]
  have sqr : bil S u u = cost χ * (cost χ * bil S (ktx 0 v) (ktx 0 v)) := by
    nth_rw 1 [e]
    rw [bil_add_left,zero,bil_smul_left,bil_swap _ _ Clear.shield_symm,e,bil_add_left,
      bil_swap (blade _ _ _) _ Clear.shield_symm,h.blade_lateral hn ht,bil_smul_left,zero_add,zero_add]
  change Price _ (root _ _ _ S u - _)
  rw [root,add_sub_cancel_left,fixup,sqr,mul_div_assoc,mul_div_cancel_left₀ _ h.cost_pos.ne',bil]
  zprice [t.den_exact,t.inv.left,h.cost_price,Price.zero.ktx hv]

lemma model_root {a : ℝ} (h : Clear χ) (hn : n ⬝ᵥ n = 1)
    (hv : Price 4000 v) (ht : v ⬝ᵥ n = 0)
    (hc : Low a (cost χ)) (hm : Price (8000+a) (G - shield χ n)) :
    Price 8000 (root σ χ n G (trial σ χ n (blank σ χ n) v) - delay σ χ) := by
  have hr : 0 < 8000+a := by zprice [hc,h.cost_price]
  have t : Trim 4000 σ χ n (shield χ n) (trial σ χ n (blank σ χ n) v) :=
    trim_model h hn (by simp) hv
  refine Price.sub_trans ?_ (shield_root h hn hv ht _)
  exact add_sub_cancel_right (8000:ℝ) a ▸
    t.root_compare hc hr hm (by rw [sub_self]; exact .zero)

/-! ## Far asymptotic -/

/-- What remains to leading order: mass imprint evaluated
on the model conormal. -/
def imprint (σ : Dir) (χ : K) (n : KV 3) (B : KMat 4 4) :=
  let b := blade σ χ n
  let j := (shield χ n)⁻¹
  (-(b ⬝ᵥ j *ᵥ B *ᵥ j *ᵥ b)) / (-2 * σ.val)

lemma imprint_frame {O} (o : Ortho O) {B} :
    imprint σ χ (O *ᵥ n) (spin O B) = imprint σ χ n B := by
  rw [imprint,imprint,blade_frame,o.shield_frame,o.spin_inv,o.spin_vec,o.spin_vec,o.spin_vec,
    o.larger.dot]

lemma residual_pair {G₀ B : KMat 4 4} (t : Trim p σ χ n G u)
    (g : Pair p G₀ (shield χ n)) (c : Pair p A (blade σ χ n))
    (m : Pair p ((cost χ)⁻¹ • (G - G₀)) B)
    (e : Price p (bil G₀ A A / cost χ)) :
    let b := blade σ χ n
    let j := (shield χ n)⁻¹
    Pair p (bil G A A / cost χ) (-(b ⬝ᵥ j *ᵥ B *ᵥ j *ᵥ b)) := by
  have d := t.clear.shield_det_exact t.unit
  have w := (c.dot (t.inv.mulVec (m.mulVec ((g.matInv t.pos d).mulVec c)))).neg
  refine Pair.trans (Pair.of_right t.pos.le ?_ w.left) w
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_smul,Matrix.smul_mul,
    sub_neg_eq_add,mul_sub,sub_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr t.det.ne_zero),mul_assoc G⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (g.det.unit t.pos d).ne_zero),
    one_mul,mul_one,Matrix.smul_mulVec,dotProduct_smul,Matrix.sub_mulVec,dotProduct_sub,
    smul_eq_mul,← div_eq_inv_mul,bil,← add_div,add_sub_cancel]
  exact e

lemma imprint_pair {G₀ B : KMat 4 4}
    (t : Trim p σ χ n G (trial σ χ n A v)) (gs : G.IsSymm)
    (g : Pair p G₀ (shield χ n)) (c : Pair p A (blade σ χ n))
    (m : Pair p ((cost χ)⁻¹ • (G - G₀)) B)
    (e : Price p (bil G₀ A A / cost χ))
    (hv : Price 0 v) (ht : v ⬝ᵥ n = 0) :
    Pair p (root σ χ n G (trial σ χ n A v)) (imprint σ χ n B) := by
  let X := post σ (stick χ n) G (trial σ χ n A v)
  let F := root σ χ n G (trial σ χ n A v)
  let r := bil G (stick χ n) (X+A)
  have s := (t.post_pair.add c)
  have d : Pair p r (-2 * σ.val) := by
    apply (t.inv.bil_pair (.same (t.clear.stick_price t.unit)) s).trans
    rw [bil_swap _ _ Clear.shield_symm,bil_add_left,t.clear.blade_radial t.unit]
    rw [show -σ.val + -σ.val = -2 * σ.val from by ring]
    exact .same (by zprice [σ.price_val])
  have z := t.inv.bil_pair (.same (Price.zero.ktx hv)) s
  conv at z =>
    arg 3
    rw [bil_swap _ _ Clear.shield_symm, bil_add_left,bil_swap _ _ Clear.shield_symm,
      t.clear.blade_lateral t.unit ht,zero_add]
  have q := residual_pair t g c m e
  dsimp only at q
  have rr : ExactPrice 0 (-2 * σ.val) := by zprice [σ.exactPrice_val]
  have a := (q.add z).div d t.pos rr
  rw [add_zero] at a
  have gap : F = (bil G A A / cost χ + bil G (ktx 0 v) (X+A)) / r := by
    have f := bil_gap X A gs
    have e₁ : X - A = cost χ • (ktx 0 v - F • stick χ n) :=
      sub_eq_iff_eq_add.mpr ((trial_post t.clear).trans (add_comm _ _))
    rw [t.null gs,e₁,bil_smul_left,bil_sub_left,bil_smul_left] at f
    rw [eq_div_iff (d.unit t.pos rr).ne_zero, ← sub_eq_iff_eq_add,eq_div_iff t.clear.cost_pos.ne']
    dsimp only [r]
    linear_combination f
  change Pair p F _
  rw [gap]; exact a

/-! ## Applying the far asymptotic

Fix a reference direction; the imprint is rotationally symmetric to
the required accuracy.
-/

def pole : KS2 := ⟨Pi.single 0 1, by simp⟩

private lemma rotate (n : KS2) :
    ∃ O : KMat 3 3, Ortho O ∧ O.det = 1 ∧ O *ᵥ pole.val = n.val := by
  let v := pole.val + n.val
  by_cases h : v ⬝ᵥ v = 0
  · have e := dotProduct_self_eq_zero.mp h
    refine ⟨Matrix.diagonal ![-1,-1,1],?_,?_,?_⟩
    · rw [Ortho,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
      congr 1
      funext i; fin_cases i <;> simp
    · simp [Matrix.det_diagonal,Fin.prod_univ_three]
    · rw [← neg_eq_of_add_eq_zero_right e]
      funext i
      fin_cases i <;> simp [pole,Matrix.mulVec_diagonal]
  let d := 2 / (v ⬝ᵥ v)
  have j : d * (v ⬝ᵥ v) = 2 := div_mul_cancel₀ _ h
  let O := Matrix.diagonal (fun _ => -1) + d • Matrix.vecMulVec v v
  have s : Oᵀ = O := by simp [O]
  have e (x) : O *ᵥ x = -x + (d * (v ⬝ᵥ x)) • v := by
    unfold O
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
    ext
    simp only [Pi.add_apply,Pi.smul_apply,Matrix.mulVec_diagonal,neg_mul,one_mul,
      Pi.neg_apply,smul_eq_mul]
    change _ + d * (_ * (v ⬝ᵥ x)) = _
    ring
  refine ⟨O,?_,?_,?_⟩
  · rw [Ortho,s]
    have k (x) : v ⬝ᵥ (O *ᵥ x) = v ⬝ᵥ x := by
      rw [e,dotProduct_add,dotProduct_neg,dotProduct_smul,smul_eq_mul]
      linear_combination (v ⬝ᵥ x) * j
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec,e,k,e,Matrix.one_mulVec]
    abel
  · rw [spatial_det,j]; norm_num
  · have k : v ⬝ᵥ v = 2 * (v ⬝ᵥ pole.val) := by
      unfold v
      simp only [add_dotProduct,dotProduct_add,dotProduct_comm pole.val n.val,pole.prop,n.prop]
      ring
    rw [k] at j
    have j' : d * (v ⬝ᵥ pole.val) = 1 := by linear_combination j / 2
    rw [e,j',one_smul]
    exact neg_add_cancel_left _ _

lemma Clear.radius (h : Clear χ) : WGeo.Glass.radius χ = rho χ / 2 :=
  (rho_half_eq h.sector).symm

variable [Loom]

/-- Conormal to the reference graph (change sign convention here). -/
def normal (A : WGeo.Glass) (σ : Dir) (θ : Phase) (χ : K) (n : KS2) :=
  -WGeo.Glass.conormal (A.face σ θ) χ n

namespace Armed
variable {S : Stage} {g₀ g : Lab.LabTen} {π : Pilot} (h : Armed S g₀ g π)
include h

lemma track (hx : χ ∈ lane S.w) : χ ∈ Pulse.track (c 160) :=
  kThick_anti (by price []) (voyage_track h.width (lane_voyage h.width hx))

lemma normal_blank (hx : χ ∈ lane S.w) (σ θ n) :
    Price (s 570) (normal S.G σ θ χ n - blank σ χ n.val) := by
  have hx' := h.clear hx
  have a := h.ready.angular σ θ χ n (h.track hx)
  have r := h.ready.radial σ θ χ n (h.track hx)
  rw [normal,WGeo.Glass.conormal,blank,stick,hx'.radius]
  let d := difZ (fun y => S.G.face σ θ y n) χ 1
  let b := (rho χ / 2)⁻¹ • KS2.grad (S.G.face σ θ χ) n
  have hb : Price (s 570) b := by
    dsimp only [b]
    zprice [a,val_rho hx'.sector,hx'.pos.ne']
  rw [dt_eq,smul_smul,← ktx_smul,mul_zero,← ktx_sub,← ktx_neg,← ktx_sub]
  refine Price.ktx (by simp) ?_
  change Price _ (-((stereo χ*d) • _ + b) - _)
  rw [zero_sub,neg_sub_neg,← sub_sub,← sub_smul,mul_comm σ.val,← mul_sub]
  change Price _ (d - σ.val) at r
  zprice [r.sub_symm,hb,hx'.stereo_exact,sphere_price n]

lemma leg_trim (hx : χ ∈ lane S.w) (σ θ t n) {v} (hv : Price 4000 v) :
    Trim 4000 σ χ n.val (S.on g θ t χ n) (trial σ χ n.val (normal S.G σ θ χ n) v) :=
  trial_trim (h.clear hx) n.prop (by norm_num)
    ((h.shield_pair θ t n hx).diff.mono (by price []))
    ((h.normal_blank hx σ θ n).mono (by price []))
    (by zprice [(h.clear hx).cost_price,Price.zero.ktx hv])

lemma near_root (hx : χ ∈ near S.w) (σ θ t n) {v} (hv : Price 4000 v) :
    Price (s 490)
      (root σ χ n.val (S.on g θ t χ n) (trial σ χ n.val (normal S.G σ θ χ n) v) -
       root σ χ n.val (shield χ n.val + chip π.g S.Q χ n.val)
         (trial σ χ n.val (blank σ χ n.val) v)) := by
  have hx' := near_lane h.width hx
  apply Price.sub_symm
  refine ((h.leg_trim hx' σ θ t n hv).root_compare (near_cost h.width hx)
    (by price []) (h.near_chip θ t n hx).sub_symm ?_).mono (by price [])
  rw [trial,trial,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  exact (h.normal_blank hx' σ θ n).sub_symm.mono (by price [])

lemma residual_face (hx : χ ∈ lane S.w) (σ θ n) :
    Price (s 425)
      (bil (S.on g₀ θ (S.G.face σ θ χ n) χ n)
        (normal S.G σ θ χ n) (normal S.G σ θ χ n) / cost χ) := by
  have d := h.defect σ θ χ n hx
  rw [WGeo.Glass.residual,WGeo.Glass.defect,(h.clear hx).radius] at d
  rw [bil,normal,Matrix.mulVec_neg,dotProduct_neg,neg_dotProduct,neg_neg,Stage.on,pt]
  zprice [d,(h.clear hx).cost_low]

omit h in
def reference (S : Stage) (g₀ g : Lab.LabTen) (χ : K) :=
  (stereo χ / 2) • S.stain g₀ g 0 0 χ pole

lemma reference_price (hx : χ ∈ far S.P) : Price 0 (reference S g₀ g χ) := by
  rw [reference]
  zprice [h.light 0 0 χ pole hx,(clear_far h.tier hx).stereo_exact]

lemma stain_spin (hx : χ ∈ far S.P) (θ t n) {O}
    (o : Ortho O) (d : O.det = 1) (e : O *ᵥ pole.val = n.val) :
    Pair (s 425) ((cost χ)⁻¹ • (S.on g θ t χ n - S.on g₀ θ t χ n))
      (spin O (reference S g₀ g χ)) := by
  have k := clear_far h.tier hx
  refine Pair.of_right (by price []) ?_ ?_
  · rw [reference,spin, Matrix.mul_smul, Matrix.smul_mul,k.cost_eq, inv_div,
      ← div_div,div_inv_eq_mul,← smul_smul,← smul_sub]
    have w := h.uniform _ hx 0 0 pole θ t n O o.tm d e
    unfold Stage.stain at *
    zprice [w,k.stereo_exact]
  · rw [spin]
    zprice [o.larger.price,h.reference_price hx]

lemma stain_face (hx : χ ∈ far S.P) (σ) {q} (hq : Price 0 q) (θ n) {O}
    (o : Ortho O) (d : O.det = 1) (e : O *ᵥ pole.val = n.val) :
    Pair (s 425)
      ((cost χ)⁻¹ • (S.pull g σ pitch q θ χ n - S.on g₀ θ (S.G.face σ θ χ n) χ n))
      (spin O (reference S g₀ g χ)) := by
  have f := h.stain_spin hx θ (S.G.face σ θ χ n + pitch * q) n o d e
  refine Pair.trans (Pair.of_right (by price []) ?_ f.left) f
  rw [Stage.pull,← smul_sub,sub_sub_sub_cancel_left]
  have x := far_lane h.tier h.width hx
  have w := h.diff σ q hq θ χ n x
  rw [Stage.pull] at w
  zprice [w,(h.clear x).cost_low]

lemma far_root (hx : χ ∈ far S.P) (σ) {q} (hq : Price 0 q) (θ n) {v} (hv : Price 0 v)
    (ht : v ⬝ᵥ n.val = 0) (gs : (S.pull g σ pitch q θ χ n).IsSymm) :
    Pair (s 425)
      (root σ χ n.val (S.pull g σ pitch q θ χ n)
        (trial σ χ n.val (normal S.G σ θ χ n) v))
      (imprint σ χ pole.val (reference S g₀ g χ)) := by
  obtain ⟨O,o,d,e⟩ := rotate n
  rw [← imprint_frame o,e]
  have x := far_lane h.tier h.width hx
  have a := (h.normal_blank x σ θ n).mono (show (s 425:ℝ) ≤ s 570 by price [])
  have b := (far_shield h.tier hx n.prop).symm
  have k := h.clear x
  refine imprint_pair ?_ gs ?_ ?_ (h.stain_face hx σ hq θ n o d e)
    (h.residual_face x σ θ n) hv ht
  · exact trial_trim k n.prop (by price [])
      ((h.far_shield_pair _ _ _ hx).diff.mono (by price [])) a
      (by zprice [far_cost h.tier hx,Price.zero.ktx hv])
  · exact ((Pair.of_right (by price []) ((h.cloud₀ _ _ n x).mono (by price []))
      b.left).trans b).mono (by price [])
  · refine Pair.of_right (by price []) (a.sub_trans ?_) (k.blade_price n.prop σ)
    rw [k.blade_eq,sub_sub_cancel]
    zprice [far_cost h.tier hx,k.delay_price σ,k.stick_price n.prop]

end Armed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
