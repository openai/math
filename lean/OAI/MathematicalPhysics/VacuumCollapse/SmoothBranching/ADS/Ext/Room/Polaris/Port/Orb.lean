module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Wick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Schwarzschild in the polar chart

The reference value of the metric and Christoffels on the photon
cylinder. We include some algebra of the cylinder used both in
extracting the two moments and in the jump calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

open EE.Spot

abbrev V := KV 4
abbrev M := KMat 4 4

def jac (b) := Jac (embed b)
def pull (b : Bool) (g : Field4) : Field4 := fun y =>
  (jac b y)ᵀ * g (embed b y) * jac b y

def schwarz (b : Bool) := pull b (KerrK.bl 0)

section
omit [Zoom]
abbrev up : Fin 3 → Fin 4 := Fin.castSucc

@[elab_as_elim] theorem lastCases {P : Fin 4 → Prop} (i)
    (first : ∀ j, P (up j)) (last : P 3) : P i :=
  Fin.lastCases last first i

theorem sum4 {A : Type} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i, f i = (∑ i, f (up i)) + f 3 :=
  Fin.sum_univ_castSucc _

theorem up_ne (i) : up i ≠ 3 := by fin_cases i <;> decide

end

def axis {n} (i : Fin n) : KV n := Pi.single i 1

@[simp] theorem axis_self {n} (i : Fin n) : axis i i = 1 := Pi.single_eq_same _ _
theorem axis_ne {n} {i j : Fin n} (h : i ≠ j) : axis i j = 0 := Pi.single_eq_of_ne (Ne.symm h) _

theorem dot_axis {n} (v : KV n) (i) : v ⬝ᵥ axis i = v i := by simp [axis]
theorem axis_dot {n} (v : KV n) (i) : axis i ⬝ᵥ v = v i := by simp [axis]

theorem mulVec_axis {n m} (A : KMat m n) (i j) :
    (A *ᵥ axis i) j = A j i := dot_axis ..

theorem entry {n m} (A : KMat m n) (i j) :
    axis i ⬝ᵥ A *ᵥ axis j = A i j := by rw [axis_dot, mulVec_axis]

def leg (i : Fin 3) := ksp (axis i)
def clock (i : Fin 3) := axis i 0

@[simp] theorem leg_zero : leg 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem leg_succ (i : Fin 2) : leg i.succ = axis i := by
  ext j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem clock_zero : clock 0 = 1 := rfl
@[simp] theorem clock_succ (i : Fin 2) : clock i.succ = 0 := by fin_cases i <;> rfl

theorem axis_up (i j) : axis (up i) (up j) = axis i j := by
  fin_cases i <;> fin_cases j <;> rfl
theorem axis_clock (i) : axis (up i) 0 = clock i := axis_up i 0
theorem axis_last (i) : axis (up i) 3 = 0 := axis_ne (up_ne i)
theorem ray_up (i) : ray (up i) = 0 := Pi.single_eq_of_ne (up_ne i) _

theorem q_axis (i) : q (axis (up i)) = leg i := by
  ext j; fin_cases j <;> fin_cases i <;> rfl

theorem q_ray : q ray = 0 := by ext j; fin_cases j <;> rfl

def scale (x : KV 2) := (Two.den x)⁻¹

/-- Spatial part of gamma. -/
def round (x : KV 2) (i j : Fin 3) :=
  scale x * (leg i ⬝ᵥ leg j) - scale x ^ 2 * (x ⬝ᵥ leg i) * (x ⬝ᵥ leg j)

theorem round_symm (x) (i j) : round x i j = round x j i := by
  rw [round, round, dotProduct_comm (leg i)]
  ring

theorem beta (x i) : Two.beta x i = -scale x * (x ⬝ᵥ leg i) := by
  cases i using Fin.cases <;> simp [Two.beta, dot_axis, scale]

theorem gamma (x i j) :
    Two.gamma x i j = round x i j - clock i * clock j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals simp [Two.gamma, round, dot_axis]
  next i j =>
    simp only [scale, axis, Pi.single_apply, eq_comm]
    ring

theorem gamma_symm (x) : (Two.gamma x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gamma, gamma, round_symm, mul_comm]

def mute (X : KV 3) := ktx 0 (ksp X)

theorem mute_if (X i) : mute X i = if i = 0 then 0 else X i := by
  cases i using Fin.cases <;> simp [mute, ksp]

theorem round_mute (x k i) :
    (if i = 0 then 0 else Two.gamma x k i) = round x k i := by
  cases i using Fin.cases <;> simp [gamma, round]

/-- The tangential part of the connection coefficient. -/
def conn (x : KV 2) (k i j : Fin 3) : K :=
  Two.beta x i * mute (axis k) j + Two.beta x j * mute (axis k) i

theorem sum_mute (X : KV 3) (j) :
    ∑ k, X k * mute (axis k) j = mute X j := by
  simp only [mute_if, axis, Pi.single_apply]
  split <;> simp

theorem contract_conn (x) (X : KV 3) (i j) :
    ∑ k, X k * conn x k i j =
      Two.beta x i * mute X j + Two.beta x j * mute X i := by
  rw [← sum_mute X j, ← sum_mute X i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [conn]
  ring

theorem lower_conn (x k i j) :
    ∑ l, Two.gamma x k l * conn x l i j =
      Two.beta x i * round x k j + Two.beta x j * round x k i := by
  rw [contract_conn, mute_if, mute_if, round_mute, round_mute]

@[simp] theorem conn_zero (x i j) : conn x 0 i j = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [conn, mute_if, axis]

section

variable {A : Type} [Add A] [SMul K A] {y v : A}
  {x : A → KV 2}

theorem has_dot {x' : A → KV 2} {u w} (h : HasDifZ x y v u) (h' : HasDifZ x' y v w) :
    HasDifZ (fun z => x z ⬝ᵥ x' z) y v (u ⬝ᵥ x' y + x y ⬝ᵥ w) := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact .sum fun i _ => (h.apply i).mul (h'.apply i)

theorem has_scale {i} (h : HasDifZ x y v (leg i)) :
    HasDifZ (fun z => scale (x z)) y v (2 * Two.beta (x y) i * scale (x y)) := by
  convert! ((HasDifZ.const 1).add (has_dot h h)).inv (Gnomon.den_pos _).ne' using 1
  rw [beta, dotProduct_comm (leg i)]
  simp only [scale, Two.den, div_eq_mul_inv, ← inv_pow]
  ring

/-- Derivative of `round` in direction `leg k`. -/
def change (x : KV 2) (k i j : Fin 3) :=
  2 * Two.beta x k * round x i j +
  Two.beta x i * round x k j +
  Two.beta x j * round x k i

@[simp] theorem change_zero (x i j) : change x 0 i j = 0 := by
  simp [change, beta, round]

theorem has_round {k} (h : HasDifZ x y v (leg k)) (i j) :
    HasDifZ (fun z => round (x z) i j) y v (change (x y) k i j) := by
  convert! ((has_scale h).mul (.const (leg i ⬝ᵥ leg j))).sub
    ((((has_scale h).pow 2).mul (has_dot h (.const (leg i)))).mul
      (has_dot h (.const (leg j)))) using 1
  simp only [change, beta, round, dotProduct_zero]
  ring

end

theorem has_q (y v) : HasDifZ q y v (q v) :=
  hasDifZ_pi_iff.mpr fun _ => HasDifZ.id.apply _

/-! ### Metric calculation -/

theorem eta_pair (u v : V) :
    u ⬝ᵥ keta 4 *ᵥ v = -(u 0 * v 0) + ksp u ⬝ᵥ ksp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [keta, Matrix.mulVec_diagonal, ksp, dotProduct]

theorem square_pair (w u v : V) :
    u ⬝ᵥ KerrK.square w *ᵥ v = (w ⬝ᵥ u) * (w ⬝ᵥ v) := by
  rw [KerrK.square, Matrix.vecMulVec_mulVec, dotProduct_comm w u]
  simp [mul_comm]

theorem dt_pair (u : V) : AxK.dt ⬝ᵥ u = u 0 := by
  simp [AxK.dt, dotProduct, Fin.sum_univ_succ]

theorem dr_pair (p u : V) :
    AxK.dr p ⬝ᵥ u = (AxK.srad p)⁻¹ * (ksp p ⬝ᵥ ksp u) := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [AxK.dr, ksp, dotProduct, Finset.mul_sum, mul_assoc]

theorem spatial_isom (b) (u v : V) :
    ksp (isom b u) ⬝ᵥ ksp (isom b v) = ksp u ⬝ᵥ ksp v := by
  cases b
  · rfl
  simp [isom, AxK.rev, ksp, dotProduct, Fin.sum_univ_succ]

def flat (v : KV 2) := vec3 (v 0) (v 1) 0

theorem flat_pair (u v) : flat u ⬝ᵥ flat v = u ⬝ᵥ v := by
  simp [flat, dotProduct, Fin.sum_univ_succ]

theorem unit_flat (x v) : unit x ⬝ᵥ flat v = factor x * (x ⬝ᵥ v) := by
  rw [unit, smul_dotProduct]
  simp [flat, dotProduct, Fin.sum_univ_succ]

theorem dUnit_expr (x v) :
    dUnit x v = factor x • flat v - ((factor x) ^ 2 * (x ⬝ᵥ v)) • unit x := rfl

theorem unit_normal (x v) : unit x ⬝ᵥ dUnit x v = 0 := by
  rw [dUnit_expr, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    unit_flat, Gnomon.dot_unit]
  simp only [smul_eq_mul]
  ring

theorem dUnit_pair (x v w) :
    dUnit x v ⬝ᵥ dUnit x w =
      scale x * (v ⬝ᵥ w) - (scale x) ^ 2 * (x ⬝ᵥ v) * (x ⬝ᵥ w) := by
  rw [dUnit_expr, sub_dotProduct, smul_dotProduct, smul_dotProduct, unit_normal,
    dUnit_expr, dotProduct_sub, dotProduct_smul, dotProduct_smul, flat_pair,
    dotProduct_comm (flat v), unit_flat,
    ← show factor x ^ 2 = scale x from Gnomon.factor_sq x]
  simp only [smul_eq_mul]
  ring

theorem spatial_gram (b) (y v w : V) :
    ksp (dEmbed b y v) ⬝ᵥ ksp (dEmbed b y w) =
      v 3 * w 3 + y 3 ^ 2 * (dUnit (q y) (q v) ⬝ᵥ dUnit (q y) (q w)) := by
  rw [dEmbed, dEmbed, spatial_isom, ksp_ktx, ksp_ktx]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    Gnomon.dot_unit, smul_eq_mul, unit_normal]
  rw [dotProduct_comm _ (unit _), unit_normal]
  ring

theorem clock_gram (b) (y v w : V) :
    dEmbed b y v 0 * dEmbed b y w 0 = 27 * v 0 * w 0 := by
  rw [dEmbed, dEmbed, Gnomon.isom_zero, Gnomon.isom_zero,
    ktx_zero, ktx_zero]
  have h : (sign b) ^ 2 = 1 := by cases b <;> norm_num [sign]
  calc _ = (sign b) ^ 2 * (K.sqrt 27) ^ 2 * v 0 * w 0 := by ring
       _ = _ := by rw [h, one_mul, K.sq_sqrt (by norm_num)]

theorem radial_gram [AxK.Theory] (b) {y : V} (k : 0 < y 3) (v) :
    AxK.dr (embed b y) ⬝ᵥ dEmbed b y v = v 3 := by
  rw [dr_pair, Gnomon.srad_embed b k.le, embed, dEmbed, spatial_isom,
    ksp_ktx, ksp_ktx, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Gnomon.dot_unit, unit_normal]
  simp [k.ne']

def clockCoef (r : K) := 27 * (-1 + 2 / r)

section

variable [AxK.Theory] [ArcTheory] [KerrK.Theory] (b : Bool) {y : V} (k : 2 < y 3)
include k

theorem schwarz_pair (v w : V) :
    v ⬝ᵥ schwarz b y *ᵥ w =
      clockCoef (y 3) * v 0 * w 0 +
      y 3 ^ 2 * (dUnit (q y) (q v) ⬝ᵥ dUnit (q y) (q w)) +
      (1 + 2 / (y 3 - 2)) * v 3 * w 3 := by
  have pos : 0 < y 3 := lt_trans (by norm_num) k
  have r := Gnomon.srad_embed b pos.le
  rw [schwarz, pull, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, jac,
    Gnomon.jac_embed, Gnomon.jac_embed, KerrK.bl_zero (r.symm ▸ k), r,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, square_pair, square_pair,
    dt_pair, dt_pair, radial_gram b pos, radial_gram b pos, eta_pair, clock_gram, spatial_gram]
  simp only [smul_eq_mul, clockCoef]
  ring

theorem schwarz_tt (i j) :
    schwarz b y (up i) (up j) = clockCoef (y 3) * clock i * clock j + y 3 ^ 2 * round (q y) i j := by
  rw [← entry (schwarz b y), schwarz_pair b k, axis_last, mul_zero, zero_mul, add_zero,
    axis_clock, axis_clock, dUnit_pair, q_axis, q_axis]
  rfl

theorem schwarz_tn (i) : schwarz b y (up i) 3 = 0 := by
  rw [← entry (schwarz b y), schwarz_pair b k, axis_last, dUnit_pair,
    show axis (3 : Fin 4) = ray from rfl, q_ray, show ray 0 = 0 from rfl]
  simp

theorem schwarz_nt (i) : schwarz b y 3 (up i) = 0 := by
  rw [← entry (schwarz b y), schwarz_pair b k, axis_last, dUnit_pair,
    show axis (3 : Fin 4) = ray from rfl, q_ray, show ray 0 = 0 from rfl]
  simp

theorem schwarz_nn : schwarz b y 3 3 = 1 + 2 / (y 3 - 2) := by
  rw [← entry (schwarz b y), schwarz_pair b k, dUnit_pair,
    show axis (3 : Fin 4) = ray from rfl, q_ray, show ray 0 = 0 from rfl]
  simp

omit [ArcTheory] in
theorem det_schwarz : (schwarz b y).det = -((jac b y).det ^ 2) := by
  have r := Gnomon.srad_embed b (show 0 ≤ y 3 by karith [k])
  have nz : y 3 ≠ 0 := by karith [k]
  have m : (0, embed b y) ∈ KerrK.outer :=
    ⟨show |(0 : K)| < 1 by norm_num, by simpa only [KerrK.rplus_zero, r]⟩
  rw [schwarz, pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    KerrK.det_bl m]
  simp [KerrK.sigma, r, nz, pow_two]

end

/-! ### At the photon cylinder -/

def heart (x : KV 2) := pt 0 x 3

/-- Metric at photon cylinder (with last row/column). -/
def shell (x : KV 2) := schwarz false (heart x)

/-- Corresponding volume coefficient. -/
def volt (x : KV 2) := 9 * K.sqrt 27 * Two.vol x

theorem q_heart (x) : q (heart x) = x := q_pt ..
theorem r_heart (x) : heart x 3 = 3 := rfl
theorem k_heart (x) : 2 < heart x 3 := by rw [r_heart]; norm_num
theorem cylinder {y : V} (k : y 3 = 3) : 2 < y 3 := by rw [k]; norm_num

variable [AxK.Theory] [ArcTheory] [KerrK.Theory]

theorem shell_tt (x i j) : shell x (up i) (up j) = 9 * Two.gamma x i j := by
  rw [shell, schwarz_tt _ (k_heart _), r_heart, q_heart, gamma, clockCoef]
  ring

theorem shell_tn (x i) : shell x (up i) 3 = 0 := schwarz_tn _ (k_heart _) _
theorem shell_nt (x i) : shell x 3 (up i) = 0 := schwarz_nt _ (k_heart _) _

theorem shell_nn (x) : shell x 3 3 = 3 := by
  rw [shell, schwarz_nn _ (k_heart _), r_heart]; norm_num

theorem schwarz_center (b) {y : V} (k : y 3 = 3) :
    schwarz b y = shell (q y) := by
  have w := cylinder k
  ext l m
  induction l using lastCases <;> induction m using lastCases
  · rw [schwarz_tt _ w, shell_tt, k, gamma, clockCoef]; ring
  · rw [schwarz_tn _ w, shell_tn]
  · rw [schwarz_nt _ w, shell_nt]
  · rw [schwarz_nn _ w, shell_nn, k]; norm_num

theorem shell_symm (x) : (shell x).IsSymm := by
  ext l m
  rw [Matrix.transpose_apply]
  induction l using lastCases <;> induction m using lastCases
  · rw [shell_tt, shell_tt, (gamma_symm _).apply]
  · rw [shell_nt, shell_tn]
  · rw [shell_nt, shell_tn]
  · rfl

theorem shell_det (x) : (shell x).det = -((volt x) ^ 2) := by
  rw [shell, det_schwarz _ (k_heart _), jac, Gnomon.det_embed, r_heart, q_heart,
    volt, show Two.vol x = (factor x) ^ 3 from rfl, show sign false = 1 from rfl]
  ring

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]

theorem vol_pos (x) : 0 < Two.vol x := pow_pos (Gnomon.factor_pos x) _

theorem volt_pos (x) : 0 < volt x :=
  mul_pos (mul_pos (by norm_num) (K.sqrt_pos.mpr (by norm_num))) (vol_pos x)
end

theorem shell_det_ne (x) : (shell x).det ≠ 0 := by
  rw [shell_det]
  exact neg_ne_zero.mpr (pow_ne_zero _ (volt_pos x).ne')

theorem shell_rt (x) : rt (shell x).det = volt x := by
  rw [shell_det]
  change K.sqrt |-_| = _
  rw [abs_neg, abs_of_nonneg (sq_nonneg _), K.sqrt_sq (volt_pos x).le]

theorem shell_solve (x) {v w : V} (eq : shell x *ᵥ w = v) :
    (shell x)⁻¹ *ᵥ v = w := by
  rw [← eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (shell_det_ne _).isUnit,
    Matrix.one_mulVec]

theorem shell_ray (x) : shell x *ᵥ ray = (3 : K) • ray := by
  ext i
  rw [show ray = axis (3 : Fin 4) from rfl, mulVec_axis, Pi.smul_apply, smul_eq_mul]
  induction i using lastCases
  · rw [shell_tn, axis_ne (up_ne _).symm, mul_zero]
  · rw [shell_nn, axis_self, mul_one]

theorem shell_inverse_ray (x) : (shell x)⁻¹ *ᵥ ray = (1 / 3 : K) • ray := by
  apply shell_solve
  rw [Matrix.mulVec_smul, shell_ray, smul_smul, show (1 / 3 : K) * 3 = 1 from by norm_num,
    one_smul]

theorem sq_shell (x) : Radial.Strip.sq (shell x) ray = 1 / 3 := by
  rw [Radial.Strip.sq, shell_inverse_ray, dotProduct_smul,
    show ray = axis (3 : Fin 4) from rfl, dot_axis, axis_self, smul_eq_mul, mul_one]

/-! ### Connection -/

open Filter

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]

variable {y : V} (k : y 3 = 3)
include k

theorem eventually_exterior : ∀ᶠ z in nhdsZ y, 2 < z 3 := by
  apply mem_nhdsZ.mpr
  refine ⟨0, ?_⟩
  intro z nz
  have hy := StdPos.one.exceeds ((show High 0 (z - y) from nz).apply 3)
  rw [Pi.sub_apply, k] at hy
  change 2 < z 3
  karith [(abs_lt.mp hy).1]

theorem has_clockCoef (v : V) :
    HasDifZ (fun z => clockCoef (z 3)) y v (-6 * v 3) := by
  have H := HasDifZ.id (x := y) (v := v) |>.apply 3
  convert! (HasDifZ.const 27).mul ((HasDifZ.const (-1)).add
    ((HasDifZ.const 2).div H (by rw [k]; norm_num))) using 1
  rw [k]
  ring

end

section

variable (b : Bool) {y : V} (k : y 3 = 3)
include k

theorem schwarz_dif {l : Fin 4} {a} (m : q (axis l) = leg a) (i j) :
    dm (schwarz b) y l (up i) (up j) =
      6 * axis l 3 * Two.gamma (q y) i j + 9 * change (q y) a i j := by
  have dq := m ▸ has_q y (axis l)
  have sq := ((HasDifZ.id (x := y) (v := axis l)).apply 3).pow 2
  have g := ((((has_clockCoef k (axis l)).mul (.const (clock i))).mul (.const (clock j))).add
    (sq.mul (has_round dq i j))).congr
    (g := fun z => schwarz b z (up i) (up j))
    ((eventually_exterior k).mono fun _ h => (schwarz_tt b h i j).symm)
  apply g.difZ.trans
  rw [gamma, k]
  ring

theorem schwarz_dif_t (a i j) :
    dm (schwarz b) y (up a) (up i) (up j) = 9 * change (q y) a i j := by
  rw [schwarz_dif b k (q_axis _), axis_last, mul_zero, zero_mul, zero_add]

theorem schwarz_dif_n (i j) :
    dm (schwarz b) y 3 (up i) (up j) = 6 * Two.gamma (q y) i j := by
  have s : q (axis (3 : Fin 4)) = leg 0 := q_ray.trans leg_zero.symm
  rw [schwarz_dif b k s, axis_self, mul_one, change_zero, mul_zero, add_zero]

theorem schwarz_dif_tn (l i) :
    dm (schwarz b) y l (up i) 3 = 0 :=
  ((HasDifZ.const (x := y) (v := axis l) 0).congr
    (g := fun z => schwarz b z (up i) 3)
    ((eventually_exterior k).mono fun _ h => (schwarz_tn b h i).symm)).difZ

end

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]

theorem half : (EE.half : K) = 1 / 2 := by rw [EE.half, map_inv₀, map_ofNat, one_div]

def stack (v : KV 3) (s : K) : V := Fin.snoc v s

@[simp] theorem stack_up (v s i) : stack v s (up i) = v i := Fin.snoc_castSucc ..
@[simp] theorem stack_last (v s) : stack v s 3 = s := Fin.snoc_last ..

/-- Γ on two tangential indices: the radial slot gives −γ itself. -/
def astral (x : KV 2) (i j : Fin 3) : V :=
  stack (fun l => conn x l i j) (-Two.gamma x i j)

theorem astral_up (x i j l) : astral x i j (up l) = conn x l i j := stack_up ..
theorem astral_last (x i j) : astral x i j 3 = -Two.gamma x i j := stack_last ..

def comb (g : Field4) (y : V) (i j : Fin 3) : V := fun l =>
  (1 / 2) * (dm g y (up i) (up j) l + dm g y (up j) (up i) l - dm g y l (up i) (up j))

theorem christ_comb (g y l i j) :
    christ g y l (up i) (up j) = ((g y)⁻¹ *ᵥ comb g y i j) l := by
  rw [christ, EE.christ, half, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end

theorem christ_schwarz (b) {y} (k : y 3 = 3) (l i j) :
    christ (schwarz b) y l (up i) (up j) = astral (q y) i j l := by
  rw [christ_comb, schwarz_center b k]
  refine congrFun (shell_solve _ ?_) l
  ext a
  rw [comb, Matrix.mulVec, dotProduct, sum4]
  induction a using lastCases
  case first a =>
    simp only [shell_tn, shell_tt, zero_mul, add_zero, astral_up, schwarz_dif_t b k]
    simp only [mul_assoc (9 : K), ← Finset.mul_sum, lower_conn, change,
      round_symm]
    ring
  case last =>
    simp only [shell_nt, shell_nn, zero_mul, Finset.sum_const_zero, zero_add,
      astral_last, schwarz_dif_tn b k, schwarz_dif_n b k]
    ring

/-! ### Limiting impulse -/

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]

/-- The lowered density with trace correction. -/
def reverse (g : M) : M →ₗ[K] M where
  toFun f := EE.raise g f - (EE.half * EE.pair g f) • g
  map_add' u v := by
    rw [EE.raise_add, EE.pair_add, mul_add, add_smul, add_sub_add_comm]
  map_smul' c f := by
    rw [EE.raise_smul, EE.pair_smul, mul_left_comm _ c]
    simp [smul_sub, mul_smul]

theorem reverse_apply (g f) :
    reverse g f = EE.raise g f - (EE.half * EE.pair g f) • g := rfl

theorem strike_form {g : M} (s : g.IsSymm) (h : g.det ≠ 0) (f d c) :
    strike g f d c = (Radial.Strip.sq g c)⁻¹ •
      ((rt g.det)⁻¹ • reverse g f + EE.sym c d) := by
  have : EE.raise g g⁻¹ = g := by rw [EE.raise, Matrix.mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  rw [strike, EE.rev, EE.pair_raise s, this, EE.raise_neg, EE.pair_neg,
    mul_neg, neg_smul, neg_smul, reverse_apply]
  rw [neg_sub_neg, smul_sub, neg_sub, smul_sub]

def shellLoad (x : KV 2) : M →ₗ[K] M :=
  (3 * (volt x)⁻¹) • reverse (shell x)

def sinew (d : V) := (3 : K) • EE.sym ray d

/-- The cylinder impulse for a density error and gauge target. Consists
of a `shellLoad` (from trace reversal of the error) and `sinew`
(freedom in normal slots only, employed for the gauge). -/
def pulse (x : KV 2) (f : M) (d : V) :=
  shellLoad x f + sinew d

theorem sym_apply (d c : V) (i j) : EE.sym d c i j = d i * c j + c i * d j := rfl

theorem sym_symm (d c) : (EE.sym (d : V) c).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, sym_apply, sym_apply]; ring

theorem sinew_tt (d i j) : sinew d (up i) (up j) = 0 := by
  simp [sinew, sym_apply, ray_up]

theorem sinew_add (u v) : sinew (u + v) = sinew u + sinew v := by
  ext i j; simp [sinew, sym_apply]; ring

theorem pulse_gauge (x f d w) :
    pulse x f (d + w) = pulse x f d + sinew w := by
  rw [pulse, sinew_add, ← add_assoc]; rfl

theorem pulse_zero (x) : pulse x 0 0 = 0 := by
  rw [pulse, map_zero, zero_add]
  simpa only [add_zero, left_eq_add] using sinew_add 0 0

/-- Reading the normal slots for an additional gauge target. -/
def tension (f : M) : V := fun i =>
  (if i = 3 then 1 / 6 else 1 / 3) * f 3 i

theorem sinew_tension (f j) : sinew (tension f) 3 j = f 3 j := by
  rw [sinew, Matrix.smul_apply, smul_eq_mul, sym_apply, ray_three]
  induction j using lastCases
  · simp [ray_up, tension, up_ne]
  · simp [tension]; ring

theorem pulse_tang (x f d) :
    Pier.tang (pulse x f d) = Pier.tang (shellLoad x f) := by
  ext i j
  change _ + sinew d (up i) (up j) = _
  rw [sinew_tt, add_zero]
  rfl

def matchFactor := 27 / K.sqrt 27

/-- Coefficient of gamma from the trace correction. -/
def tracePart (x : KV 2) (f : M) :=
  -(27 * (volt x)⁻¹ * (EE.half * EE.pair (shell x) f))

end

theorem strike_shell (x f d) :
    strike (shell x) f d ray = pulse x f d := by
  rw [strike_form (shell_symm _) (shell_det_ne _), shell_rt, sq_shell, pulse,
    show (1 / 3 : K)⁻¹ = 3 by norm_num, smul_add, smul_smul]
  rfl

theorem pulse_symm (x) {f : M} (s : f.IsSymm) (d) : (pulse x f d).IsSymm := by
  refine Matrix.IsSymm.add ?_ ((sym_symm _ _).smul _)
  rw [shellLoad, LinearMap.smul_apply, reverse_apply]
  exact ((EE.raise_isSymm (shell_symm _) s).sub ((shell_symm x).smul _)).smul _

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]
open Pier (tang)

def tangential : M →ₗ[K] KMat 3 3 where
  toFun := tang
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tang_add (g f) : tang (g + f) = tang g + tang f := rfl
theorem tang_sub (g f) : tang (g - f) = tang g - tang f := rfl
theorem tang_smul (a : K) (g) : tang (a • g) = a • tang g := rfl
theorem tang_entry (g i j) : tang g i j = g (up i) (up j) := rfl

theorem tang_mul (g f) (h : ∀ i j, g (up i) 3 * f 3 (up j) = 0) :
    tang (g * f) = tang g * tang f := by
  ext i j
  rw [tang_entry, Matrix.mul_apply, sum4, h, add_zero]
  rfl

end

open Pier (tang)

theorem tang_raise (x f) :
    tang (EE.raise (shell x) f) =
      (81 : K) • (Two.gamma x * tang f * Two.gamma x) := by
  have v : tang (shell x) = (9 : K) • Two.gamma x := Matrix.ext (shell_tt x)
  rw [EE.raise, tang_mul, tang_mul, v, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, show (9 : K) * 9 = 81 by norm_num]
  · simp [shell_tn]
  · simp [shell_nt]

theorem tang_shellLoad (x f) :
    tang (shellLoad x f) = matchFactor • Two.lower x (tang f) +
      tracePart x f • Two.gamma x := by
  rw [shellLoad, LinearMap.smul_apply, reverse_apply, tang_smul, tang_sub, tang_raise, tang_smul]
  ext i j
  simp only [Two.lower, Matrix.smul_apply, Matrix.sub_apply, tang_entry, shell_tt, Matrix.add_apply,
    smul_eq_mul, tracePart, matchFactor, volt, mul_inv_rev]
  ring

/-! ### Bounds at the reference cylinder -/

section
omit [AxK.Theory] [ArcTheory] [KerrK.Theory]

variable {p : ℝ}

theorem mulL {u v : K} (h : Price 0 u) (g : Price p v) : Price p (u * v) := by
  simpa only [zero_add] using h.mul g
theorem mulR {u v : K} (h : Price p u) (g : Price 0 v) : Price p (u * v) := by
  simpa only [add_zero] using h.mul g

section
variable {A : Type} [Prices A] [SMul K A] [PriceSMul K A] {u : K} {v : A}

theorem smulL (h : Price 0 u) (g : Price p v) : Price p (u • v) := by
  simpa only [zero_add] using h.smul g
theorem smulR (h : Price p u) (g : Price 0 v) : Price p (u • v) := by
  simpa only [add_zero] using h.smul g
end

section
variable {m n l : ℕ} {u : KMat m n} {v : KMat n l}

theorem matL (h : Price 0 u) (g : Price p v) : Price p (u * v) := by
  simpa only [zero_add] using h.matMul g
theorem matR (h : Price p u) (g : Price 0 v) : Price p (u * v) := by
  simpa only [add_zero] using h.matMul g
end

theorem price_dot {n} {u v : KV n} (h : Price p u) (g : Price 0 v) : Price p (u ⬝ᵥ v) :=
  Price.sum fun i _ => mulR (h.apply i) (g.apply i)

theorem price_axis {n} (i : Fin n) : Price 0 (axis i) := Gnomon.price_single _

theorem price_leg (i) : Price 0 (leg i) :=
  price_pi_iff.mpr fun _ => (price_axis i).apply _

theorem price_clock (i) : Price 0 (clock i) := (price_axis i).apply _

theorem cost_nat (n : ℕ) [n.AtLeastTwo] : ExactPrice 0 (OfNat.ofNat n : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := OfNat.ofNat n) Nat.ofNat_pos.ne'

theorem price_frac (n : ℕ) [n.AtLeastTwo] : Price 0 (1 / OfNat.ofNat n : K) := by
  simpa only [sub_zero] using Price.one.div (cost_nat n).low

theorem price_half : Price 0 (EE.half : K) := half.symm ▸ price_frac _

theorem price_tang {f} (k : Price p f) : Price p (tang f) :=
  price_matrix_iff.mpr fun _ _ => k.entry _ _

theorem price_stack {v t} (k : Price p v) (g : Price p t) : Price p (stack v t) := by
  apply price_pi_iff.mpr
  intro i
  induction i using lastCases
  · rw [stack_up]; exact k.apply _
  · rwa [stack_last]

theorem price_slots {f : M} (s : f.IsSymm) (k : Price p (tang f))
    (n : ∀ i, Price p (f i 3)) : Price p f := by
  refine price_matrix_iff.mpr ?_
  intro i j
  induction i using lastCases
  · induction j using lastCases
    · exact k.entry _ _
    · exact n _
  · rw [s.apply]
    exact n _

theorem price_tension {f} (k : Price p f) : Price p (tension f) := by
  apply price_pi_iff.mpr
  intro i
  unfold tension
  split <;> exact mulL (price_frac _) (k.entry _ _)

theorem price_after_tension {f : M} (s : f.IsSymm) (k : Price p (tang f)) :
    Price p (f - sinew (tension f)) := by
  have sy : (f - sinew (tension f)).IsSymm := s.sub ((sym_symm _ _).smul _)
  refine price_slots sy ?_ ?_
  · refine price_matrix_iff.mpr ?_
    intro i j
    rw [tang_entry, Matrix.sub_apply, sinew_tt, sub_zero]
    exact k.entry i j
  intro i
  rw [sy.apply, Matrix.sub_apply, sinew_tension, sub_self]
  exact .zero

theorem price_pair {g f : M} (k : Price 0 g) (h : Price p f) : Price p (EE.pair g f) :=
  .sum fun _ _ => .sum fun _ _ => mulL (k.entry _ _) (h.entry _ _)

theorem price_reverse {g f : M} (k : Price 0 g) (h : Price p f) :
    Price p (reverse g f) :=
  (matR (matL k h) k).sub (smulR (mulL price_half (price_pair k h)) k)

theorem price_sym {r : ℝ} {v w : V} (k : Price p v) (g : Price r w) :
    Price (p + r) (EE.sym v w) :=
  price_matrix_iff.mpr fun _ _ =>
    ((k.apply _).mul (g.apply _)).add (((g.apply _).mul (k.apply _)).mono (add_comm p r).le)

end

variable {x : KV 2} {p : ℝ}

section

omit [KerrK.Theory] [ArcTheory]

theorem price_scale (x) : Price 0 (scale x) := by
  rw [← show factor x ^ 2 = scale x from Gnomon.factor_sq _, sq]
  exact mulL (Gnomon.price_factor _) (Gnomon.price_factor _)

theorem exact_factor (k : Price 0 x) : ExactPrice 0 (factor x) :=
  ⟨Gnomon.price_factor _, Gnomon.low_factor k⟩

theorem exact_vol (k : Price 0 x) : ExactPrice 0 (Two.vol x) := by
  simpa only [mul_zero] using! (exact_factor k).pow 3

theorem exact_volt (k : Price 0 x) : ExactPrice 0 (volt x) := by
  simpa only [add_zero] using! ((cost_nat 9).mul Gnomon.root_exact).mul (exact_vol k)

theorem price_inv_volt (k : Price 0 x) : Price 0 (volt x)⁻¹ := by
  simpa using (exact_volt k).inv.price

omit [AxK.Theory] in
theorem price_matchFactor : Price 0 matchFactor := by
  simpa only [sub_zero] using! (Price.ofNat 27).div Gnomon.root_exact.low

theorem price_gamma (k : Price 0 x) : Price 0 (Two.gamma x) := by
  apply price_matrix_iff.mpr
  intro i j
  rw [gamma, round, sq]
  have s := price_scale x
  exact ((mulL s (price_dot (price_leg _) (price_leg _))).sub
    (mulL (mulL (mulL s s) (price_dot k (price_leg _))) (price_dot k (price_leg _)))).sub
    (mulL (price_clock _) (price_clock _))

theorem price_lower (k : Price 0 x) {f} (h : Price p f) : Price p (Two.lower x f) :=
  smulL (by simpa using (exact_vol k).inv.price) (matR (matL (price_gamma k) h) (price_gamma k))

end

theorem price_shell (k : Price 0 x) : Price 0 (shell x) := by
  refine price_slots (shell_symm _) ?_ ?_
  · apply price_matrix_iff.mpr
    intro i j
    rw [tang_entry, shell_tt]
    exact mulL (.ofNat _) ((price_gamma k).entry _ _)
  intro i
  induction i using lastCases
  · rw [shell_tn]; exact .zero
  · rw [shell_nn]; exact .ofNat _

theorem exact_shell_det (k : Price 0 x) : ExactPrice 0 (shell x).det := by
  rw [shell_det]
  simpa only [mul_zero] using ((exact_volt k).pow 2).neg

theorem price_tracePart (k : Price 0 x) {f} (h : Price p f) : Price p (tracePart x f) :=
  (mulL (mulL (.ofNat _) (price_inv_volt k)) (mulL price_half (price_pair (price_shell k) h))).neg

theorem price_shellLoad (k : Price 0 x) {f} (h : Price p f) : Price p (shellLoad x f) :=
  smulL (mulL (.ofNat _) (price_inv_volt k)) (price_reverse (price_shell k) h)

theorem price_pulse (k : Price 0 x) {f d} (h : Price p f) (g : Price p d) :
    Price p (pulse x f d) :=
  (price_shellLoad k h).add (smulL (.ofNat _) (by simpa only [zero_add] using price_sym price_ray g))

/-! ### Analytic dependence -/

section
omit [KerrK.Theory] [AxK.Theory] [ArcTheory]

variable {A : Type} [Arcs A] {U : Set A}

theorem hol_tang {f : A → M} (k : Hol f U) : Hol (fun x => tang (f x)) U :=
  hol_matrix_iffZ.mpr fun _ _ => Hol.entryZ k _ _

theorem hol_pair {f g : A → M} (k : Hol f U) (h : Hol g U) :
    Hol (fun x => EE.pair (f x) (g x)) U :=
  .sum fun _ _ => .sum fun _ _ => (Hol.entryZ k _ _).mul (Hol.entryZ h _ _)
end

section
omit [KerrK.Theory]

theorem hol_scale (x) : Hol scale (disc 0 x) :=
  ((Gnomon.hol_factor x).pow 2).congr (fun _ _ => Gnomon.factor_sq _)

theorem hol_gamma (x) : Hol Two.gamma (disc 0 x) := by
  have k (i) : Hol (fun z => z ⬝ᵥ leg i) (disc 0 x) :=
    .sum fun _ _ => (Hol.id.apply _).mul (.const _)
  refine hol_matrix_iffZ.mpr ?_
  intro i j
  simp only [gamma, round]
  exact (((hol_scale x).mul (.const _)).sub
    ((((hol_scale x).pow 2).mul (k i)).mul (k j))).sub (.const _)

theorem hol_volt (x) : Hol volt (disc 0 x) :=
  (Hol.const _).mul ((Gnomon.hol_factor x).pow 3)

end

theorem hol_shell (x) : Hol shell (disc 0 x) := by
  apply hol_matrix_iffZ.mpr
  intro i j
  induction i using lastCases <;> induction j using lastCases
  · simp only [shell_tt]
    exact (Hol.const _).mul (Hol.entryZ (hol_gamma x) _ _)
  all_goals
    simp only [shell_tn, shell_nt, shell_nn]
    exact .const _

section
omit [KerrK.Theory] [ArcTheory]

theorem lifts_scale : Lifts scale :=
  (Gnomon.lifts_factor.pow 2).congr (fun _ _ => Gnomon.factor_sq _)

theorem lifts_gamma : Lifts Two.gamma := by
  have k (i) : Lifts (fun z => z ⬝ᵥ leg i) :=
    .sum fun _ _ => (LiftsOn.id.apply _).mul (.const _)
  refine LiftsOn.matrix ?_
  intro i j
  simp only [gamma, round]
  exact ((lifts_scale.mul (.const _)).sub
    (((lifts_scale.pow 2).mul (k i)).mul (k j))).sub (.const _)

theorem lifts_volt : Lifts volt :=
  (LiftsOn.const _).mul (Gnomon.lifts_factor.pow 3)

end

theorem lifts_shell : Lifts shell := by
  apply LiftsOn.matrix
  intro i j
  induction i using lastCases <;> induction j using lastCases
  · simp only [shell_tt]
    exact (LiftsOn.const _).mul (lifts_gamma.entry _ _)
  all_goals
    simp only [shell_tn, shell_nt, shell_nn]
    exact .const _

/-! ### Cylinder identities for the angular operators -/

section
omit [KerrK.Theory] [AxK.Theory] [ArcTheory]

abbrev Panel := KMat 3 3

/-- The angular Christoffel term in the divergence of a density
with zero radial slots. -/
def bend (x : KV 2) (f : Panel) (l : Fin 4) : K :=
  ∑ i, ∑ j, astral x i j l * f i j

theorem bend_three (x f) : bend x f 3 = -Two.tr x f := by
  simp only [bend, astral_last, neg_mul, Finset.sum_neg_distrib]
  congr 1
  change EE.pair (Two.gamma x) f = _
  rw [EE.pair_eq_trace, (gamma_symm _).eq]
  rfl

theorem bend_zero (x f) : bend x f (up 0) = 0 := by
  simp only [bend, astral_up, conn_zero, zero_mul, Finset.sum_const_zero]

theorem bend_succ (x) {f : Panel} (s : f.IsSymm) (k : Fin 2) :
    bend x f (up k.succ) = ∑ i : Fin 2, 2 * Two.beta x i.succ * f i.succ k.succ := by
  let a := axis k.succ
  have m : mute a = axis k.succ := by
    ext i; rw [mute_if]
    split
    · subst i
      rw [axis_ne k.succ_ne_zero]
    rfl
  let h (i j) := Two.beta x i * a j * f i j
  have e (i j) : astral x i j (up k.succ) * f i j = h i j + h j i := by
    simp only [astral_up, conn, m, add_mul, h, a, s.apply j i]
  have u (i) : ∑ j, h i j = Two.beta x i * f i k.succ := by
    simp [h, a, axis, Pi.single_apply]
  calc
    _ = ∑ i, ∑ j, (h i j + h j i) := by simp only [bend, e]
    _ = (∑ i, ∑ j, h i j) + ∑ j, ∑ i, h i j := by simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i, ∑ j, h i j := by rw [two_mul, Finset.sum_comm (f := fun j i => h i j)]
    _ = _ := by
      simp_rw [u]
      rw [Fin.sum_univ_succ, show Two.beta x 0 = 0 from rfl, zero_mul, zero_add,
        Finset.mul_sum]
      simp only [mul_assoc]

/-- Unscaled angular divergence (stationary). -/
def dip (f : KV 2 → Panel) (x : KV 2) (l : Fin 3) :=
  (∑ i : Fin 2, difZ f x (axis i) i.succ l) + bend x (f x) (up l)

theorem dive_zero (f x) : Two.dive f x 0 = dip f x 0 := by
  rw [dip, bend_zero, add_zero]; rfl

end

omit [AxK.Theory] [KerrK.Theory] in
theorem dive_succ {f : KV 2 → Panel} (h : HolAt f x) (s : (f x).IsSymm) (k : Fin 2) :
    Two.dive f x k.succ = scale x * dip f x k.succ := by
  rw [dip, bend_succ _ s, ← Finset.sum_add_distrib, Finset.mul_sum, Two.dive, ktx_succ]
  apply Finset.sum_congr rfl
  intro i _
  have g := has_scale (i := i.succ) (HasDifZ.id (x := x))
  rw [leg_succ] at g
  change difZ (fun z => scale z • f z) x (axis i) i.succ k.succ = _
  rw [(g.smul (h.hasDifZ _)).difZ, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

omit [KerrK.Theory] in
theorem price_dive {f : KV 2 → Panel} (h : HolAt f x) (s : (f x).IsSymm)
    (g : ∀ i, Price p (dip f x i)) : Price p (Two.dive f x) := by
  refine price_pi_iff.mpr ?_
  intro i
  cases i using Fin.cases
  · rw [dive_zero]; exact g _
  · rw [dive_succ h s]; exact mulL (price_scale _) (g _)

/-! ### Jump identity -/

/-- Gauge variation from a covector: ∇ξ + transpose. -/
def deform (g : Field4) (ξ : V → V) : Field4 := fun y =>
  Matrix.of (nablaCov g ξ y) + (Matrix.of (nablaCov g ξ y))ᵀ

section
omit [KerrK.Theory] [AxK.Theory]

omit [ArcTheory] in
theorem deform_symm (g ξ y) : (deform g ξ y).IsSymm := by
  rw [deform, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

variable (X : KV 2 → KV 3) (c : KV 2 → K) (n : Field4)

/-- The covector chosen to implement a tangential metric jump across
the waist. `X,c` represent its moment modulo Lie and trace. `n` is
the full first moment. -/
def crown (y : V) :=
  stack ((-matchFactor) • X (q y))
    (-(1 / 2) * (matchFactor * c (q y) + tracePart (q y) (n y)))

def strain (ξ : V → V) (y : V) (i j : Fin 3) : K :=
  dv ξ y (up i) (up j) - (ξ y) ⬝ᵥ astral (q y) i j

variable {X} {y : V}

theorem strain_crown (h : HolAt X (q y)) (i j) :
    strain (crown X c n) y i j =
      -matchFactor *
        (difZ X (q y) (leg i) j -
         (Two.beta (q y) i * mute (X (q y)) j + Two.beta (q y) j * mute (X (q y)) i)) +
      crown X c n y 3 * Two.gamma (q y) i j := by
  have t (z l) : crown X c n z (up l) = -matchFactor * X (q z) l :=
    stack_up ..
  have d : dv (crown X c n) y (up i) (up j) = -matchFactor * difZ X (q y) (leg i) j := by
    rw [dv_apply]
    simp only [t]
    have a := has_q y (axis (up i))
    rw [q_axis] at a
    have s := ((HasDifZ.const (-matchFactor)).mul ((a.comp h).apply j)).difZ
    rw [zero_mul, zero_add] at s
    exact s
  rw [strain, d, dotProduct, sum4, astral_last, ← contract_conn]
  simp only [astral_up, t, mul_assoc, ← Finset.mul_sum]
  ring

/-- Tangential part of deformation using the cylinder Γ. -/
def stretch (ξ : V → V) (y : V) : Panel :=
  Matrix.of fun i j => strain ξ y i j + strain ξ y j i

theorem stretch_crown (h : HolAt X (q y)) :
    stretch (crown X c n) y =
      -matchFactor • (Two.lieCov X (q y) + c (q y) • Two.gamma (q y)) -
        tracePart (q y) (n y) • Two.gamma (q y) := by
  ext i j
  rw [stretch, Matrix.of_apply, strain_crown _ _ h, strain_crown _ _ h, crown, stack_last]
  simp only [Two.lieCov, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.transpose_apply, smul_eq_mul, mute, leg, axis]
  rw [(gamma_symm _).apply j i]
  ring

omit [ArcTheory] in
theorem stretch_error {d : ℝ} {g : Field4} {ξ : V → V} (k : Price p (ξ y))
    (gap : ∀ l i j, Price d (christ g y l (up i) (up j) - astral (q y) i j l)) :
    Price (p + d) (tang (deform g ξ y) - stretch ξ y) := by
  have w (i j) : Price (p + d) (nablaCov g ξ y (up i) (up j) - strain ξ y i j) := by
    rw [strain, nablaCov, EE.nablaCov, sub_sub_sub_cancel_left, dotProduct,
      ← neg_sub, ← Finset.sum_sub_distrib]
    refine Price.neg (.sum ?_)
    intro l _
    rw [mul_comm (christ ..), ← mul_sub]
    exact (k.apply _).mul (gap ..)
  refine price_matrix_iff.mpr ?_
  intro i j
  rw [Matrix.sub_apply, stretch, Matrix.of_apply, deform, tang_entry, Matrix.add_apply,
    add_sub_add_comm]
  exact (w i j).add (w j i)

end

theorem stretch_balance {X c} {n : Field4} {y} (h : HolAt X (q y))
    (bal : Price p (Two.lower (q y) (tang (n y)) -
      (Two.lieCov X (q y) + c (q y) • Two.gamma (q y)))) :
    Price p (stretch (crown X c n) y + tang (shellLoad (q y) (n y))) := by
  rw [stretch_crown _ _ h, tang_shellLoad, neg_smul, add_comm
    (matchFactor • Two.lower _ _), ← add_assoc, sub_add_cancel, neg_add_eq_sub,
    ← smul_sub]
  exact smulL price_matchFactor bal

theorem price_crown {X : KV 2 → KV 3} {c : KV 2 → K} {n : Field4} {y}
    (k : Price 0 (q y)) (h : Price p (X (q y))) (g : Price p (c (q y))) (w : Price p (n y)) :
    Price p (crown X c n y) :=
  price_stack (smulL price_matchFactor.neg h)
    (mulL (price_frac _).neg ((mulL price_matchFactor g).add (price_tracePart k w)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
