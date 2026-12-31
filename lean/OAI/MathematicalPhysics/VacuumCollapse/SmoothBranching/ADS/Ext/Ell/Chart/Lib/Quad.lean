module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The Wick formula

Preparatory algebra for writing Kerr in coordinates regular at the bolt.
We exhibit the quadratic form directly; the identity after rotating
time is easiest seen by varying the phase factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Kerr

variable {a : ℝ} {p y : V 4}

/-! ## Spherical splitting in Cartesian coordinates -/

def cross {𝕜 : Type} [Neg 𝕜] [Zero 𝕜] (n : Fin 3 → 𝕜) := ![-n 1, n 0, 0]

lemma split (v w : V 4) : v ⬝ᵥ w = v 0 * w 0 + sp v ⬝ᵥ sp w := by
  rw [dotProduct, Fin.sum_univ_succ]; rfl

lemma dr_sp (p v : V 4) : dr p ⬝ᵥ v = unitDir p ⬝ᵥ sp v := by
  rw [split, dr, tx_zero, zero_mul, zero_add, sp_tx]; rfl

lemma dr_dt (p : V 4) : dr p ⬝ᵥ dt = 0 := by
  rw [dotProduct_comm, dt_dotProduct]; rfl

lemma dn_dt (hp : 0 < srad p) : dn p dt = 0 := by
  have : sp dt = 0 := by funext i; fin_cases i <;> rfl
  rw [dn_eq hp, this, dr_dt, zero_smul, sub_zero, smul_zero]

lemma dr_axis (p : V 4) : dr p ⬝ᵥ axis p = 0 := by
  simp [dotProduct, Fin.sum_univ_four, axis, dr]
  change -((srad p)⁻¹ * p 1 * p 2) + (srad p)⁻¹ * p 2 * p 1 = 0
  rarith

lemma dn_axis (hp : 0 < srad p) : dn p (axis p) = cross (unitDir p) := by
  rw [dn_eq hp, dr_axis, zero_smul, sub_zero]
  funext i
  fin_cases i
  · exact mul_neg _ _
  · rfl
  · exact mul_zero _

lemma unit_sq (hp : 0 < srad p) : unitDir p ⬝ᵥ unitDir p = 1 :=
  rad_eq_one.mp (rad_unitDir hp)

lemma cross_sq (hp : 0 < srad p) :
    cross (unitDir p) ⬝ᵥ cross (unitDir p) = 1 - unitDir p 2 ^ 2 := by
  conv_rhs => lhs; rw [← unit_sq hp]
  simp [dotProduct, Fin.sum_univ_three, cross]; rarith

lemma ang (hp : 0 < srad p) (v w : V 4) :
    dn p v ⬝ᵥ dn p w =
      (srad p ^ 2)⁻¹ * (v ⬝ᵥ w - w 0 * v 0 - (dr p ⬝ᵥ w) * (dr p ⬝ᵥ v)) := by
  simp only [dn_eq hp, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    unit_sq hp, smul_eq_mul, mul_one, ← inv_pow]
  rw [dotProduct_comm _ (unitDir p), ← dr_sp, ← dr_sp, split v w]
  rarith

lemma axial (hp : 0 < srad p) (w : V 4) :
    axialForm p ⬝ᵥ w = cross (unitDir p) ⬝ᵥ dn p w := by
  rw [← dn_axis hp, ang hp, dr_axis, mul_zero, sub_zero]
  rw [show axis p 0 = 0 from rfl, mul_zero, sub_zero, axialForm, smul_dotProduct]
  rfl

lemma bil_unitAngular (hp : 0 < srad p) (v w : V 4) :
    bil (unitAngular p) v w = dn p v ⬝ᵥ dn p w := by
  simp only [bil, unitAngular, square, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_smul, dotProduct_sub]
  rw [ang hp, dotProduct_comm _ dt, dt_dotProduct, dt_dotProduct, dotProduct_comm _ (dr p)]
  rfl

def quad {𝕜 : Type} [RCLike 𝕜] (G : Matrix (Fin 4) (Fin 4) 𝕜) (v : Fin 4 → 𝕜) : 𝕜 :=
  v ⬝ᵥ G *ᵥ v

lemma quad_pull {𝕜 : Type} [RCLike 𝕜] (M G : Matrix (Fin 4) (Fin 4) 𝕜) (v : Fin 4 → 𝕜) :
    quad (Rank.m.pull M G) v = quad G (M *ᵥ v) := by
  rw [Rank.pull_m, quad, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

lemma quad_bl (hp : 0 < srad p) (a : ℝ) (v : V 4) :
    quad (bl a p) v =
      sigma a p / delta a (srad p) * (dr p ⬝ᵥ v)^2 -
        delta a (srad p) / sigma a p * (gamma a p ⬝ᵥ v)^2 +
        sigma a p * (dn p (adjust a p *ᵥ v) ⬝ᵥ dn p (adjust a p *ᵥ v)) := by
  simp only [quad, bl, square, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm _ (dr p), dotProduct_comm _ (gamma a p), ← sq, ← sq, ← bil_unitAngular hp]
  exact congrArg (fun x => _ + sigma a p * x) (quad_pull (adjust a p) (unitAngular p) v)

lemma dn_adjust (hp : 0 < srad p) (a : ℝ) (v : V 4) :
    dn p (adjust a p *ᵥ v) =
      dn p v - (a / sigma a p * (gamma a p ⬝ᵥ v)) • cross (unitDir p) := by
  rw [adjust, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← mul_smul, ← dn_axis hp]
  rw [dn, map_sub, map_smul]; rfl

lemma dn_coframe (hp : 0 < srad p) (A B T Z : ℝ) (v : V 4) :
    dn p (coframe A B p T Z *ᵥ v) =
      dn p v + (B * v 0 + Z * (dr p ⬝ᵥ v)) • cross (unitDir p) := by
  rw [coframe_mulVec, dn, map_add, map_add, map_smul, map_smul,
    ← dn, ← dn, ← dn, dn_dt hp, smul_zero, add_zero, dn_axis hp]

lemma scale_real (z : ℝ) (v : V 4) : scaleD z *ᵥ v = v + ((z-1)*v 0) • dt := by
  funext i
  rw [scaleD, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [dt]; rarith

/-! ## Wick scalar algebra

Use sphere tangent `dn`, axial contraction C and squared lever arm K.
In the normal plane T is Euclidean squared length, Q is angularForm.
All dependence on the phase enters via X (= i Q in the Wick formula).
The abbreviations used below:

* d = rho, s = sqrt(1−a²), h = rplus, m = r+h.
* S = sigma, D = r-rminus, S₀ = S at the bolt, B = S₀ - 2 s m.

Think of testing the expression with a real phase factor z and with
the corresponding true time tangent at p, for which write
dt_BL = (h²+a²) τ and change of longitude = a τ.
Then X = s d τ. Substitution in BL will yield this regular
expression plus a singular part with factor `1+z²`.
-/

def regular {𝕜 : Type} [Field 𝕜]
    (a d s D m S S₀ T N K C X : 𝕜) : 𝕜 :=
  let B := S₀ - 2*s*m
  let β := B * (X/s) - a*D*C
  let L := m * (X/s) + a*C
  4*S/D * T - (4*X*β)/D - d * β^2 / (D*S) +
    (S*N + 2*a*C*L + a^2 * K * L^2 / S)

lemma regular_cast (a d s D m S S₀ T N K C X : ℝ) :
    (regular a d s D m S S₀ T N K C X : ℝ) =
      regular (a : ℂ) d s D m S S₀ T N K C X := by
  unfold regular; push_cast; rfl

private lemma radial_alg {d D S T Q R G β z : ℝ}
    (hd : d ≠ 0) (hD : D ≠ 0) (hS : S ≠ 0)
    (hr : R^2 = 4 * (d*T - Q^2))
    (hg : d*D*G = 2*S*(z*Q) + d*β) :
    S/(d*D)*R^2 - (d*D)/S*G^2 =
      4*S/D*T - (4*(z*Q)*β)/D - d*β^2/(D*S) -
        (4*S/(d*D)*Q^2)*(1+z^2) := by
  rw [hr]
  field_simp
  rarith [congrArg (· ^ 2) hg]

private lemma sphere_alg {a S L c : ℝ} (n b : V 3)
    (hS : S ≠ 0) (hc : c*S = a*L) :
    S * ((n + c • b) ⬝ᵥ (n + c • b)) =
      S * (n ⬝ᵥ n) + 2*a*(b ⬝ᵥ n)*L + a^2*(b ⬝ᵥ b)*L^2 / S := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm n b, (eq_div_iff hS).mpr hc]
  field_simp; rarith

private lemma algebra {d s D m S S₀ T Q R G τ z : ℝ} {n b : V 3}
    (hd : d ≠ 0) (hD : D ≠ 0) (hs : s ≠ 0) (hS : S ≠ 0)
    (eqD : D = 2*s + d) (eqS : S = S₀ + d*m)
    (hr : R^2 = 4 * (d*T - Q^2)) (hx : z*Q = s*d*τ)
    (hg : G = S₀*τ - a*(b ⬝ᵥ n)) :
    let n' := n + (a*τ) • b - (a/S*G) • b
    S/(d*D)*R^2 - (d*D)/S*G^2 + S*(n' ⬝ᵥ n') =
      regular a d s D m S S₀ T (n ⬝ᵥ n) (b ⬝ᵥ b) (b ⬝ᵥ n) (z*Q) -
        (4*S/(d*D)*Q^2)*(1+z^2) := by
  dsimp only [regular]
  rw [show z*Q/s = d*τ by rw [div_eq_iff hs, hx]; rarith,
    add_sub_assoc, ← sub_smul]
  rw [add_sub_right_comm, ← radial_alg hd hD hS hr, ← sphere_alg n b hS]
  · rw [sub_mul, show a/S*G*S = a*G by rw [mul_right_comm, div_mul_cancel₀ _ hS],
      eqS, hg]
    rarith
  · rw [hg, hx, eqS, eqD]; rarith

/-! ## Pulling back to the polar frame -/

def s (a : ℝ) := √(1 - a^2)
def r (a : ℝ) (y : V 4) := rplus a + rho y
def D (a : ℝ) (y : V 4) := 2*s a + rho y
def m (a : ℝ) (y : V 4) := r a y + rplus a
def S (a : ℝ) (y : V 4) := r a y ^ 2 + a^2 * unitDir y 2 ^ 2
def S₀ (a : ℝ) (y : V 4) := rplus a ^ 2 + a^2 * unitDir y 2 ^ 2
def b (y : V 4) := cross (unitDir y)
def T (y w : V 4) := w 0 ^ 2 + (dr y ⬝ᵥ w)^2

def form (a : ℝ) (y w : V 4) (X : ℝ) :=
  regular a (rho y) (s a) (D a y) (m a y) (S a y) (S₀ a y) (T y w)
    (dn y w ⬝ᵥ dn y w) (b y ⬝ᵥ b y) (b y ⬝ᵥ dn y w) X

lemma s_pos (ha : |a| < 1) : 0 < s a := Real.sqrt_pos_of_pos (one_sub_sq_pos ha)

lemma D_pos (ha : |a| < 1) (y : V 4) : 0 < D a y :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (s_pos ha)) (rho_nonneg _)

lemma r_pos (a : ℝ) (y : V 4) : 0 < r a y :=
  add_pos_of_pos_of_nonneg (rplus_pos _) (rho_nonneg _)

lemma S_pos (a : ℝ) (y : V 4) : 0 < S a y :=
  add_pos_of_pos_of_nonneg (pow_pos (r_pos a y) _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Inputs for applying the Wick formula. -/
private structure Setup (a : ℝ) (y w q v : V 4) (τ z : ℝ) : Prop where
  mem : y ∈ wickDom
  rho_pos : 0 < rho y
  radius : srad q = r a y
  dir : unitDir q = unitDir y
  radial : dr q ⬝ᵥ v = radialForm y ⬝ᵥ w
  sphere : dn q v = dn y w + (a*τ) • b y
  time : v 0 = (rplus a ^ 2 + a ^ 2) * τ
  Q : z * (angularForm y ⬝ᵥ w) = s a * rho y * τ

lemma plane_alg (y w : V 4) :
    (radialForm y ⬝ᵥ w)^2 = 4 * (rho y * T y w - (angularForm y ⬝ᵥ w)^2) := by
  simp only [radialForm, angularForm, T, rho_eq, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, dt_dotProduct]
  rarith

def correction (a : ℝ) (y w : V 4) :=
  4 * S a y / (rho y * D a y) * (angularForm y ⬝ᵥ w)^2

private lemma apply_setup {w q v : V 4} {τ z : ℝ} (ha : |a| < 1)
    (h : Setup a y w q v τ z) :
    quad (bl a q) v =
      form a y w (z * (angularForm y ⬝ᵥ w)) - correction a y w * (1+z^2) := by
  have hp : 0 < srad q := h.radius.symm ▸ r_pos a y
  have unit : q 3 / srad q = unitDir y 2 := by rw [div_eq_inv_mul, ← h.dir]; rfl
  have sig : sigma a q = S a y := by rw [sigma, unit, h.radius]; rfl
  have d : delta a (srad q) = rho y * D a y := by
    rw [delta_factor ha, h.radius, r, D, s, rplus, rminus]; rarith
  rw [quad_bl hp, d, h.radial, dn_adjust hp, sig, h.dir, h.sphere]
  refine algebra h.rho_pos.ne' (D_pos ha y).ne' (s_pos ha).ne' (S_pos a y).ne'
    rfl ?_ (plane_alg y w) h.Q ?_
  · unfold S S₀ m r; rarith
  · rw [gamma, sub_dotProduct, dt_dotProduct, h.time, smul_dotProduct, smul_eq_mul,
      axial hp, h.dir, h.sphere, b, dotProduct_add, dotProduct_smul,
      cross_sq (wick_srad h.mem), smul_eq_mul, S₀]
    rarith

lemma quad_real (ha : |a| < 1) (hp : p ∈ overlap) (v : V 4) (z : ℝ) :
    let w := jacmat whirl p *ᵥ v
    quad ((model a).1 p) (scaleD z *ᵥ v) =
      form a (whirl p) w (z * (angularForm (whirl p) ⬝ᵥ w)) -
        correction a (whirl p) w * (1+z^2) := by
  change quad (Rank.m.pull (frame a p)
    (Rank.m.pull (jacmat (recentre a) p) (bl a (recentre a p)))) _ = _
  rw [quad_pull, quad_pull, frame_overlap hp]
  have he := overlap_sub hp
  have hr := recentred a he (coframe (speed a) (turn a) p 0 0 *ᵥ (scaleD z *ᵥ v))
  have hd := plane_link hp v
  have hz : (scaleD z *ᵥ v) 0 = z * v 0 := by rw [scaleD, Matrix.mulVec_diagonal]; rfl
  have hplus : rplus a ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos (rplus_pos _) _) (sq_nonneg _)).ne'
  apply apply_setup (τ := (z * v 0 / 4) / s a) ha
  constructor
  · exact whirl_mem hp
  · rw [rho_whirl hp]; exact sub_pos.mpr hp.1
  · rw [srad_recentre _ he, radius_overlap a hp, r, rho_whirl hp]
  · rw [unitDir_recentre _ he, unitDir_whirl hp]
  · rw [hd.radial, hr.radial, radius_overlap_deriv a hp, one_mul, coframe_radial,
      scale_real, dotProduct_add, dotProduct_smul, dr_dt, smul_zero, add_zero]
  · rw [hd.sphere, hr.sphere, dn_coframe (srad_pos he), hz, zero_mul, add_zero,
      scale_real, dn, map_add, map_smul, ← dn, ← dn, dn_dt (srad_pos he), smul_zero,
      add_zero, b, unitDir_whirl hp]
    congr 2
    rw [turn, speed, horizVel, kappa, mul_inv, inv_div, s]
    field_simp
  · rw [hr.time, coframe_time, hz, zero_mul, add_zero, speed, kappa, mul_inv, inv_div, s]
    rarith
  · rw [hd.angular, rho_whirl hp]
    have := (s_pos ha).ne'
    field_simp

/-! ## Phase variation -/

abbrev Z (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

def emb : V n →L[ℝ] Z n := .pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

lemma emb_apply (v : V n) (i : Fin n) : emb v i = v i := rfl

lemma emb_dot (v w : V n) : emb v ⬝ᵥ emb w = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [dotProduct, emb_apply]

lemma emb_mv (J : M₄) (v : V 4) :
    Rank.m.cast J *ᵥ emb v = emb (J *ᵥ v) :=
  funext fun i => (Complex.ofRealHom.map_mulVec J v i).symm

lemma emb_quad (G : M₄) (v : V 4) :
    quad (Rank.m.cast G) (emb v) = ((quad G v : ℝ) : ℂ) := by
  rw [quad, emb_mv, emb_dot]; rfl

lemma quad_cd {𝕜 : Type} [RCLike 𝕜] (v : Fin 4 → 𝕜) :
    ContDiff 𝕜 ω (fun G => quad G v) := by
  let L : Matrix (Fin 4) (Fin 4) 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := fun G => quad G v
      map_add' := fun G H => by simp only [quad, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c G => by rw [quad, Matrix.smul_mulVec, dotProduct_smul]; rfl }
  exact L.toContinuousLinearMap.contDiff

open Filter in
lemma along_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hc : IsPreconnected U) (h0 : 0 ∈ U)
    (h : ∀ᶠ x : ℝ in 𝓝 0, f x = g x) : Set.EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hc h0
  have e : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · exact eventually_mem_nhdsWithin.mono fun x hx => Complex.ofReal_ne_zero.mpr hx
  intro hn
  obtain ⟨x, hx, ne⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (e.eventually hn)).exists
  exact ne hx

lemma cd_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}
    {a d s D m S S₀ T N K C X : E → ℂ}
    (ha : ContDiffAt ℂ ω a p)
    (hd : ContDiffAt ℂ ω d p)
    (hs : ContDiffAt ℂ ω s p)
    (hD : ContDiffAt ℂ ω D p)
    (hm : ContDiffAt ℂ ω m p)
    (hS : ContDiffAt ℂ ω S p)
    (hS₀ : ContDiffAt ℂ ω S₀ p)
    (hT : ContDiffAt ℂ ω T p)
    (hN : ContDiffAt ℂ ω N p)
    (hK : ContDiffAt ℂ ω K p)
    (hC : ContDiffAt ℂ ω C p)
    (hX : ContDiffAt ℂ ω X p)
    (ns : s p ≠ 0) (nD : D p ≠ 0) (nS : S p ≠ 0) :
    ContDiffAt ℂ ω (fun x => regular (a x) (d x) (s x) (D x) (m x) (S x) (S₀ x)
      (T x) (N x) (K x) (C x) (X x)) p := by
  have hX' := hX.div hs ns
  have hB := hS₀.sub (((contDiffAt_const (c := 2)).mul hs).mul hm)
  have hβ := (hB.mul hX').sub ((ha.mul hD).mul hC)
  have hL := (hm.mul hX').add (ha.mul hC)
  exact (((((contDiffAt_const.mul hS).div hD nD).mul hT).sub
    (((contDiffAt_const.mul hX).mul hβ).div hD nD)).sub
    ((hd.mul (hβ.pow _)).div (hD.mul hS) (mul_ne_zero nD nS))).add
    (((hS.mul hN).add (((contDiffAt_const.mul ha).mul hC).mul hL)).add
      ((((ha.pow _).mul hK).mul (hL.pow _)).div hS nS))

def rotForm (a : ℝ) (y w : V 4) (z : ℂ) :=
  regular (a : ℂ) (rho y) (s a) (D a y) (m a y) (S a y) (S₀ a y) (T y w)
    (dn y w ⬝ᵥ dn y w : ℝ) (b y ⬝ᵥ b y : ℝ) (b y ⬝ᵥ dn y w : ℝ)
    (z * (angularForm y ⬝ᵥ w : ℝ))

lemma rotForm_real (a : ℝ) (y w : V 4) (z : ℝ) :
    rotForm a y w z = form a y w (z * (angularForm y ⬝ᵥ w)) := by
  rw [form, regular_cast, Complex.ofReal_mul]; rfl

lemma an_rotForm (ha : |a| < 1) (y w : V 4) (z : ℂ) :
    AnalyticAt ℂ (rotForm a y w) z := by
  refine ContDiffAt.analyticAt (cd_regular ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (contDiffAt_id.mul contDiffAt_const)
    (Complex.ofReal_ne_zero.mpr (s_pos ha).ne')
    (Complex.ofReal_ne_zero.mpr (D_pos ha y).ne')
    (Complex.ofReal_ne_zero.mpr (S_pos a y).ne'))
  all_goals exact contDiffAt_const

def q (a : ℝ) (y w : V 4) : ℂ := rotForm a y w Complex.I

lemma q_phase (ha : |a| < 1) (hp : p ∈ overlap) (v : V 4) :
    q a (whirl p) (jacmat whirl p *ᵥ v) =
      quad (phase .m Complex.I (model a).1 p) (emb v) := by
  let w := jacmat whirl p *ᵥ v
  have e : Set.EqOn (fun z => quad (phase .m z (model a).1 p) (emb v))
      (fun z => rotForm a (whirl p) w z - correction a (whirl p) w * (1+z^2)) Set.univ := by
    refine along_real ?_ ?_ isPreconnected_univ (Set.mem_univ _) (Filter.Eventually.of_forall fun z => ?_)
    · exact fun z _ => (quad_cd _).contDiffAt.analyticAt.comp
        (f := fun z => phase .m z (model a).1 p) (analytic_phase ..)
    · exact fun z _ => (an_rotForm ha ..).sub (analyticAt_const.mul
        (analyticAt_const.add (analyticAt_id.pow _)))
    · rw [phase, ← scaleD_cast, ← Rank.cast_pull, emb_quad, quad_pull, quad_real ha hp,
        rotForm_real, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow]
  simpa only [q, w, Complex.I_sq, add_neg_cancel, mul_zero, sub_zero] using
    (e (Set.mem_univ Complex.I)).symm

/-! ## The field by polarization -/

def polarize (f : V 4 → ℂ) : CM₄ :=
  .of fun i j => (f (Pi.single i 1 + Pi.single j 1) -
    (f (Pi.single i 1) + f (Pi.single j 1)))/2

lemma emb_single (i : Fin 4) : emb (Pi.single i 1) = Pi.single i 1 := by
  funext j; rw [emb_apply]; by_cases h : j = i <;> simp [h]

lemma polarize_quad {f : V 4 → ℂ} {M : CM₄} (hs : M.IsSymm)
    (hf : ∀ v, f v = quad M (emb v)) : polarize f = M := by
  refine Matrix.ext fun i j => ?_
  simp only [polarize, Matrix.of_apply, hf, map_add, emb_single, quad,
    Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, one_mul]
  simp only [Matrix.mulVec, dotProduct_single, mul_one]
  rw [hs.apply i j]; ring

def field (a : ℝ) (y : V 4) := polarize (q a y)

lemma field_symm (a : ℝ) (y : V 4) : (field a y).IsSymm := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.transpose_apply, field, polarize, Matrix.of_apply]
  rw [add_comm (Pi.single j _), add_comm (q a y (Pi.single j 1))]

def via (a : ℝ) (p : V 4) :=
  Rank.m.pull (Rank.m.cast (jacmat whirl p)⁻¹)
    (phase .m Complex.I (model a).1 p)

lemma q_via (ha : |a| < 1) (hp : p ∈ overlap) (w : V 4) :
    q a (whirl p) w = quad (via a p) (emb w) := by
  rw [via, quad_pull, emb_mv, ← q_phase ha hp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (whirl_ne hp)), Matrix.one_mulVec]

section
variable [BLTheory]

lemma field_via (ha : |a| < 1) (hp : p ∈ overlap) :
    field a (whirl p) = via a p := by
  have hs : Rank.m.Symm (Rank.m.cast ((model a).1 p)) :=
    (model_metric ha (overlap_sub hp)).isSymm.map Complex.ofReal
  exact polarize_quad (show Rank.m.Symm (via a p) from (hs.pull _).pull _) (q_via ha hp)

lemma field_linked (ha : |a| < 1) : Linked (k := .m) ((model a).1, field a) := by
  intro p hp
  dsimp only
  rw [field_via ha hp, via, cast_m_inv (whirl_ne hp)]
  exact Rank.m.pull_inv_pull (whirl_ne_complex hp) _

lemma field_ne_off (ha : |a| < 1) (hp : p ∈ overlap) :
    (field a (whirl p)).det ≠ 0 := by
  rw [field_via ha hp, via, cast_m_inv (whirl_ne hp)]
  have h : Usable .m true ((model a).1 p) := (model_metric ha (overlap_sub hp)).det_ne
  exact (h.cast.pull imag_ne).pull (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (whirl_ne_complex hp))

end

/-! ## Positivity tests -/

def PosQ (f : V 4 → ℂ) : Prop :=
  ∀ v, ∃ z : ℝ, f v = z ∧ (v ≠ 0 → 0 < z)

lemma posQ_real {f : V 4 → ℂ} (h : PosQ f) :
    Rank.m.cast (Rank.m.re (polarize f)) = polarize f := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨x, hx, -⟩ := h (Pi.single i 1 + Pi.single j 1)
  obtain ⟨y, hy, -⟩ := h (Pi.single i 1)
  obtain ⟨z, hz, -⟩ := h (Pi.single j 1)
  have e : polarize f i j = ((x-(y+z))/2 : ℝ) := by
    push_cast
    rw [polarize, Matrix.of_apply, hx, hy, hz]
  change ((polarize f i j).re : ℂ) = _
  rw [e, Complex.ofReal_re]

lemma field_pos (e : ∀ v, q a y v = quad (field a y) (emb v)) (h : PosQ (q a y)) :
    Positive (field a y) := by
  have E : Rank.m.cast (Rank.m.re (field a y)) = field a y := posQ_real h
  refine ⟨_, Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, E⟩
  · exact Matrix.isHermitian_iff_isSymm.mpr ((field_symm a y).map Complex.re)
  · intro v hv
    obtain ⟨z, hz, pos⟩ := h v
    rw [star_trivial]
    have : quad (Rank.m.re (field a y)) v = z :=
      Complex.ofReal_injective (by rw [← emb_quad, E, ← e, hz])
    exact (pos hv).trans_eq this.symm

lemma dot_nn (v : V 3) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma T_nn (y v : V 4) : 0 ≤ T y v := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma coercive {v : V 4} (hy : y ∈ wickDom) (hv : v ≠ 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < A*T y v + B*(dn y v ⬝ᵥ dn y v) := by
  rcases (dot_nn (dn y v)).eq_or_lt with e|e
  · rw [← e, mul_zero, add_zero]
    refine mul_pos hA ((T_nn ..).lt_of_ne fun t => ?_)
    refine hv (tangent_zero (wick_srad hy) ?_ ?_ (dotProduct_self_eq_zero.mp e.symm))
    all_goals unfold T at t; nlinarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (T_nn ..)) (mul_pos hB e)

lemma posQ_bolt (ha : |a| < 1) (hy : y ∈ wickDom) (hd : rho y = 0) : PosQ (q a y) := by
  intro v
  obtain ⟨h₁, h₂⟩ := (rho_zero y).mp hd
  have e : angularForm y ⬝ᵥ v = 0 := by simp [angularForm, h₁, h₂]
  refine ⟨form a y v 0, ?_, fun hv => ?_⟩
  · rw [q, rotForm, e, Complex.ofReal_zero, mul_zero, form, regular_cast, Complex.ofReal_zero]
  · simp only [form, regular, hd, mul_zero, zero_mul, zero_div, sub_zero, zero_add]
    have hD := D_pos ha y
    have hS := S_pos a y
    rw [← add_assoc, ← add_assoc]
    refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (coercive hy hv (by positivity) hS) ?_) ?_
    · rw [mul_assoc 2, mul_assoc 2]
      exact mul_nonneg (by norm_num) (mul_self_nonneg _)
    · have := dot_nn (b y)
      positivity

private lemma schw_alg {r : ℂ} (hr : r ≠ 0) (T N K C Q : ℂ) :
    regular 0 (r-2) 1 r (r+2) (r^2) (2^2) T N K C (Complex.I * Q) =
      4*r*T - 4*(r+2)/r*Q^2 + r^2 * N := by
  simp only [regular, div_one, zero_mul, sub_zero, mul_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, zero_div, mul_one]
  rw [show 2^2 - 2*(r+2) = -(2*r) by ring]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

def schwQ (y v : V 4) : ℝ :=
  let R := 2 + rho y
  4*R*T y v - 4*(R+2)/R*(angularForm y ⬝ᵥ v)^2 + R^2 * (dn y v ⬝ᵥ dn y v)

lemma q_zero (y v : V 4) : q 0 y v = schwQ y v := by
  simp only [q, rotForm, D, s, m, S, S₀, r, rplus_zero, schwQ,
    zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, mul_one, zero_mul, add_zero]
  push_cast
  nth_rw 1 [← add_sub_cancel_left (2 : ℂ) (rho y)]
  apply schw_alg
  exact_mod_cast (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<2) (rho_nonneg y)).ne'

lemma posQ_zero (hy : y ∈ wickDom) : PosQ (q 0 y) := by
  intro v
  refine ⟨_, q_zero y v, fun hv => ?_⟩
  dsimp only [schwQ]
  have hr : 0 < 2 + rho y := add_pos_of_pos_of_nonneg (by norm_num) (rho_nonneg y)
  refine (coercive hy hv (show 0 < 16/(2+rho y) by positivity) (pow_pos hr 2)).trans_le ?_
  gcongr
  have e : (angularForm y ⬝ᵥ v)^2 ≤ rho y * T y v := by
    rarith [plane_alg y v, sq_nonneg (radialForm y ⬝ᵥ v)]
  field_simp
  rarith [e * (show 0 < 2 + rho y + 2 by positivity)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib
