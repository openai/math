module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Polarization flux and terminal error of the spacetime parametrix

Algebra at a point/ray. In our implementation of the spacetime solver
(V.C2, D11), a postcorrection in the elliptic directions at the **end** of
the ray lets us estimate the terminal high-frequency error directly by
conservation of an indefinite flux. This avoids both the redesign of the
transport in the complementary fibers and long-time propagation near the
characteristic set.

We work with matrix symbols; star is conjugate transpose. The Euclidean
operator norm is used locally and exported as the function `opn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

public section

noncomputable section

open scoped RealArith

open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def opn (a : Matrix ι ι ℂ) : ℝ := ‖a‖

lemma opn_nonneg (a : Matrix ι ι ℂ) : 0 ≤ opn a := norm_nonneg a

lemma continuous_opn : Continuous (opn (ι := ι)) := continuous_norm

lemma opn_smul (r : ℝ) (a : Matrix ι ι ℂ) :
    opn (r • a) = |r| * opn a := norm_smul r a

lemma opn_zero : opn (0 : Matrix ι ι ℂ) = 0 := norm_zero

lemma opn_mul_le (a b : Matrix ι ι ℂ) : opn (a * b) ≤ opn a * opn b := norm_mul_le a b

open scoped MatrixOrder in
lemma psd_opn_mul {a : Matrix ι ι ℂ} (ha : a.PosSemidef) (b) :
    opn (a * b) ^ 2 ≤ opn a * opn (star b * a * b) := by
  obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [show star b * _ * b = star (c*b) * (c*b) by rw [star_mul]; simp only [mul_assoc]]
  unfold opn
  rw [mul_assoc, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self,
    ← norm_star c, ← sq, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le ..) _

open scoped MatrixOrder in
omit [DecidableEq ι] in
lemma psd_ofReal {a : Matrix ι ι ℝ} (ha : a.PosSemidef) :
    (a.map Complex.ofReal).PosSemidef := by
  classical
  obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [show Complex.ofReal = Complex.ofRealHom from rfl, Matrix.map_mul]
  have : (star c).map Complex.ofRealHom = (c.map Complex.ofRealHom).conjTranspose := by
    ext
    simp
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder in
/-- Form of operator norm bound used for Gårding. -/
lemma psd_of_opn_le {a : Matrix ι ι ℂ} {r : ℝ} (h : opn a ≤ r) :
    ((r ^ 2) • 1 - star a * a).PosSemidef := by
  rw [← Matrix.le_iff]
  let : CStarAlgebra (Matrix ι ι ℂ) := {}
  refine (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right
    (pow_le_pow_left₀ (opn_nonneg a) h _) zero_le_one

/-! ## Estimate of terminal error on cone -/

private lemma weight_sq (s w : ℝ) {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    ((a₁ * b₁) ^ s) ^ 2 * ((a₀ / b₀) / (a₁ / b₁) * w ^ 2) =
    ((a₀ * b₀) ^ s) ^ 2 *
      (a₀ / a₁ * ((a₁ * b₁)/(a₀ * b₀)) ^ (s + 1 / 2) * w) ^ 2 := by
  have h₀ := mul_pos ha₀ hb₀
  have h₁ := mul_pos ha₁ hb₁
  have h := div_pos h₁ h₀
  rw [Real.rpow_add h, mul_pow, mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt h.le,
    Real.div_rpow h₁.le h₀.le, div_pow]
  field_simp

/-- Weighted transfer estimate. The `a`'s are position radii,
`b`'s are frequency lengths at the start and end points of a ray.
The flux is conserved for symbol Ω² (a/b)v;
w is the ratio Ω(start)/Ω(end). On the characteristic
set, v is positive semidefinite. -/
lemma transfer_estimate
    {s ε C a₀ a₁ b₀ b₁ w : ℝ}
    (hw : 0 < w)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    {v₀ v₁ X R : Matrix ι ι ℂ}
    (h₀ : opn v₀ ≤ C) (h₁ : opn v₁ ≤ C) (hX : opn X ≤ C)
    (hpos : v₁.PosSemidef)
    (hflux : star R * ((a₁/b₁) • v₁) * R = (w ^ 2) • (a₀/b₀) • v₀)
    (hdamp : a₀/a₁ * ((a₁*b₁)/(a₀*b₀)) ^ (s + 1/2) * w ≤ ε) :
    (a₁*b₁) ^ s * opn (X * v₁ * R) ≤ (a₀*b₀) ^ s * (C ^ 2 * ε) := by
  have hC := (opn_nonneg v₀).trans h₀
  have he : 0 ≤ ε := le_trans (by positivity) hdamp
  have heq : star R * v₁ * R = ((a₀/b₀)/(a₁/b₁) * w ^ 2) • v₀ := by
    rw [div_eq_inv_mul, mul_assoc _ (a₀/b₀), mul_comm (a₀/b₀), mul_smul, mul_smul,
      ← hflux, mul_smul_comm, smul_mul_assoc,
      inv_smul_smul₀ (div_pos ha₁ hb₁).ne']
  have hp := psd_opn_mul hpos R
  rw [heq, opn_smul, abs_of_pos (by positivity : 0 < (a₀/b₀)/(a₁/b₁) * w ^ 2)] at hp
  rw [mul_assoc]
  suffices h : (a₁*b₁) ^ s * opn (v₁*R) ≤ (a₀*b₀) ^ s * (C * ε) by
    have h' := (opn_mul_le X (v₁*R)).trans (mul_le_mul_of_nonneg_right hX (opn_nonneg _))
    rarith [h * hC, h' * (show 0 ≤ (a₁*b₁)^s by positivity)]
  rw [← sq_le_sq₀ (mul_nonneg (by positivity) (opn_nonneg _)) (by positivity), mul_pow]
  have hn := opn_nonneg v₀
  replace hp : opn (v₁ * R)^2 ≤ C * ((a₀/b₀)/(a₁/b₁) * w ^ 2 * C) := hp.trans (by gcongr)
  have hw' := (weight_sq s w ha₀ ha₁ hb₀ hb₁).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdamp 2) (sq_nonneg _))
  rarith [hp * sq_nonneg ((a₁*b₁)^s), hw' * sq_nonneg C]

/-! ## Conservation -/

open Set in
lemma conserved
    {V R K : ℝ → Matrix ι ι ℂ}
    (hV : ∀ t ∈ Icc 0 1, HasDerivAt V (-(star (K t) * V t + V t * K t)) t)
    (hR : ∀ t, HasDerivAt R (K t * R t) t)
    (h₀ : R 0 = 1) :
    star (R 1) * V 1 * R 1 = V 0 := by
  have h (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivAt (fun y => star (R y) * V y * R y) 0 x := by
    convert! (((hR x).star).mul (hV x hx)).mul (hR x) using 1
    simp only [Pi.mul_apply, star_mul, mul_neg, mul_add, mul_assoc, add_neg_cancel_left,
      neg_add, neg_mul, neg_add_cancel]
  simpa only [h₀, star_one, one_mul, mul_one] using
    constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (Ico_subset_Icc_self hx)).hasDerivWithinAt) 1
      (right_mem_Icc.mpr zero_le_one)

/-- Weyl subprincipal generator for composing L and V with prefactor −i.
`B` is the bracket of principal symbols and `L₁` the Weyl subprincipal
of L (we use zero subprincipal for V). -/
@[expose]
def generatorSub (L₁ V B : Matrix ι ι ℂ) :=
  (-Complex.I) • (L₁ * V) - (1 / 2 : ℝ) • B

private lemma br_one
    {V Vx Vξ L Lx Lξ : Matrix ι ι ℂ} {px pξ : ℝ}
    (hV : star V = V) (hL : star L = L)
    (hx : star Vx = Vx) (hξ : star Vξ = Vξ)
    (hdx : V * Lx = px • 1 - Vx * L)
    (hdξ : V * Lξ = pξ • 1 - Vξ * L) :
    let B := Lξ * Vx - Lx * Vξ
    let d := pξ • Vx - px • Vξ
    star B * V + V * B = d + d := by
  intro B d
  have hb : V * B = d - (Vξ * L * Vx - Vx * L * Vξ) := by
    simp only [B, d, mul_sub, ← mul_assoc, hdx, hdξ, sub_mul, smul_mul_assoc, one_mul]
    rw [sub_sub_sub_comm]
  have hd : star d = d := by simp only [d, star_sub, star_smul, star_trivial, hx, hξ]
  conv_lhs => lhs; rw [← hV, ← star_mul]
  rw [hb, star_sub, hd, star_sub]
  simp only [star_mul, hx, hξ, hL, mul_assoc]
  abel

omit [DecidableEq ι] in
private lemma gen_br
    {V L₁ B d : Matrix ι ι ℂ}
    (hV : star V = V) (hL : star L₁ = L₁)
    (hb : star B * V + V * B = d + d) :
    d = -(star (generatorSub L₁ V B) * V + V * generatorSub L₁ V B) := by
  simp only [generatorSub, star_sub, star_smul, star_neg, star_mul, hV, hL,
    Complex.star_def, Complex.conj_I, neg_neg, star_trivial, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, neg_smul, mul_neg]
  rw [sub_add_sub_comm, add_neg_cancel, zero_sub, neg_neg, ← smul_add, hb]
  rw [smul_add, ← add_smul, add_halves, one_smul]

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product identity, differentiated in some direction. -/
lemma product_diff
    {L V : E → Matrix ι ι ℂ} {p : E → ℝ} {z : E}
    (dl : DifferentiableAt ℝ L z) (dv : DifferentiableAt ℝ V z)
    (dp : DifferentiableAt ℝ p z)
    (hp : ∀ᶠ y in 𝓝 z, L y * V y = p y • 1)
    (u : E) :
    L z * fderiv ℝ V z u = (fderiv ℝ p z u) • 1 - fderiv ℝ L z u * V z := by
  have h := EventuallyEq.fderiv_eq (𝕜 := ℝ) hp
  rw [fderiv_fun_mul' dl dv, fderiv_smul_const dp] at h
  exact eq_sub_of_add_eq (DFunLike.congr_fun h u)

private lemma herm_diff
    {V : E → Matrix ι ι ℂ} {z : E}
    (hv : ∀ᶠ y in 𝓝 z, star (V y) = V y)
    (u : E) : star (fderiv ℝ V z u) = fderiv ℝ V z u := by
  have h := EventuallyEq.fderiv_eq (𝕜 := ℝ) hv
  rw [fderiv_star] at h
  exact DFunLike.congr_fun h u

/-- Hamiltonian transport equation on the Hermitian principal V. -/
lemma flux_identity {n : ℕ} (x ξ : Fin n → E)
    {L V : E → Matrix ι ι ℂ} {p : E → ℝ} {z : E}
    (dl : DifferentiableAt ℝ L z) (dv : DifferentiableAt ℝ V z)
    (dp : DifferentiableAt ℝ p z)
    (hl : ∀ᶠ y in 𝓝 z, star (L y) = L y)
    (hv : ∀ᶠ y in 𝓝 z, star (V y) = V y)
    (hp : ∀ᶠ y in 𝓝 z, L y * V y = p y • 1)
    {L₁ : Matrix ι ι ℂ} (h₁ : star L₁ = L₁) :
    let H := ∑ i, ((fderiv ℝ p z (ξ i)) • x i - (fderiv ℝ p z (x i)) • ξ i)
    let B := ∑ i, (fderiv ℝ L z (ξ i) * fderiv ℝ V z (x i) -
      fderiv ℝ L z (x i) * fderiv ℝ V z (ξ i))
    let K := generatorSub L₁ (V z) B
    fderiv ℝ V z H = -(star K * V z + V z * K) := by
  have hp' : ∀ᶠ y in 𝓝 z, V y * L y = p y • 1 := by
    filter_upwards [hp, hv, hl] with y h₁ h₂ h₃
    rw [← h₂, ← h₃, ← star_mul, h₁, star_smul, star_trivial, star_one]
  dsimp only
  apply gen_br hv.self_of_nhds h₁
  rw [star_sum, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, map_smul]
  exact br_one hv.self_of_nhds hl.self_of_nhds (herm_diff hv _) (herm_diff hv _)
    (product_diff dv dl dp hp' _) (product_diff dv dl dp hp' _)

/-! ## Elliptic postcorrection

At unit frequency, choose a frequency derivative X transverse to the
level sets of q with Xq = 1. Where q ≠ 0 we would invert L by the
symbol V/q. At q = 0, use instead XV. The following regular combination
`ellipse`, depending on parameter μ > 0, has the property that the
remainder is a scalar `mask` times (XL)V, identically. In particular,
at characteristics, the remainder is controlled by the polarization flux.
-/

@[expose]
def mask (μ q : ℝ) : ℝ := μ ^ 2 / (μ ^ 2 + q ^ 2)

@[expose]
def ellipse {j : Type} (μ q : ℝ) (V XV : Matrix j j ℂ) :=
  mask μ q • XV + (q / (μ ^ 2 + q ^ 2)) • V

lemma ellipse_error {L V XL XV : Matrix ι ι ℂ} {q μ : ℝ} (hp : L * V = q • 1)
    (hd : L * XV = 1 - XL * V) (hμ : 0 < μ) :
    1 - L * ellipse μ q V XV = mask μ q • (XL * V) := by
  have h : mask μ q + q / (μ ^ 2 + q ^ 2) * q = 1 := by
    unfold mask
    rw [div_mul_eq_mul_div, ← add_div, ← sq q, div_self (by positivity)]
  unfold ellipse
  rw [sub_eq_iff_eq_add, mul_add, mul_smul_comm, mul_smul_comm, hd, hp,
    ← add_assoc, ← smul_add, add_sub_cancel, smul_smul, ← add_smul, h, one_smul]

lemma mask_nonneg (μ q : ℝ) : 0 ≤ mask μ q :=
  div_nonneg (sq_nonneg _) (by positivity)

lemma mask_le_one {μ : ℝ} (h : 0 < μ) (q : ℝ) : mask μ q ≤ 1 :=
  (div_le_one (by positivity : 0 < μ^2+q^2)).mpr (le_add_of_nonneg_right (sq_nonneg _))

lemma mask_tendsto {α : Type} {l : Filter α}
    {μ q : α → ℝ} (hμ : Tendsto μ l (𝓝 0))
    {q₀ : ℝ} (hq : Tendsto q l (𝓝 q₀)) (h : q₀ ≠ 0) :
    Tendsto (fun i => mask (μ i) (q i)) l (𝓝 0) := by
  simpa using! (hμ.pow 2).div ((hμ.pow 2).add (hq.pow 2)) (by positivity)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
