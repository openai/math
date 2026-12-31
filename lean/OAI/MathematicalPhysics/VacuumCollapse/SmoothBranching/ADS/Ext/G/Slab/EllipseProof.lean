module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Ellipse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Raw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Elliptic estimates

* Hardy via a single flux adapted also to the wall.
* Coercivity of the reference operator on H: the scalar part directly;
  the vector part uses the strain identity and a favorable wall term
  in the cross product with the logarithmic derivative of z.
* Strengthening on H² via duality and then a constant-coefficient
  strongly elliptic estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace EllipseProof
open scoped TensorRing.Gen Ultra.Grow

/-- Divergence certificate. -/
theorem via_flux {U : Set X3} {f g : X3 → ℝ}
    (hf : Test U f) (hg : Test U g) (c : ℝ) (X : X3 → X3) {d}
    (s : Stencil U X true d)
    (h : ∀ x ∈ U, f x ≤ c * g x + ∑ i, d x i i) :
    (∫ x, f x) ≤ c * ∫ x, g x := by
  have k := (test_div s.test)
  rw [← integral_const_mul, ← add_zero (∫ x, c * g x), ← integral_div s.test,
    ← integral_add (hg.integrable.const_mul c) k.integrable]
  apply integral_mono hf.integrable ((hg.integrable.const_mul c).add k.integrable)
  intro x
  by_cases hx : x ∈ U
  · simpa only [Pi.add_apply, div3, s.eval hx] using h x hx
  · simp [hf.eq_zero hx, hg.eq_zero hx, k.eq_zero hx]

/-! ## Hardy -/

section

variable {m : ℝ}

/-- Multiplier x/(R² z). -/
def field (m : ℝ) (x : X3) : X3 := (((R x) ^ 2)⁻¹ * (z m x)⁻¹) • x

theorem field_ok (m : ℝ) :
    Fine (ball m) (field m) ∧ ∀ x ∈ ball m,
    (field m x ⬝ᵥ field m x) ≤ ((ℓ m x)⁻¹)^2 ∧ ((ℓ m x)⁻¹)^2 ≤ div3 (field m) x := by
  apply usingStencil (ball m) (field m)
  · unfold field
    stencil [(stencil_R (ball m)).square.inv (fun x _ => (pow_pos (R_pos x) _).ne'),
      (stencil_z (ball m) m).inv fun x h => (z_pos h).ne']
  · intro s
    refine ⟨s.fine, fun x hx => ?_⟩
    have hp := R_pos x
    have hq := z_pos hx
    constructor
    · unfold field ℓ
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      rw [R_sq]
      exact le_add_of_nonneg_left zero_le_one
    have e : div3 (field m) x =
        3 * (((R x) ^ 2)⁻¹ * (z m x)⁻¹) +
        (((-(((R x)^2)^2)⁻¹ * (2 * R x) / R x) * (z m x)⁻¹) +
          ((R x)^2)⁻¹ * (-((z m x)^2)⁻¹ * (-m^2 / 2))) * (x ⬝ᵥ x) := by
      rw [div3, s.eval hx]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, dotProduct]
      unfold I3
      tensor_ring
    rw [e, ℓ]
    field_simp

    have n := mul_nonneg (sq_nonneg (R x)) (sub_nonneg.mpr (z_le_one x m))
    rw [R_sq] at n ⊢
    unfold z at n hq ⊢
    linarith only [n, hq]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : A → A → ℝ}

theorem dot_young (h : Dot p) (x y : A) (a : ℝ) :
    -(a^2 / 4 * p x x) ≤ p y y + a * p x y := by
  have k := h.nonneg ((a / 2) • x + y)
  rw [h.left, h.right, h.right, h.symm y x] at k
  linarith

variable [FiniteDimensional ℝ A] {f : X3 → A}

theorem stencil_norm (h : Dot p) (t : Test (ball m) f) :
    Stencil (ball m) (fun x => p (f x) (f x)) true
      (fun x i => 2 * p (f x) (D f x i)) := by
  refine ⟨(h.test t t).fine, fun x hx i => ?_, fun _ => h.test t t⟩
  change pd i (fun x => h.clm (f x) (f x)) x = _
  rw [pd_clm_apply (((Stencil.of_test t).clm h.clm).diff hx) (t.diff x),
    pd_clm_comp h.clm (t.diff x), two_mul]
  exact congrArg (· + _) (h.symm ..)

theorem hardy (h : Dot p) (t : Test (ball m) f) :
    (∫ x, p ((ℓ m x)⁻¹ • f x) ((ℓ m x)⁻¹ • f x)) ≤
      4 * ∫ x, ∑ i, p (D f x i) (D f x i) := by
  have k : Test (ball m) (fun x => (ℓ m x)⁻¹ • f x) := by stencil [t, fine_ℓ_inv m]
  apply via_flux (h.test k k) (Test.sum fun i => h.test (t.der.get i) (t.der.get i))
    4 (fun x => (2 * p (f x) (f x)) • field m x)
  · stencil [stencil_norm h t, (field_ok m).1]
  · intro x hx
    have e : p ((ℓ m x)⁻¹ • f x) ((ℓ m x)⁻¹ • f x) =
        ((ℓ m x)⁻¹)^2 * p (f x) (f x) := by
      simp only [(h.line' _).smul trivial _ trivial, (h.line _).smul trivial _ trivial,
        smul_eq_mul, ← mul_assoc, sq]
    obtain ⟨l, r⟩ := (field_ok m).2 x hx
    have a : p ((ℓ m x)⁻¹ • f x) ((ℓ m x)⁻¹ • f x) ≤
        -(field m x ⬝ᵥ field m x) * p (f x) (f x) +
          2 * p (f x) (f x) * div3 (field m) x := by
      linarith only [e, mul_le_mul_of_nonneg_right l (h.nonneg (f x)),
        mul_le_mul_of_nonneg_right r (h.nonneg (f x))]
    apply a.trans
    simp only [dotProduct, div3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold I3
    simp only [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [dot_young h (f x) (D f x i) (field m x i)]

end

/-! ## Coercivity -/

section

/-- Remainder of 8 L - |D|² after subtracting divergence.
n scalar, X spatial; d their derivatives; a = ∂z/z.
p = m²/(2z), q = m/z. -/
def surplus (n : ℝ) (X : X3) (d : I3 → Smear) (a : X3) (p q : ℝ) : ℝ :=
  7 * (∑ i, (d i).1 ^ 2) + 24 * q^2 * n^2 +
    4 * ((∑ i, a i ^ 2) + 3 * p) * n^2 +
    (4 / 3) * (∑ i, (d i).2 i) ^ 2 +
    3 * (∑ i, ∑ j, ((d i).2 j + 2 * X i * a j -
      4/3 * (if i = j then 1 else 0) * (a ⬝ᵥ X))^2) +
    (2 * (∑ i, a i ^ 2) + 18 * p) * (∑ i, X i ^ 2) +
    (8 / 3) * (a ⬝ᵥ X) ^ 2

theorem surplus_ok (n : ℝ) (X : X3) (d : I3 → Smear) (a : X3)
    (p q : ℝ) (hp : 0 ≤ p) : 0 ≤ surplus n X d a p q := by
  unfold surplus
  positivity

variable {m : ℝ} {ξ : Smearing}

theorem grad_l (h : Test (ball m) ξ) :
    (∫ x, ∑ i, smearDot (D ξ x i) (D ξ x i)) ≤ 8 * lRaw m ξ ξ := by
  apply via_flux (Test.sum fun i => dotSmear.test (h.der.get i) (h.der.get i))
    (test_lDensity .rfl h h) 8
    (fun x i =>
      -- scalar and vector wall flux
      -lead m x i * (4 * (ξ x).1 ^ 2 + 6 * ∑ j, (ξ x).2 j ^ 2) -
        -- Korn flux
        4 * ∑ j, ((ξ x).2 j * (D ξ x j).2 i - (ξ x).2 i * (D ξ x j).2 j))
  · stencil [h, stencil_lead (Set.Subset.refl (ball m))]
  · intro x hx
    rw [← sub_nonneg]
    refine (surplus_ok (ξ x).1 (ξ x).2 (D ξ x) (lead m x) (m^2 / 2 / z m x)
      (m / z m x) (div_nonneg (by positivity) (z_pos hx).le)).trans (le_of_eq ?_)
    have sym (i j k : Fin 3) :
        (D (D ξ) x i j).2 k = (D (D ξ) x j i).2 k :=
      congrArg (fun t => t.2 k) (D_comm h.smooth.contDiffAt i j)
    simp only [lDensity, strain, mdot, tf, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
      smearDot, surplus, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      zero_mul, zero_add]
    unfold I3
    tensor_ring! [sym]

theorem coercive (h : Test (ball m) ξ) :
    ‖(hCore m).ι ξ‖^2 ≤ 100 * lRaw m ξ ξ := by
  suffices k : ‖(hCore m).ι ξ‖^2 ≤ 40 * lRaw m ξ ξ by
    linarith only [k, sq_nonneg ‖(hCore m).ι ξ‖]
  rw [← real_inner_self_eq_norm_sq, (hValid m).inner h h]
  have t : Test (ball m) (fun x => (ℓ m x)⁻¹ • ξ x) := by stencil [h, fine_ℓ_inv m]
  change (∫ x, smearDot ((ℓ m x)⁻¹ • ξ x) ((ℓ m x)⁻¹ • ξ x) +
    ∑ i, smearDot (D ξ x i) (D ξ x i)) ≤ _
  rw [integral_add (dotSmear.test t t).integrable
    (Test.sum fun i => dotSmear.test (h.der.get i) (h.der.get i)).integrable]
  linarith only [hardy dotSmear h, grad_l h]

end

/-! ## Shifted first derivative estimate -/

section

variable {m : ℝ} {ξ φ : Smearing}

/-- Multiplying the second entry by z makes the operator symmetric. -/
def mulZ (m : ℝ) (ξ : Smearing) (x : X3) : Smear := z m x • ξ x

def invZ (m : ℝ) (ξ : Smearing) (x : X3) : Smear := (z m x)⁻¹ • ξ x

theorem stencil_mulZ (h : Test (ball m) ξ) :
    Stencil (ball m) (mulZ m ξ) true (fun x i =>
      z m x • (D ξ x i + lead m x i • ξ x)) := by
  have s := (stencil_z (ball m) m).smul (Stencil.of_test h)
  refine ⟨s.fine, fun x hx i => ?_, s.supported⟩
  unfold mulZ
  rw [s.pd_eq hx, smul_add, smul_smul, show z m x * lead m x i = -m^2 / 2 * x i by
    rw [lead, Pi.smul_apply, smul_eq_mul]
    field_simp [(z_pos hx).ne']]
  exact add_comm _ _

theorem test_invZ (h : Test (ball m) ξ) : Test (ball m) (invZ m ξ) := by
  unfold invZ
  stencil [h, (stencil_z (ball m) m).inv fun _ hx => (z_pos hx).ne']

theorem cancel (h : Test (ball m) ξ) : mulZ m (invZ m ξ) = ξ := by
  funext x
  by_cases hx : x ∈ ball m
  · exact smul_inv_smul₀ (z_pos hx).ne' _
  · simp [mulZ, invZ, h.eq_zero hx]

theorem strain_z (h : Test (ball m) ξ) {x : X3} (hx : x ∈ ball m) :
    strain m 1 (mulZ m ξ) x = z m x • strain m 2 ξ x := by
  rw [strain, (stencil_mulZ h).eval hx, strain, ← tf_smul]
  congr 1
  ext i j
  simp [mulZ]
  ring

theorem l_z (hφ : Test (ball m) φ) (h : Test (ball m) ξ) :
    lRaw m φ (mulZ m ξ) = lRaw m ξ (mulZ m φ) := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ ball m
  · simp only [lDensity, strain_z h hx, strain_z hφ hx, (stencil_mulZ h).eval hx,
      (stencil_mulZ hφ).eval hx, mdot, Matrix.smul_apply, mulZ,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    tensor_ring!
  · exact ((test_lDensity .rfl hφ (stencil_mulZ h).test).eq_zero hx).trans
      ((test_lDensity .rfl h (stencil_mulZ hφ).test).eq_zero hx).symm

theorem lower_real (h : Test (ball m) ξ) :
    ‖(hCore m).ι (invZ m ξ)‖^2 ≤
      100 * ∫ x, smearDot (invZ m (invZ m ξ) x) (elliptic m ξ x) := by
  have h' := test_invZ h
  have e := l_z h' (test_invZ h')
  rw [cancel h', cancel h, lRaw_eq (test_invZ h') h] at e
  rw [← e]
  exact coercive h'

end

section

variable {m : Hy ℝ} {ξ : Hy Smearing}

theorem lower (h : Ev (Test (ball m) ξ)) :
    ‖(hCore m).ι (invZ m ξ)‖ ≲ weight (elliptic m ξ) := by
  have h' := h.mono test_invZ
  suffices s :
      (∫ x, smearDot (invZ m (invZ m ξ) x) (elliptic m ξ x)) ≲
        ‖(hCore m).ι (invZ m ξ)‖ * weight (elliptic m ξ) by
    ugrow [s, h.mono lower_real]
  apply Pool.integral
  pool_with [h_pool h', weight_pool (h.mono (test_elliptic .rfl))]
  intro x t a b
  apply (dotSmear.bound _ _).trans
  rcases caseEv (x ∈ ball m) with hx|hx
  · change ‖(z m x)⁻¹ • invZ m ξ x‖ * _ ≲ _
    have e : Ev (ℓ m x = R x * z m x) := .of_forall rfl
    vgrow [h_info (invZ m ξ) hx, e, a, b, hx.mono ℓ_pos]
  · have e := (h'.and hx).mono fun k => (test_invZ k.1).eq_zero k.2
    vgrow [e]

theorem hval_shift (hm : m ≲ 1) {x : Hy X3} (hx : Ev (x ∈ ball m))
    (h : Ev (Test (ball m) ξ)) :
    ‖hval m (mulZ m ξ) x‖ ≲ z m x * ‖hval m ξ x‖ := by
  have e := (h.and hx).mono fun k => (stencil_mulZ k.1).eval k.2
  change ‖((ℓ m x)⁻¹ • (z m x • ξ x), D (mulZ m ξ) x)‖ ≲ _
  slab_bound [e, h_info ξ hx, lead_bound hm hx, hx.mono ℓ_pos]

theorem lower_pool (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    Pool fun x t => Ev (x ∈ ball m) →
      ‖hval m ξ x‖ ≲ z m x * weight (elliptic m ξ) * t := by
  pool_with [h_pool (h.mono test_invZ)]
  intro x t k hx
  have e : Ev (hval m ξ x = hval m (mulZ m (invZ m ξ)) x) :=
    h.mono fun j => by rw [cancel j]
  apply via_norm e
  apply (hval_shift hm hx (h.mono test_invZ)).trans
  ugrow [k, lower h]

end

/-! ## Second derivatives

The constant principal part is Laplace and Lamé. We give a direct
Hessian estimate using a divergence certificate. -/

abbrev Hess := I3 → I3 → Smear

def lap (b : Hess) : Smear :=
  (∑ i, (b i i).1, fun j => ∑ i, (b i i).2 j)

def cross (b : Hess) : X3 := fun j => ∑ i, (b j i).2 i

def lame (b : Hess) : Smear :=
  (-(lap b).1, fun j => -((lap b).2 j / 2 + cross b j / 6))

def sqSmear (u : Smear) : ℝ := smearDot u u

def hs (b : Hess) : ℝ := ∑ i, ∑ j, sqSmear (b i j)

theorem lame_sq (b : Hess) :
    3 * sqSmear (lap b) ≤ 24 * sqSmear (lame b) + 2 * hs b := by
  rw [← sub_nonneg]
  have n : 0 ≤
      21 * (lap b).1 ^ 2 +
      3 * (∑ i, ((lap b).2 i + 2/3 * cross b i)^2) +
      2 * (∑ i, ∑ j,
        ((b i j).1 ^ 2 +
        ∑ k, ((b i j).2 k - (if j = k then 1 else 0) * cross b i / 3)^2)) := by positivity
  refine n.trans (le_of_eq ?_)
  simp only [hs, sqSmear, smearDot, dotProduct, lame, cross]
  unfold I3
  tensor_ring!

def flux (ξ : Smearing) (x : X3) : X3 :=
  let d := D ξ x
  let b := D (D ξ) x
  fun i => ∑ j, (smearDot (d i) (b j j) - smearDot (d j) (b j i))

section

variable {U : Set X3} {ξ : Smearing}

theorem test_flux (h : Test U ξ) : Test U (flux ξ) := by
  unfold flux smearDot dotProduct
  stencil [h]

theorem div_flux (h : Test U ξ) {x : X3} (hx : x ∈ U) :
    div3 (flux ξ) x =
      sqSmear (lap (D (D ξ) x)) - hs (D (D ξ) x) := by
  apply usingStencil U (flux ξ)
  · unfold flux smearDot dotProduct
    stencil [h]
  · intro s
    have a := D_comm h.smooth.contDiffAt (x := x)
    have b := D_comm h.der.smooth.contDiffAt (x := x)
    rw [div3, s.eval hx]
    simp only [hs, sqSmear, lap, smearDot, dotProduct]
    tensor_ring! [
      fun i j => congrArg Prod.fst (a i j),
      fun i j k => congrArg (fun t => t.2 k) (a i j),
      fun i j l => congrArg (fun t => (t l).1) (b i j),
      fun i j l k => congrArg (fun t => (t l).2 k) (b i j)]

def high (ξ : Smearing) (x : X3) : ℝ :=
  R x ^ 2 * hs (D (D ξ) x)

def forcing (ξ : Smearing) (x : X3) : ℝ :=
  R x ^ 2 * (24 * sqSmear (lame (D (D ξ) x))) + 6 * (x ⬝ᵥ flux ξ x)

theorem test_high (h : Test U ξ) : Test U (high ξ) := by
  unfold high hs sqSmear smearDot dotProduct
  stencil [h, smooth_R]

theorem test_forcing (h : Test U ξ) : Test U (forcing ξ) := by
  unfold forcing
  simp only [sqSmear, lame, lap, cross, smearDot, dotProduct]
  stencil [h, smooth_R, test_flux h]

theorem weighted (h : Test U ξ) : (∫ x, high ξ x) ≤ ∫ x, forcing ξ x := by
  have r := (stencil_R U).square
  have s : Stencil U (fun x => -3 * R x ^ 2) false (fun x i => -6 * x i) := by
    have t := (Stencil.const U (-3:ℝ)).mul r
    refine ⟨t.fine, fun x hx i => ?_, by simp⟩
    rw [t.pd_eq hx]
    field_simp [(R_pos x).ne']
    ring
  rw [← one_mul (∫ x, forcing ξ x)]
  apply via_flux (test_high h) (test_forcing h) 1 _
    (s.smul (Stencil.of_test (test_flux h)))
  intro x hx
  have e := div_flux h hx
  have k := mul_le_mul_of_nonneg_left (lame_sq (D (D ξ) x)) (sq_nonneg (R x))
  simp only [high, forcing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold div3 at e
  unfold dotProduct
  linear_combination (norm := (apply le_of_eq; tensor_ring!)) k + 3 * R x ^ 2 * e

end

/-- Lower order contribution to D(strain). -/
def low (m : ℝ) (ξ : Smearing) (x : X3) (k : I3) : M3 :=
  tf (Matrix.of fun i j =>
    D (lead m) x k i * (ξ x).2 j + lead m x i * (D ξ x k).2 j)

/-- Lower order part of elliptic. -/
def rest (m : ℝ) (ξ : Smearing) (x : X3) : Smear :=
  ((∑ i, lead m x i * (D ξ x i).1) + 3 * (m / z m x)^2 * (ξ x).1,
    fun j => ∑ i,
      (2 * lead m x i * strain m 1 ξ x i j - low m ξ x i i j))

theorem lame_eq {m : ℝ} {x : X3} (hx : x ∈ ball m) {ξ : Smearing}
    (h : Test (ball m) ξ) :
    lame (D (D ξ) x) = elliptic m ξ x - rest m ξ x := by
  simp only [lame, lap, cross, elliptic, rest]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    tensor_ring!
  · ext
    simp only [Prod.snd_sub, Pi.sub_apply, Pi.neg_apply,
      divW, (stencil_strain .rfl 1 h).eval hx, low, tf, Matrix.of_apply,
      Matrix.trace, Matrix.diag_apply]
    tensor_ring! [fun i j k => congrArg (fun t => t.2 k)
      (D_comm (x := x) h.smooth.contDiffAt i j)]

section

variable {m : Hy ℝ} {x : Hy X3}

theorem rest_bound (hm : m ≲ 1) (hx : Ev (x ∈ ball m)) (ξ : Hy Smearing) :
    ‖rest m ξ x‖ ≲ ‖hval m ξ x‖ / ℓ m x := by
  have k : ‖low m ξ x‖ ≲ ‖hval m ξ x‖ / ℓ m x := by
    apply pi_bound
    intro i
    apply (tf_bound _).trans
    slab_bound [h_info ξ hx, lead_bound hm hx, Dlead_bound hm hx, hx.mono ℓ_pos]
  unfold rest
  slab_bound [k, lead_bound hm hx, strain_bound hm hx 1 ξ,
    local_bound hm hx, h_info ξ hx]

variable {ξ : Hy Smearing}

theorem lame_pool (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    Pool fun x t => Ev (x ∈ ball m) →
      R x * ‖lame (D (D ξ) x)‖ ≲ weight (elliptic m ξ) * t := by
  pool_with [weight_pool (h.mono (test_elliptic .rfl)), lower_pool hm h]
  intro x t a b hx
  have e := (hx.and h).mono fun j => lame_eq j.1 j.2
  vgrow [a, b hx, e, rest_bound hm hx ξ, local_bound hm hx]

theorem upper (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    weight (elliptic m ξ) ≲ cost m ξ := by
  apply Pool.ltwo
  pool_with [cost_pool h]
  intro x t k
  rcases caseEv (x ∈ ball m) with hx|hx
  · vgrow [k, elliptic_bound hm hx h]
  · have z := (h.and hx).mono fun r => (test_elliptic .rfl r.1).eq_zero r.2
    vgrow [z]

theorem flux_bound (ξ : Hy Smearing) (x : Hy X3) :
    ‖flux ξ x‖ ≲ ‖D ξ x‖ * ‖D (D ξ) x‖ := by
  change ‖fun i => ∑ j,
    (smearDot (D ξ x i) (D (D ξ) x j j) -
      smearDot (D ξ x j) (D (D ξ) x j i))‖ ≲ _
  simp only [smearDot, dotProduct]
  slab_bound []

theorem forcing_bound (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    (∫ x, forcing ξ x) ≲ cost m ξ * weight (elliptic m ξ) := by
  apply Pool.integral
  pool_with [lame_pool hm h, lower_pool hm h, cost_pool h]
  intro x t a b c
  rcases caseEv (x ∈ ball m) with hx|hx
  · unfold forcing sqSmear
    ugrow [a hx, b hx, c, size_info ξ hx, h_info ξ hx, local_bound hm hx,
      upper hm h, flux_bound ξ x, dotX.bound x (flux ξ x),
      dotSmear.size (lame (D (D ξ) x))]
  · have e := (h.and hx).mono fun k => (test_forcing k.1).eq_zero k.2
    ugrow [e]

theorem hs_lower (b : Hess) : ‖b‖^2 ≤ hs b :=
  ((dotSmear.pi I3).pi I3).lower b

theorem high_nonneg (ξ : Smearing) (x : X3) : 0 ≤ high ξ x :=
  mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (hs_lower _))

theorem strong (hm : m ≲ 1) (h : Ev (Test (ball m) ξ)) :
    cost m ξ ≐ weight (elliptic m ξ) := by
  have n : Ev (0 ≤ ∫ x, high ξ x) := .of_forall (integral_nonneg (high_nonneg _))
  have u := upper hm h
  have b : (∫ x, high ξ x) ≲ cost m ξ * weight (elliptic m ξ) := by
    ugrow [n, h.mono weighted, forcing_bound hm h]
  suffices e : (∫ x, ‖R x * size2 m ξ x‖^2) ≲ cost m ξ * weight (elliptic m ξ) by
    have k : Ev ((∫ x, ‖R x * size2 m ξ x‖^2) = cost m ξ ^ 2) :=
      .of_forall (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    ugrow [e, k, u]
  apply Pool.integral
  pool_with [lower_pool hm h, Pool.of_lone (h.mono fun k => (test_high k).integrable)
    (.of_forall (high_nonneg ξ))]
  intro x t k w
  rcases caseEv (x ∈ ball m) with hx|hx
  · have j := w
    change R x ^ 2 * hs (D (D ξ) x) ≲ _ at j
    have s : Ev (‖D (D ξ) x‖^2 ≤ hs (D (D ξ) x)) := .of_forall (hs_lower _)
    unfold size2
    ugrow [s, j, b, k hx, u, local_bound hm hx]
  · have e := (h.and hx).mono fun r => size2_off r.1 r.2
    ugrow [e]

end
end EllipseProof

public theorem ellipse : Ellipse :=
  ⟨fun hp => fun h => EllipseProof.hardy hp h,
    EllipseProof.coercive, fun hm => fun h => EllipseProof.strong hm h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Slab.ellipse

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
