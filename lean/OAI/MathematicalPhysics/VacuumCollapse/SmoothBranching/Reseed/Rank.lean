module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Flux estimates for Kerr density

Following Ig. Soft flux through an annulus,
linearization and nonlinear error estimate, geometric telescoping.

The first part (`Rank`) concerns the charges of the explicit tail
coefficients.
We start with basic calculus of the fluxes, including behavior
under (negative as well as positive) scaling. We evaluate the dipole
response to the second-order metric correction without ever differentiating
its even piece. Then, testing on the parameter (mass/tilt or center/spin)
itself as needed, we obtain full rank by direct positivity.

The second part (`Echo`) concerns general flux comparisons.
The main comparison is `Pairing.error`, a balance law between the
two regions where two steps φ and ψ transition. In effect:

* Test the residual against the plateau weight φ−ψ times
  infinitesimal symmetries.
* To order five (in τ), replace it by the flat linearization
  applied to the difference of the data from the reference data.
* Use the divergence structure to integrate by parts: this compares
  the soft fluxes (relative to the reference) through those transitions.

We use this both for the telescoping argument across scales, and
in an individual glue, to relate its charges to the incoming and
outgoing fluxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise _root_.Matrix _root_.ContDiff
open _root_.Filter Topology MeasureTheory _root_.Set

namespace Flux

/-! ## Basic flux calculus -/

section

def E (d : Data) (x : V 3) : V 3 :=
  fun j => ∑ i, pd i (H d) x i j

def J (d : Data) (x n : V 3) : Ten :=
  let e := E d x ⬝ᵥ n
  let p := K d x *ᵥ n
  ((e, p), (e • x - H d x *ᵥ n, x ⨯₃ p))

lemma J_dir (d x) : J d x (dir x) = boundary d x := by
  have : E d x ⬝ᵥ dir x = ∑ i, ∑ j, pd i (H d) x i j * dir x j := by
    simp only [dotProduct, E, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [J, this, boundary]

lemma J_neg (d x n) : J d x (-n) = -J d x n := by
  simp [J, Matrix.mulVec_neg, sub_eq_add_neg]
  rw [add_comm]

lemma J_zoom (c : ℝ) (d x n) :
    J (zoom c d) x n =
      (c • (J d (c • x) n).1, (J d (c • x) n).2) := by
  have hH : H (zoom c d) = fun y => H d (c • y) := rfl
  have hK : K (zoom c d) x = c • K d (c • x) := by
    simp [K, Data.k, zoom, smul_sub, mul_smul]
  have hE : E (zoom c d) x = c • E d (c • x) := by
    funext j
    simp only [E, hH, pd, fderiv_comp_smul, smul_apply,
      Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum]
  simp [-smul_left_cancel_iff, J, hE, hH, hK, Matrix.smul_mulVec, smul_dotProduct, mul_smul]
  rw [smul_comm]

variable {d g : Data} {x : V 3}

lemma J_add (hd : ContDiffAt ℝ 1 d x) (hg : ContDiffAt ℝ 1 g x) (n) :
    J (d + g) x n = J d x n + J g x n := by
  have hH : H (d + g) = H d + H g := by
    funext y
    simp [H, Data.h, add_smul]; abel
  have hK : K (d + g) x = K d x + K g x := by
    simp [K, Data.k, add_smul]; abel
  have hE : E (d + g) x = E d x + E g x := by
    ext j
    simp only [E, hH, pd_add ((contDiffAt_H hd).differentiableAt one_ne_zero)
      ((contDiffAt_H hg).differentiableAt one_ne_zero), Matrix.add_apply,
      Finset.sum_add_distrib, Pi.add_apply]
  simp [J, hH, hK, hE, Matrix.add_mulVec, add_dotProduct, add_smul,
    add_sub_add_comm]

lemma J_smul (c : ℝ) (d x n) : J (c • d) x n = c • J d x n := by
  have hH : H (c • d) = c • H d := by
    funext y
    simp [H, Data.h, smul_sub, mul_smul]
  have hK : K (c • d) x = c • K d x := by
    simp [K, Data.k, smul_sub, mul_smul]
  have hE : E (c • d) x = c • E d x := by
    ext j
    simp only [E, hH, pd_const_smul, Matrix.smul_apply, Pi.smul_apply, Finset.smul_sum]
  simp [J, hH, hK, hE, Matrix.smul_mulVec, smul_dotProduct, mul_smul, smul_sub]

lemma flux_add (hd : ContDiffOn ℝ 1 d neck) (hg : ContDiffOn ℝ 1 g neck) :
    flux (d + g) = flux d + flux g := by
  rw [flux, flux, flux, ← integral_add (integrable_flux hd) (integrable_flux hg)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h : deriv step (rad x) = 0
  · simp [h]
  · have hx := isOpen_neck.mem_nhds (mem_neck_of_rad (step_ok.deriv_support h))
    simp only [← J_dir, J_add (hd.contDiffAt hx) (hg.contDiffAt hx), smul_add]

lemma flux_smul (c : ℝ) (d) : flux (c • d) = c • flux d := by
  rw [flux, flux, ← integral_smul]
  simp only [← J_dir, J_smul]
  exact integral_congr_ae (.of_forall fun x => smul_comm ..)

end

lemma parity {d : Data} (hd : ContDiffOn ℝ 1 d neck)
    (he : zoom (-1) d = d) : (flux d).2 = 0 := by
  rw [flux, snd_integral (integrable_flux hd)]
  rw [← self_eq_neg, ← integral_neg]
  have hc := volume.integral_comp_smul
    (fun x => (deriv step (rad x) • boundary d x).2) (-1)
  simp only [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hc
  rw [← hc]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hj : (J d (-x) (dir x)).2 = (J d x (dir x)).2 := by
    simpa only [he, neg_one_smul, neg_neg] using congrArg Prod.snd (J_zoom (-1) d (-x) (dir x))
  simp only [neg_one_smul, rad_neg, ← J_dir, dir_neg, J_neg, Prod.smul_snd, Prod.snd_neg, hj,
    smul_neg]

end Flux

namespace Rank

open Flux
open _root_.Matrix (vecMulVec)

/-! ## Even-odd split -/

def odd (m : ℝ) (q : Dip) : Data :=
  fun x =>
    let n := dir x
    let c := q.2 ⨯₃ n
    ((2*m*(q.1 ⬝ᵥ n) / rad x ^ 2) • 1,
      (-3*m / rad x ^ 3) • (vecMulVec n c + vecMulVec c n))

def even (a : V 3) : Data :=
  fun x =>
    let n := dir x
    let c := a ⨯₃ n
    ((rad x ^ 2)⁻¹ •
      ((a ⬝ᵥ n)^2 • 1 - (a ⬝ᵥ a) • vecMulVec n n + vecMulVec c c), 0)

lemma split (m q) : A m q = odd m q + even q.2 := by
  funext x
  simp [A, odd, even]

variable {x : V 3}

lemma positive (hx : x ∈ neck) : 0 < rad x := hx.1.trans' (by norm_num)

lemma cd_dyad {f g : V 3 → V 3}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => vecMulVec (f y) (g y)) x :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg j)

lemma cd_odd (m q) : ContDiffOn ℝ ∞ (odd m q) neck := by
  intro x hx
  have hr := positive hx
  have h := rad_pos_iff.mp hr
  have hn : ContDiffAt ℝ ∞ dir x := contDiffAt_dir h
  have hc := contDiffAt_cross (contDiffAt_const (c := q.2)) hn
  have hu := ((contDiffAt_const (c := 2*m)).mul ((contDiffAt_const (c := q.1)).dotProduct hn)).div
    ((contDiffAt_rad h).pow 2) (pow_ne_zero _ hr.ne')
  apply ContDiffAt.contDiffWithinAt
  exact (hu.smul contDiffAt_const).prodMk
    ((contDiffAt_const.div ((contDiffAt_rad h).pow 3) (pow_ne_zero _ hr.ne')).smul
      ((cd_dyad hn hc).add (cd_dyad hc hn)))

lemma cd_even (a) : ContDiffOn ℝ ∞ (even a) neck := by
  intro x hx
  have hr := positive hx
  have h := rad_pos_iff.mp hr
  have hn : ContDiffAt ℝ ∞ dir x := contDiffAt_dir h
  have hc := contDiffAt_cross (contDiffAt_const (c := a)) hn
  have hu := ((contDiffAt_const (c := a)).dotProduct hn).pow 2
  apply ContDiffAt.contDiffWithinAt
  exact ((((contDiffAt_rad h).pow 2).inv (pow_ne_zero _ hr.ne')).smul
    (((hu.smul contDiffAt_const).sub ((contDiffAt_const (c := a ⬝ᵥ a)).smul (cd_dyad hn hn))).add
      (cd_dyad hc hc))).prodMk contDiffAt_const

lemma cd_B (m r) : ContDiffOn ℝ ∞ (B m r) neck := by
  intro x hx
  have hr := positive hx
  have h := rad_pos_iff.mp hr
  have hn : ContDiffAt ℝ ∞ dir x := contDiffAt_dir h
  have hv : ContDiffAt ℝ ∞ (fun _ => r.2) x := contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  exact ((contDiffAt_const.div (contDiffAt_rad h) hr.ne').smul contDiffAt_const).prodMk
    ((contDiffAt_const.div ((contDiffAt_rad h).pow 2) (pow_ne_zero _ hr.ne')).smul
      (((contDiffAt_const (c := (2 : ℝ))).smul ((cd_dyad hn hv).add (cd_dyad hv hn))).sub
        ((hv.dotProduct hn).smul contDiffAt_const)))

lemma flux_even (a) : (flux (even a)).2 = 0 := by
  refine parity ((cd_even a).of_le (by decide)) ?_
  funext x; simp [zoom, even, Data.h, Data.k, -cross_anticomm]

lemma flux_B (m r) : (flux (B m r)).2 = 0 := by
  refine parity ((cd_B m r).of_le (by decide)) ?_
  funext x; simp [zoom, B, Data.h, Data.k, sub_eq_add_neg]

/-! ## Pointwise readout -/

lemma dyad (u v w : V 3) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  ext; simp [mul_comm]

lemma energy_trace {d : Data} {f : V 3 → ℝ}
    (h : H d = fun y => f y • 1)
    (hf : DifferentiableAt ℝ f x) (n) :
    E d x ⬝ᵥ n = fderiv ℝ f x n := by
  simp [fderiv_apply_eq_sum_pd, E, dotProduct, h, pd_smul_const hf,
    Matrix.one_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma radial {d : Data} {f : V 3 → ℝ} (k : ℕ)
    (h : H d = fun y => f y • 1) (hf : DifferentiableAt ℝ f x)
    (s : ∀ c : ℝ, 0 < c → c ^ k * f (c • x) = f x) :
    E d x ⬝ᵥ dir x = -(rad x)⁻¹ * k * f x := by
  have t : HasDerivAt (fun c : ℝ => f (c • x)) (fderiv ℝ f x x) 1 := by
    have hu : HasDerivAt (fun c : ℝ => c • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    exact HasFDerivAt.comp_hasDerivAt 1 (by simpa using hf.hasFDerivAt) hu
  have h0 := ((hasDerivAt_pow k (1 : ℝ)).mul t).congr_of_eventuallyEq
    (f₁ := fun _ => f x) ((lt_mem_nhds zero_lt_one).mono fun c hc => (s c hc).symm)
  have hu := h0.unique (hasDerivAt_const ..)
  simp only [one_pow, one_mul, one_smul, mul_one] at hu
  rw [energy_trace h hf, dir, map_smul, smul_eq_mul]
  linear_combination (rad x)⁻¹ * hu

lemma B_mono (m r) (hx : x ≠ 0) :
    (boundary (B m r) x).1 =
      (rad x ^ 2)⁻¹ • ((-4*r.1, (2*m) • r.2) : Mono) := by
  have hu := rad_eq_one.mp (rad_dir hx)
  have hr := (rad_pos_iff.mpr hx).ne'
  rw [← J_dir]
  have h : H (B m r) = fun y => (4*r.1 / rad y) • 1 := by
    funext y
    simp [H, B, Data.h]
    module
  apply Prod.ext
  · simp only [J, Prod.smul_fst, smul_eq_mul]
    rw [radial 1 h ((contDiffAt_const.div (contDiffAt_rad hx) hr).differentiableAt one_ne_zero)]
    · simp [div_eq_mul_inv]
      ring
    · intro c hc
      rw [rad_smul, abs_of_pos hc]
      field_simp
  · simp [J, B, K, Data.k, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.add_mulVec, dyad, Matrix.trace_vecMulVec, hu]
    rw [dotProduct_comm (dir x) r.2]
    module

lemma odd_dip (m q) (hx : x ≠ 0) :
    (boundary (odd m q) x).2 =
      (rad x ^ 2)⁻¹ •
      (((-12*m*(q.1 ⬝ᵥ dir x)) • dir x,
        (-3*m) • (dir x ⨯₃ (q.2 ⨯₃ dir x))) : Dip) := by
  have hu := rad_eq_one.mp (rad_dir hx)
  have hr := (rad_pos_iff.mpr hx).ne'
  rw [← J_dir]
  have h : H (odd m q) = fun y => (4*m*(q.1 ⬝ᵥ dir y) / rad y ^ 2) • 1 := by
    funext y
    simp [H, odd, Data.h]
    module
  apply Prod.ext
  · simp only [J, Prod.smul_fst]
    rw [radial 2 h]
    · rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dir]
      norm_num
      module
    · exact ((contDiffAt_const.mul (contDiffAt_const.dotProduct (contDiffAt_dir hx))).div
        ((contDiffAt_rad hx).pow 2) (pow_ne_zero _ hr)).differentiableAt one_ne_zero
    · intro c hc
      rw [rad_smul, dir_smul hc, abs_of_pos hc]
      field_simp
  · have hz : (q.2 ⨯₃ dir x) ⬝ᵥ dir x = 0 := by rw [dotProduct_comm, dot_cross_self]
    simp [J, odd, K, Data.k, Matrix.smul_mulVec, Matrix.add_mulVec, dyad,
      Matrix.trace_vecMulVec, hu, hz, dot_cross_self, -cross_anticomm]
    simp only [dir, map_smul, LinearMap.smul_apply]
    module

/-! ## Passing through the radial weight -/

lemma slope : ∃ r > 0, deriv step r ≠ 0 := by
  have h : ∃ r, deriv step r ≠ 0 := by
    by_contra! h
    have h' := is_const_of_deriv_eq_zero (step_ok.smooth.differentiable (by decide))
      h 0.8 0.9
    rw [step_ok.zero le_rfl, step_ok.one le_rfl] at h'
    exact zero_ne_one h'
  obtain ⟨r, hr⟩ := h
  exact ⟨r, lt_of_lt_of_le (by norm_num) (step_ok.deriv_support hr).1, hr⟩

def axis (i : Fin 3) : V 3 := Pi.single i 1

lemma unit (i) : rad (axis i) = 1 := rad_eq_one.mpr (by simp [axis])

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- The angular readout T can depend on the normal. It's OK to have rank defects at
-- individual angles. For every parameter we use a scalar test on its readout,
-- positive semidefinite pointwise with trivial joint null space on the three axes.

lemma nonsingular
    (f : F → V 3 → F)
    (T : V 3 → F →ₗ[ℝ] F)
    (price : F → F →ₗ[ℝ] ℝ)
    (cont : ∀ p x, rad x ∈ Icc 0.8 0.9 → ContinuousAt (f p) x)
    (shape : ∀ p x, x ≠ 0 → f p x = (rad x ^ 2)⁻¹ • T (dir x) p)
    (nonneg : ∀ p n, 0 ≤ price p (T n p))
    (axes : ∀ p, (∀ i, price p (T (axis i) p) = 0) → p = 0) :
    ∃ L : F ≃L[ℝ] F, ∀ p, (∫ x, deriv step (rad x) • f p x) = L p := by
  let g (p : F) (x : V 3) := deriv step (rad x) • f p x
  have hi (p) : Integrable (g p) := step_ok.integrable (cont p)
  have form (p x) : g p x = deriv step (rad x) • (rad x ^ 2)⁻¹ • T (dir x) p := by
    by_cases h : deriv step (rad x) = 0
    · simp [g, h]
    · have hx : x ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) (step_ok.deriv_support h).1)
      simp only [g, shape p x hx]
  let A : F →ₗ[ℝ] F :=
    { toFun := fun p => ∫ x, g p x
      map_add' p q := by
        rw [← integral_add (hi p) (hi q)]
        simp only [form, map_add, smul_add]
      map_smul' r p := by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [form, map_smul]
        module }
  suffices h : Function.Injective A from
    ⟨(LinearEquiv.ofBijective A ⟨h, LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv,
      fun _ => rfl⟩
  apply (injective_iff_map_eq_zero A).mpr
  intro p hp
  refine axes p (fun i => ?_)
  let P := LinearMap.toContinuousLinearMap (price p)
  have he : ∫ x, P (g p x) = 0 := by
    rw [P.integral_comp_comm (hi p), show ∫ x, g p x = 0 from hp, map_zero]
  have hn : 0 ≤ fun x => P (g p x) := by
    intro x; simp only [form, map_smul, smul_eq_mul, Pi.zero_apply]
    exact mul_nonneg step_ok.monotone.deriv_nonneg
      (mul_nonneg (by positivity) (nonneg _ _))
  obtain ⟨r, hr, h⟩ := slope
  let x := r • axis i
  have hrad : rad x = r := by rw [rad_smul, unit, abs_of_pos hr, mul_one]
  have hx : ContinuousAt (fun y => P (g p y)) x := by
    refine P.continuous.continuousAt.comp
      ((step_ok.cont_deriv.comp continuous_rad).continuousAt.smul (cont _ _ ?_))
    rw [hrad]
    exact step_ok.deriv_support h
  by_contra hne
  apply he.not_gt
  rw [integral_pos_iff_support_of_nonneg hn (P.integrable_comp (hi p))]
  apply volume.measure_pos_of_mem_nhds
  apply hx.eventually_ne
  have hdir : dir x = axis i := by rw [dir_smul hr, dir_eq (unit _)]
  simp only [form, map_smul, smul_eq_mul, hrad, hdir]
  exact mul_ne_zero h (mul_ne_zero (by positivity) hne)

end

lemma cont {d : Data} (h : ContDiffOn ℝ ∞ d neck)
    (x) (hx : rad x ∈ Icc 0.8 0.9) : ContinuousAt (boundary d) x :=
  let hi := mem_neck_of_rad hx
  (contDiffAt_boundary (l := 0)
    ((h.contDiffAt (isOpen_neck.mem_nhds hi)).of_le (by decide))
    (rad_pos_iff.mp (positive hi))).continuousAt

/-! ## Rank -/

variable {m : ℝ}

lemma mono (hm : 0 < m) :
    ∃ L : Mono ≃L[ℝ] Mono, ∀ r, (flux (B m r)).1 = L r := by
  let T (_ : V 3) : Mono →ₗ[ℝ] Mono :=
    { toFun := fun r => (-4*r.1, (2*m) • r.2)
      map_add' := by intros; simp [mul_add]
      map_smul' := by
        intro a p
        apply Prod.ext
        · simp; ring
        · exact smul_comm _ _ _ }
  let P (r : Mono) : Mono →ₗ[ℝ] ℝ :=
    { toFun := fun y => -r.1 * y.1 + r.2 ⬝ᵥ y.2
      map_add' := by intros; simp [dotProduct_add]; ring
      map_smul' := by intros; simp [dotProduct_smul]; ring }
  have e (r n) : P r (T n r) = 4 * r.1^2 + 2*m * rad r.2 ^ 2 := by
    simp [P, T, dotProduct_smul, rad_sq]
    ring
  simp_rw [flux, fst_integral (integrable_flux ((cd_B m _).of_le (by decide))), Prod.smul_fst]
  apply nonsingular _ T P (fun r x hx => (cont (cd_B m r) x hx).fst)
    (fun r _ => B_mono m r) (fun r n => by rw [e r n]; positivity)
  intro p h
  specialize h 0
  rw [e p (axis 0), add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h
  simpa [hm.ne', Prod.ext_iff] using h

lemma dip (hm : 0 < m) :
    ∃ L : Dip ≃L[ℝ] Dip, ∀ q, (flux (odd m q)).2 = L q := by
  let T (n : V 3) : Dip →ₗ[ℝ] Dip :=
    { toFun := fun q =>
        ((-12*m*(q.1 ⬝ᵥ n)) • n, (-3*m) • (n ⨯₃ (q.2 ⨯₃ n)))
      map_add' := by intros; simp [add_dotProduct, mul_add, add_smul]
      map_smul' := by
        intro a q
        apply Prod.ext <;> simp [-smul_left_cancel_iff, smul_dotProduct] <;> module }
  let P (q : Dip) : Dip →ₗ[ℝ] ℝ :=
    { toFun := fun y => -(q.1 ⬝ᵥ y.1) - q.2 ⬝ᵥ y.2
      map_add' := by intros; simp [dotProduct_add]; ring
      map_smul' := by intros; simp [dotProduct_smul]; ring }
  have e (q n) :
      P q (T n q) = 12*m * (q.1 ⬝ᵥ n)^2 + 3*m * rad (q.2 ⨯₃ n)^2 := by
    simp [P, T, dotProduct_smul, rad_sq]
    rw [← triple_product_permutation]
    ring
  simp_rw [flux, snd_integral (integrable_flux ((cd_odd m _).of_le (by decide))), Prod.smul_snd]
  apply nonsingular _ T P (fun q x hx => (cont (cd_odd m q) x hx).snd)
    (fun q _ => odd_dip m q) (fun q n => by rw [e]; positivity)
  intro q h
  have hz (i) : q.1 i = 0 ∧ q.2 ⨯₃ axis i = 0 := by
    specialize h i
    rw [e, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h
    simpa [hm.ne', axis] using h
  refine Prod.ext (funext fun i => (hz i).1) (funext fun i => ?_)
  obtain ⟨j, hj⟩ := exists_ne i
  have cr := cross_dot_cross q.2 (axis j) (axis i) (axis j)
  rw [(hz j).2] at cr
  simpa [axis, hj, Ne.symm hj] using cr.symm

public theorem works : RankAPI where
  smoothA m q := (split m q).symm ▸ (cd_odd m q).add (cd_even q.2)
  smoothB := cd_B
  rank {m} hm := by
    obtain ⟨L, hL⟩ := mono hm
    obtain ⟨R, hR⟩ := dip hm
    refine ⟨L, R, fun r => Prod.ext (hL r) (flux_B m r), fun q => ?_⟩
    rw [split, flux_add ((cd_odd m q).of_le (by decide)) ((cd_even _).of_le (by decide)),
      Prod.snd_add, flux_even, add_zero, hR]

end Rank

namespace Echo

open Flux Constraint ADS.Patch

/-! ## Divergence of the linearized currents -/

section
variable {d : Data} {x : V 3}

def axis (i : Fin 3) : V 3 := Pi.single i 1
def col (d : Data) (j : Fin 3) (x : V 3) := J d x (axis j)

def e (d : Data) (j : Fin 3) (x : V 3) : ℝ := E d x j

def h (d : Data) (j : Fin 3) (x : V 3) := H d x *ᵥ axis j
def k (d : Data) (j : Fin 3) (x : V 3) := K d x *ᵥ axis j

lemma col_eq (d j) :
    col d j = fun x => ((e d j x, k d j x), (e d j x • x - h d j x, x ⨯₃ k d j x)) := by
  funext x
  simp [col, e, h, k, J, axis]

variable (sm : ContDiffAt ℝ ∞ d x)
include sm

lemma cd_e (j) : ContDiffAt ℝ ∞ (e d j) x := by
  unfold e E
  exact ContDiffAt.sum fun i _ => (((contDiffAt_H sm).pd i (by simp)).matrix_elem i j)

lemma cd_h (j) : ContDiffAt ℝ ∞ (h d j) x :=
  (contDiffAt_H sm).matrix_mulVec contDiffAt_const

lemma cd_k (j) : ContDiffAt ℝ ∞ (k d j) x :=
  (contDiffAt_K sm).matrix_mulVec contDiffAt_const

lemma cd_col (j) : ContDiffAt ℝ ∞ (col d j) x := by
  rw [col_eq]
  exact ((cd_e sm j).prodMk (cd_k sm j)).prodMk
    ((((cd_e sm j).smul contDiffAt_id).sub (cd_h sm j)).prodMk
      (contDiffAt_cross contDiffAt_id (cd_k sm j)))

lemma pd_col (j) :
    pd j (col d j) x =
      ((pd j (e d j) x, pd j (k d j) x),
        (pd j (e d j) x • x + e d j x • axis j - pd j (h d j) x,
          axis j ⨯₃ k d j x + x ⨯₃ pd j (k d j) x)) := by
  have de := (cd_e sm j).differentiableAt (by decide)
  have dh := (cd_h sm j).differentiableAt (by decide)
  have dk := (cd_k sm j).differentiableAt (by decide)
  have di : DifferentiableAt ℝ id x := differentiableAt_id
  have dcr := (contDiffAt_cross contDiffAt_id (cd_k sm j)).differentiableAt (by decide)
  have dm : DifferentiableAt ℝ (e d j • id) x := de.smul di
  have db : DifferentiableAt ℝ (e d j • id - h d j) x := dm.sub dh
  have cross : IsBoundedBilinearMap ℝ (Function.uncurry (fun u v : V 3 => u ⨯₃ v)) :=
    isBoundedBilinearMap_of_linear crossProduct
  rw [col_eq]
  refine (pd_prodMk (de.prodMk dk) (db.prodMk dcr)).trans ?_
  rw [pd_prodMk de dk, pd_prodMk db dcr, pd_sub dm dh, pd_smul de di,
    cross.pd_comp di dk, pd_id]
  rfl

lemma div_k : ∑ j, pd j (k d j) x = (flatL d x).2 := by
  have dK := (contDiffAt_K sm).differentiableAt (by decide)
  unfold k
  simp only [pd_matrix_mulVec dK (differentiableAt_const _), pd_const, Matrix.mulVec_zero,
    add_zero]
  simp only [axis, Matrix.mulVec_single_one]
  ext i; rw [Finset.sum_apply]; rfl

variable (sym : ∀ᶠ y in 𝓝 x, (H d y).IsSymm)
include sym

lemma div_h : ∑ j, pd j (h d j) x = ∑ j, e d j x • axis j := by
  have dH := (contDiffAt_H sm).differentiableAt (by decide)
  unfold h
  simp only [pd_matrix_mulVec dH (differentiableAt_const _), pd_const, Matrix.mulVec_zero, add_zero]
  ext i
  simp [axis, Pi.single_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (pd_symm sym j).apply j i

lemma div_e : ∑ j, pd j (e d j) x = (flatL d x).1 := by
  have dH (i) := ((contDiffAt_H sm).pd i (show ∞ + 1 ≤ _ by simp)).differentiableAt (by decide)
  have sy (i j) : (pd j (pd i (H d)) x).IsSymm :=
    pd_symm (sym.eventually_nhds.mono fun _ h => pd_symm h i) j
  change _ = ∑ j, ∑ i, pd j (pd i (H d)) x j i
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold e E
  rw [pd_fun_sum (fun i _ => (dH i).matrix_elem i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_matrix_elem (dH i), (sy i j).apply j i]

omit sm sym in
lemma axes (n : V 3) : ∑ i, n i • axis i = n := by
  ext; simp [axis, Pi.single_apply, Finset.sum_apply]

omit sm sym in
lemma skew (sk : (K d x).IsSymm) : ∑ j, axis j ⨯₃ k d j x = 0 := by
  have ex (j) : axis j ⨯₃ k d j x = ∑ i, K d x i j • (axis j ⨯₃ axis i) := by
    rw [← axes (k d j x), map_sum]
    simp only [map_smul, k]
    simp [axis]
  simp only [ex]
  rw [← self_eq_neg]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sk.apply j i, ← smul_neg, cross_anticomm]

lemma div_col (sk : (K d x).IsSymm) :
    ∑ j, pd j (col d j) x = test x (flatL d x) := by
  simp only [pd_col sm, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, test,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    div_e sm sym, div_k sm, div_h sm sym, skew sk, ← Finset.sum_smul, ← map_sum,
    zero_add, add_sub_cancel_right, and_self]

end

lemma combine (d x n) : ∑ j, n j • col d j x = J d x n := by
  let L : V 3 →ₗ[ℝ] Ten :=
    { toFun := J d x
      map_add' := by
        intros
        simp [J, dotProduct_add, Matrix.mulVec_add, add_smul, add_sub_add_comm]
      map_smul' := by
        intros
        simp [J, dotProduct_smul, Matrix.mulVec_smul, mul_smul, smul_sub] }
  change ∑ j, n j • L (axis j) = L n
  simp only [← map_smul, ← map_sum, axes]

/-! ## Integrating with a compact weight -/

section
variable {f : V 3 → ℝ}

lemma integrable_weight {g : V 3 → Ten}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x => f x • g x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hc.smul_right
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.smul (hg x hx)
  · refine continuousAt_const.congr (f := fun _ => 0) ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

lemma ibp {g : Fin 3 → V 3 → Ten}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ∀ j, ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ (g j) x) :
    Integrable (fun x => f x • ∑ j, pd j (g j) x) ∧
    ∫ x, f x • ∑ j, pd j (g j) x = -∫ x, ∑ j, pd j f x • g j x := by
  have left j : Integrable (fun x => f x • pd j (g j) x) :=
    integrable_weight hf.continuous hc fun x hx =>
      ((hg j x hx).pd j (show ∞ + 1 ≤ ∞ by simp)).continuousAt
  have right j : Integrable (fun x => pd j f x • g j x) := by
    have sub : tsupport (pd j f) ⊆ tsupport f :=
      closure_minimal (fun x hx => tsupport_fderiv_subset ℝ
        (subset_closure (fun he => hx (by simp [pd, he])))) (isClosed_tsupport _)
    exact integrable_weight (hf.pd j (show ∞ + 1 ≤ ∞ by simp)).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) sub)
      fun x hx => (hg j x (sub hx)).continuousAt
  simp only [Finset.smul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => left i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => left i), integral_finsetSum _ (fun i _ => right i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (right j) (left j)
    (integrable_weight hf.continuous hc fun x hx => (hg j x hx).continuousAt)
    (fun x _ => hf.differentiable (by decide) x)
    fun x hx => (hg j x hx).differentiableAt (by decide)

end

/-! ## Exact comparison of fluxes -/

def flow (φ : ℝ → ℝ) (d : Data) := ∫ x, deriv φ (rad x) • boundary d x

def plateau (φ ψ : ℝ → ℝ) : V 3 → ℝ := (φ ∘ rad) - (ψ ∘ rad)

variable {a b : ℝ} {φ ψ : ℝ → ℝ}

lemma radial_pd (hφ : Step a b φ) (j : Fin 3) (x : V 3) :
    pd j (φ ∘ rad) x = deriv φ (rad x) * dir x j := by
  by_cases hx : x = 0
  · have hn : φ ∘ rad =ᶠ[𝓝 x] (0 : V 3 → ℝ) := by
      have : rad x < a := by simpa [hx] using hφ.pos
      exact (continuous_rad.continuousAt.eventually (ge_mem_nhds this)).mono fun y hy => hφ.zero hy
    rw [hn.pd_eq]; simp [hx, pd, dir]
  · rw [pd_comp (hφ.smooth.differentiable (by decide) _)
        ((contDiffAt_rad hx).differentiableAt (show (1 : ℕ∞ω) ≠ 0 by decide)),
      pd, fderiv_rad hx]
    simp [fderiv_eq_smul_deriv, mul_comm]

structure Pairing (a b : ℝ) (φ ψ : ℝ → ℝ) (U : Set (V 3)) : Prop where
  left : Step a b φ
  right : Step a b ψ
  op : IsOpen U
  inside {x : V 3} : rad x ∈ Icc a b → x ∈ U

namespace Pairing
variable {U : Set (V 3)}
variable (P : Pairing a b φ ψ U)
include P

lemma cd : ContDiff ℝ ∞ (plateau φ ψ) := P.left.radial.sub P.right.radial

lemma support : tsupport (plateau φ ψ) ⊆ rad ⁻¹' Icc a b := by
  refine closure_minimal (fun x hx => ⟨?_, ?_⟩) (isClosed_Icc.preimage continuous_rad)
  · exact le_of_not_gt fun h => hx (sub_eq_zero.mpr ((P.left.zero h.le).trans (P.right.zero h.le).symm))
  · exact le_of_not_gt fun h => hx (sub_eq_zero.mpr ((P.left.one h.le).trans (P.right.one h.le).symm))

lemma compact : HasCompactSupport (plateau φ ψ) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_tsupport _) fun _ hx => (P.support hx).2

lemma sub : tsupport (plateau φ ψ) ⊆ U := fun _ hx => P.inside (P.support hx)

lemma gradient (d x) :
    ∑ j, pd j (plateau φ ψ) x • col d j x =
      deriv φ (rad x) • boundary d x - deriv ψ (rad x) • boundary d x := by
  have dl : DifferentiableAt ℝ (φ ∘ rad) x := P.left.radial.differentiable (by decide) x
  have dr : DifferentiableAt ℝ (ψ ∘ rad) x := P.right.radial.differentiable (by decide) x
  simp only [plateau, pd_sub dl dr, radial_pd P.left, radial_pd P.right,
    sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, combine, J_dir]

lemma law {v w : Data} (gv : Good U v) (gw : Good U w) :
    Integrable (fun x => plateau φ ψ x • test x (flatL (v - w) x)) ∧
    ∫ x, plateau φ ψ x • test x (flatL (v - w) x) =
      flow ψ (v - w) - flow φ (v - w) := by
  have cd' x (hx : x ∈ U) : ContDiffAt ℝ ∞ (v - w) x :=
    (gv.smooth.sub gw.smooth).contDiffAt (P.op.mem_nhds hx)
  have co x (hx : rad x ∈ Icc a b) : ContinuousAt (boundary (v - w)) x :=
    (contDiffAt_boundary (l := ∞) (by simpa using cd' x (P.inside hx))
      (rad_pos_iff.mp (P.left.pos.trans_le hx.1))).continuousAt
  have sym x (hx : x ∈ U) : (H (v - w) x).IsSymm :=
    (Matrix.isSymm_one.smul _).sub <|
      Matrix.IsSymm.sub (gv.valid x hx).pos.1 (gw.valid x hx).pos.1
  have syK x (hx : x ∈ U) : (K (v - w) x).IsSymm :=
    ((gv.valid x hx).symm.sub (gw.valid x hx).symm).sub (Matrix.isSymm_one.smul _)
  have div x : plateau φ ψ x • (∑ j, pd j (col (v - w) j) x) =
      plateau φ ψ x • test x (flatL (v - w) x) := by
    by_cases hx : x ∈ U
    · rw [div_col (cd' x hx) ((P.op.eventually_mem hx).mono sym) (syK x hx)]
    · have : x ∉ tsupport (plateau φ ψ) := fun h => hx (P.sub h)
      simp [image_eq_zero_of_notMem_tsupport this]
  have t := ibp P.cd P.compact fun j x hx => cd_col (cd' x (P.sub hx)) j
  simp only [div, P.gradient, integral_sub (P.left.integrable co) (P.right.integrable co),
    neg_sub] at t
  exact t

lemma integral_res [Change.API] {v : Data} (gv : Good U v) :
    Integrable (fun x => plateau φ ψ x • test x (Res 0 v x)) :=
  integrable_weight P.cd.continuous P.compact fun _ hx =>
    (contDiffAt_test contDiffAt_id
      ((gv.res_cd P.op 0).contDiffAt (P.op.mem_nhds (P.sub hx)))).continuousAt

end Pairing

open Ultra

/-! ## Small integrals -/

variable {t : Hy ℝ}

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Hy F}

lemma scale (h : ‖u‖ ≺ t) : Near (𝓝 0) (t⁻¹ • u) :=
  (Asymptotics.isLittleO_norm_left.mp h.little.littleO).tendsto_inv_smul_nhds_zero

lemma of_scale (ht : Ev (t ≠ 0)) (h : Near (𝓝 0) (t⁻¹ • u)) : ‖u‖ ≺ t := by
  have m := (Bound.refl t).mul_strict (near_nhds_iff.mp h) ht
  refine (Bound.of_abs_le ?_).trans_strict (m.trans_bound (Bound.of_ev_eq (Ev.of_forall (mul_one _))))
  exact ht.mono fun hn => by
    rw [abs_mul, dist_zero_right, abs_norm, abs_norm, norm_smul,
      Real.norm_eq_abs, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hn)]

lemma small_integral {f : Hy (V 3 → F)} {s : Set (V 3)} (hs : IsCompact s) (ht : Ev (t ≠ 0))
    (supp : Ev (∀ x ∉ s, f x = 0))
    (small : ∀ (x : Hy (V 3)) (z), z ∈ s → Near (𝓝 z) x → ‖f x‖ ≺ t) :
    ‖∫ x, f x‖ ≺ t := by
  refine Little.strict (fun ε hε => ?_) ht
  let M := volume.real s
  have hm : 0 < M + 1 := by unfold M; positivity
  have unif : Ev (∀ x ∈ s, ‖f x‖ ≤ ε / (M + 1) * |t|) := by
    rw [ev_forall]
    intro x
    rw [ev_imp]
    intro hx
    obtain ⟨z, hz, h⟩ := near_of_isCompact hs hx
    exact ((small x z hz h).little (div_pos hε hm)).mono fun hu => (le_abs_self _).trans hu
  filter_upwards [supp, unif] with i hsupp hu
  rw [abs_norm, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine (norm_setIntegral_le_of_norm_le_const hs.measure_lt_top hu).trans ?_
  calc _ ≤ ε / (M + 1) * |t| * (M + 1) :=
             mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
       _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hm.ne']

end

lemma tends_boundary {v : Hy Data} {w : Data} {x : V 3} (hx : x ≠ 0)
    (hv : TendsCAt 2 uf @v w x) :
    TendsCAt 1 uf (fun _ => boundary v) (boundary w) x := by
  have hv' := hv.of_le (show 1 ≤ _ by decide)
  have tn : TendsCAt 1 uf (fun _ => dir) dir x := (contDiffAt_dir hx).tendsCAt
  have th : TendsCAt 2 uf (fun _ => H v) (H w) x :=
    (((hv.fst.post (contDiffAt_trace contDiffAt_id)).smul tendsCAt_fixed).sub hv.fst)
  have tk : TendsCAt 1 uf (fun _ => K v) (K w) x :=
    hv'.snd.sub ((hv'.snd.post (contDiffAt_trace contDiffAt_id)).smul tendsCAt_fixed)
  let s d y := ∑ i, ∑ j, pd i (H d) y i j * dir y j
  have te : TendsCAt 1 uf (fun _ => s v) (s w) x := by
    unfold s
    exact .sum fun i _ => .sum fun j _ =>
      ((((th.fderiv_right (by decide)).clm_apply tendsCAt_fixed).clm (entryL i j)).mul (tn.apply j))
  have tm := ((th.of_le (show 1 ≤ _ by decide)).prodMk tn).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  have tp := (tk.prodMk tn).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  exact (te.prodMk tp).prodMk
    (((te.smul tendsCAt_id).sub tm).prodMk
      ((tendsCAt_id.prodMk tp).post (contDiffAt_cross contDiffAt_fst contDiffAt_snd)))

lemma small_flux {d : Hy Data} (hd : SmallC 2 neck d t) : ‖flux d‖ ≺ t := by
  obtain ⟨b, hb, cb⟩ := hd
  have hc : IsCompact (rad ⁻¹' Icc 0.8 0.9 : Set (V 3)) :=
    (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ h => h.2
  refine small_integral hc hb.nz (Ev.of_forall ?_) ?_
  · intro _ x hx
    rw [not_not.mp (mt step_ok.deriv_support hx), zero_smul]
  intro x z hz hn
  let v : Hy Data := t⁻¹ • d
  have hc' : TendsCAt 2 uf @v 0 z := by
    have m (ε) (hε : 0 < ε) : Ev (PDE.CBall 2 neck v ε) := by
      filter_upwards [cb, hb.little hε, hb.nz] with _ h h' ht
      refine (h.smul t⁻¹).mono ?_
      rw [abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht), mul_comm]
      exact (le_abs_self _).trans h'
    exact tend_zero m (isOpen_neck.mem_nhds (mem_neck_of_rad hz))
  have hz0 : z ≠ 0 := rad_pos_iff.mp (step_ok.pos.trans_le hz.1)
  have h := (hn.map_nhds (step_ok.cont_deriv.comp continuous_rad).continuousAt).smul
    ((tends_boundary hz0 hc').near hn)
  have bz : boundary 0 z = 0 := by
    rw [← J_dir]
    simpa using J_smul 0 0 z (dir z)
  rw [bz, smul_zero] at h
  refine of_scale hb.nz (h.congr (Ev.of_forall ?_))
  simp only [v, ← J_dir, J_smul]
  exact smul_comm ..

lemma linear {d g h : Hy Data} {a b : Hy ℝ}
    (hg : Ev (ContDiffOn ℝ ∞ g neck)) (hh : Ev (ContDiffOn ℝ ∞ h neck))
    (s : SmallC 2 neck (d - a • g - b • h) t) :
    ‖flux d - a • flux g - b • flux h‖ ≺ t := by
  refine (Bound.of_ev_eq ?_).trans_strict (small_flux s)
  obtain ⟨_, _, hs⟩ := s
  filter_upwards [hg, hh, hs] with _ cg ch cs
  have ca : ContDiffOn ℝ 1 (a • g) neck :=
    contDiffOn_const.smul (cg.of_le (by decide))
  have cb : ContDiffOn ℝ 1 (b • h) neck :=
    contDiffOn_const.smul (ch.of_le (by decide))
  rw [sub_sub, ← flux_smul, ← flux_smul, ← flux_add ca cb]
  congr 1
  rw [sub_eq_iff_eq_add,
    ← flux_add (g := a • g + b • h) (cs.contDiffOn.of_le (by decide)) (ca.add cb)]
  simp only [sub_sub, sub_add_cancel]

/-! ## Flow across two annuli, nonlinear error estimate -/

def localCharge (φ ψ : ℝ → ℝ) (v : Data) :=
  ∫ x, plateau φ ψ x • test x (Res 0 v x)

variable {U : Set (V 3)} {n : Hy ℕ} {m : ℝ}

section
variable [ADS.Patch.API]

lemma error_point (ho : IsOpen U) (sub : U ⊆ shell)
    (hn : Huge n) (base_ok : Baseline m n)
    {v : Hy Data} (good : Ev (Good U v))
    (small : SmallC 2 U (v - base m n) (τ n ^ 3))
    {x : Hy (V 3)} (hx : Ev (x ∈ U)) :
    ‖Res 0 v x - flatL (v - base m n) x‖ ≺ τ n ^ 5 := by
  obtain ⟨δ,hδ,C,_,est⟩ := API.flat_estimate
  let jb : Hy ℝ := jnorm 2 (base m n - Data.euclidean) x
  let jv : Hy ℝ := jnorm 2 (v - Data.euclidean) x
  have wb := (base_ok.near 2).restrict sub
  have wv : BigC 2 U (v - Data.euclidean) (τ n ^ 2) := by
    simpa only [sub_add_sub_cancel] using
      (small.big.mono (hn.τ_pow (by decide)).bound).add wb
  let a : Hy ℝ := jb + jv
  have ha : a ≲ τ n ^ 2 := (wb.jet hx).add (wv.jet hx)
  have tiny : a ≺ 1 := by simpa using ha.trans_strict (hn.τ_pow (by decide : 0 < 2))
  have h := (ha.const_mul C).mul_strict (small.jet hx)
    (Ev.of_forall (pow_ne_zero _ (τ_pos _).ne'))
  simp only [← pow_add] at h
  refine (Bound.of_le (Ev.of_forall (norm_nonneg _)) ?_).trans_strict h
  filter_upwards [tiny.little hδ, hx, good, base_ok.vac] with _ e xU g vac
  have hb := vac.mono (sub.trans shell_exterior)
  rw [← sub_zero (Res 0 v x), ← hb.res xU]
  have b0 : 0 ≤ jb := jnorm_nonneg ..
  have v0 : 0 ≤ jv := jnorm_nonneg ..
  exact est ho xU g hb.good ((le_abs_self _).trans (by simpa using e))
    (by rw [abs_zero]; exact add_nonneg b0 v0)
    (le_add_of_nonneg_left b0) (le_add_of_nonneg_right v0)

variable [Change.API]

lemma Pairing.error (P : Pairing a b φ ψ U) (sub : U ⊆ shell)
    (hn : Huge n) (base_ok : Baseline m n)
    {v : Hy Data} (good : Ev (Good U v))
    (small : SmallC 2 U (v - base m n) (τ n ^ 3)) :
    ‖localCharge φ ψ v -
      (flow ψ (v - base m n) - flow φ (v - base m n))‖ ≺ τ n ^ 5 := by
  let err : Hy Source := Res 0 v - flatL (v - base m n)
  let F : Hy (V 3 → Ten) := fun x => plateau φ ψ x • test x (err x)
  have nz : Ev (τ n ^ 5 ≠ 0) := Ev.of_forall (pow_ne_zero _ (τ_pos _).ne')
  have bound : ‖∫ x, F x‖ ≺ τ n ^ 5 := by
    refine small_integral P.compact nz (Ev.of_forall ?_) ?_
    · intro _ x hx
      simp only [F, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    intro x z hz hnz
    have e : Near (𝓝 0) ((τ n ^ 5)⁻¹ • err x) :=
      scale (error_point P.op sub hn base_ok good small (hnz.mem (P.op.mem_nhds (P.sub hz))))
    have h := (hnz.map_nhds P.cd.continuous.continuousAt).smul
      ((hnz.prodMk e).map_nhds continuous_test.continuousAt)
    simp only [Function.uncurry, test_zero, smul_zero, test_smul] at h
    exact of_scale nz (h.congr (Ev.of_forall (smul_comm ..)))
  refine (Bound.of_ev_eq ?_).trans_strict bound
  filter_upwards [good, base_ok.vac] with _ gv gb
  obtain ⟨h, eq⟩ := P.law gv (gb.mono (sub.trans shell_exterior)).good
  rw [← eq, localCharge, ← integral_sub (P.integral_res gv) h]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [F]
  rw [← smul_sub]
  have he : test x (Res 0 v x) - test x (flatL (v - base m n) x) = test x (err x) := by
    rw [sub_eq_iff_eq_add, ← test_add]
    simp [err]
  rw [he]

lemma Pairing.vacuum (P : Pairing a b φ ψ U) (sub : U ⊆ shell)
    (hn : Huge n) (base_ok : Baseline m n)
    {v : Hy Data} (vac : Ev (Vac U v))
    (small : SmallC 2 U (v - base m n) (τ n ^ 3)) :
    ‖flow ψ (v - base m n) - flow φ (v - base m n)‖ ≺ τ n ^ 5 := by
  refine (Bound.of_ev_eq ?_).trans_strict (P.error sub hn base_ok (vac.mono Vac.good) small)
  filter_upwards [vac] with _ hv
  have eq : localCharge φ ψ v = 0 := by
    rw [localCharge, ← integral_zero (α := V 3) Ten]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport (plateau φ ψ)
    · simp [hv.res (P.sub hx), test_zero]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [eq, zero_sub, norm_neg]

end

/-! ## Balance for an actual glue -/

lemma widen {a' b'} (h : Step a b φ) (hp : 0 < a') (hl : a' ≤ a) (hr : b ≤ b') :
    Step a' b' φ :=
  ⟨hp, hl.trans_lt (h.lt.trans_le hr), h.smooth, fun hc => h.zero (hc.trans hl),
    fun hc => h.one (hr.trans hc), h.monotone⟩

lemma flow_congr {v w : Data} (s : Step a b φ)
    (eq : ∀ x, rad x ∈ Icc a b → v =ᶠ[𝓝 x] w) :
    flow φ v = flow φ w := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases z : deriv φ (rad x) = 0
  · simp [z]
  · have e := eq x (s.deriv_support z)
    have eH : H v =ᶠ[𝓝 x] H w :=
      e.mono fun y h => by simp only [H, Data.h, h]
    have eK : K v x = K w x := by simp only [K, Data.k, e.self_of_nhds]
    simp only [boundary, eH.pd_eq, eH.self_of_nhds, eK]

def lo := ramp 0.7 0.72
def hi := ramp 0.98 1

lemma low : Step 0.7 0.72 lo := step_ramp (by norm_num) (by norm_num)
lemma high : Step 0.98 1 hi := step_ramp (by norm_num) (by norm_num)

section
variable {i o w : Data} (h : Joined i o w)
include h

lemma near_in {x} (hx : rad x < 0.75) : w =ᶠ[𝓝 x] i :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono h.inner

lemma near_out {x} (hx : 0.95 < rad x) : w =ᶠ[𝓝 x] o :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono h.outer

lemma lo_eq (s : Data) : flow lo (w - s) = flow lo (i - s) :=
  flow_congr low fun _ hx => (near_in h (hx.2.trans_lt (by norm_num))).sub .rfl

lemma hi_eq (s : Data) : flow hi (w - s) = flow hi (o - s) :=
  flow_congr high fun _ hx => (near_out h (lt_of_lt_of_le (by norm_num) hx.1)).sub .rfl

lemma actual [SecondAPI] (vi : i.SmoothVac) (vo : Vac exterior o) :
    localCharge lo hi w = charge w := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases z : Res 0 w x = 0
  · simp [z, test_zero]
  have ml : 0.75 ≤ rad x := by
    refine le_of_not_gt fun hx => z ?_
    rw [res_congr 0 (near_in h hx)]
    exact (vac_univ.mpr vi).res (mem_univ _)
  have mr : rad x ≤ 0.95 := by
    refine le_of_not_gt fun hx => z ?_
    rw [res_congr 0 (near_out h hx)]
    exact vo.res (hx.trans' (by norm_num))
  simp [plateau, low.one (le_trans (by norm_num) ml), high.zero (mr.trans (by norm_num))]

end

lemma strict_add {x y : Hy Ten} (hx : ‖x‖ ≺ t) (hy : ‖y‖ ≺ t) : ‖x + y‖ ≺ t :=
  (Bound.of_le (Ev.of_forall (norm_nonneg _))
    (Ev.of_forall (norm_add_le ..))).trans_strict (hx.add hy)

lemma balance [SecondAPI] [ADS.Patch.API] [Change.API]
    {j : ℕ} (hn : Huge n) (base_ok : Baseline m n)
    {i : Hy Data} {p : Hy Ten} {o w : Hy Data}
    (in_ok : Stock j m n i) (out_ok : Sends m n p o)
    (join : Join j m n i o w) :
    ‖normalize n (charge w)
      - (normalize n (flux (o - base m n)) - normalize n (flux (i - base m n)))‖ ≺ 1 := by
  have l : Step 0.7 1 lo := widen low (by norm_num) le_rfl (by norm_num)
  have c : Step 0.7 1 step := widen step_ok l.pos (by norm_num) (by norm_num)
  have r : Step 0.7 1 hi := widen high l.pos (by norm_num) le_rfl
  have pair {u v} (hu : Step 0.7 1 u) (hv : Step 0.7 1 v) : Pairing 0.7 1 u v neck :=
    ⟨hu, hv, isOpen_neck, fun hx =>
      ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩⟩
  have on_w := (pair l r).error neck_shell hn base_ok
    (join.joined.mono fun h => ⟨h.smooth.contDiffOn, fun x _ => h.valid x⟩) join.near
  have on_i := (pair l c).vacuum neck_shell hn base_ok
    (in_ok.vac.mono fun h => h.mono neck_band) (in_ok.near.restrict neck_band)
  have on_o := (pair c r).vacuum neck_shell hn base_ok
    (out_ok.vac.mono fun h => h.mono neck_exterior) (out_ok.near 2)
  let E : Hy Ten := charge w - (flux (o - base m n) - flux (i - base m n))
  have small : ‖E‖ ≺ τ n ^ 5 := by
    refine (Bound.of_ev_eq ?_).trans_strict (strict_add (strict_add on_w on_i) on_o)
    filter_upwards [join.joined, in_ok.global_vac, out_ok.vac] with _ h vi vo
    rw [actual h vi vo, lo_eq h, hi_eq h]
    simp only [E, flux, flow]
    congr 1
    abel
  have conv : Near (𝓝 0) (normalize n E) :=
    ((scale small).map_nhds continuousAt_fst).prodMk
      ((scale (small.trans (hn.τ_pow (by decide : 4 < 5)))).map_nhds continuousAt_snd)
  have nsub (k) (x y) : normalize k (x - y) = normalize k x - normalize k y := by
    simp [normalize, smul_sub]
  simpa only [dist_zero_right, E, nsub] using (near_nhds_iff.mp conv)

/-! ## Scaling -/

def stretch := ramp 1.6 1.8

lemma wider : Step 1.6 1.8 stretch := step_ramp (by norm_num) (by norm_num)

lemma stretched (r : ℝ) : deriv step r = deriv stretch (2 * r) * 2 := by
  have e : step = stretch ∘ fun s => 2 * s := by
    funext s
    simp only [step, stretch, ramp, Function.comp_apply]
    congr 1
    ring
  rw [e, deriv_comp r (wider.smooth.differentiable (by decide) _) (by fun_prop)]
  simp

def amplify (z : Ten) : Ten := ((2:ℝ) • z.1, (4:ℝ) • z.2)

lemma integral_amplify (F : V 3 → Ten) :
    ∫ x, amplify (F x) = amplify (∫ x, F x) := by
  let A : Ten ≃L[ℝ] Ten :=
    (Units.mk0 (2:ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ Mono).prodCongr
      (Units.mk0 (4:ℝ) (by norm_num) • ContinuousLinearEquiv.refl ℝ Dip)
  exact A.integral_comp_comm F

lemma flow_stretch (d) : flow stretch d = amplify (flux (zoom 2 d)) := by
  let f x := deriv stretch (rad x) • boundary d x
  have hc : ∫ x, f ((2:ℝ) • x) = (8:ℝ)⁻¹ • ∫ x, f x := by
    rw [volume.integral_comp_smul]
    norm_num [V]
  change ∫ x, f x = _
  rw [← smul_inv_smul₀ (by norm_num : (8:ℝ) ≠ 0) (∫ x, f x), ← hc, flux,
    ← integral_amplify, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [f, amplify, rad_smul, abs_of_pos (show (0:ℝ) < 2 by norm_num), stretched,
    ← J_dir, dir_smul (show (0:ℝ) < 2 by norm_num), J_zoom]
  apply Prod.ext <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_smul] <;>
    congr 1 <;> ring

def signal (m : ℝ) (d : Data) (k : ℕ) := flux (zoom (R k) d - base m k)

lemma zoom_sub (k : ℕ) (d) :
    zoom 2 (zoom (R k) d - base m k) = zoom (R (k+1)) d - base m (k+1) := by
  funext x
  simp only [base, zoom, Data.h, Data.k, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, smul_sub,
    smul_smul, R, pow_succ, mul_comm (2:ℝ)]
  rfl

lemma increment [ADS.Patch.API] [Change.API] (hn : Huge n) (base_ok : Baseline m n)
    {d : Data} (ok : Light m n (zoom (R n) d)) :
    ‖amplify (signal m d (n+1)) - signal m d n‖ ≺ τ n ^ 5 := by
  have P : Pairing 0.8 1.8 step stretch band :=
    ⟨widen step_ok step_ok.pos le_rfl (by norm_num), widen wider step_ok.pos (by norm_num) le_rfl,
      isOpen_band,
      fun hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩⟩
  simpa only [flow_stretch, zoom_sub] using! P.vacuum band_shell hn base_ok ok.vac ok.near

/-! ## Telescoping -/

lemma τnz (n : Hy ℕ) (k : ℕ) : Ev (τ n ^ k ≠ 0) :=
  Ev.of_forall (pow_ne_zero _ (τ_pos _).ne')

lemma geometric {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → F) {k : ℕ} (hk : 0 < k)
    (inc : ∀ n : Hy ℕ, Huge n → ‖f (n+1) - f n‖ ≺ τ n ^ k) :
    ∃ z, Tendsto f atTop (𝓝 z) ∧
      ∀ n : Hy ℕ, Huge n → ‖f n - z‖ ≺ τ n ^ k := by
  let r := (√2)⁻¹ ^ k
  have hr : r < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two) hk.ne'
  have geom (n) : τ n ^ k = r ^ n := by
    have sq : √((2:ℝ)^n) = (√2)^n := by
      rw [← Real.sqrt_sq (show 0 ≤ (√2)^n by positivity),
        pow_right_comm (√2), Real.sq_sqrt (by norm_num)]
    rw [τ, R, sq, ← inv_pow, pow_right_comm]
  have seq {c} (hc : 0 < c) :
      ∀ᶠ i in atTop, ∀ j, dist (f (j+i)) (f (j+1+i)) ≤ (c * τ i ^ k) * r ^ j := by
    have e : ∀ᶠ i in atTop, ‖f (i+1) - f i‖ ≤ c * τ i ^ k :=
      eventually_iff_near.mpr fun i hi => ((inc i hi).little hc).mono fun h => by
        rwa [abs_norm, abs_of_pos (pow_pos (τ_pos _) _)] at h
    filter_upwards [eventually_forall_ge_atTop.mpr e] with i hi
    intro j
    rw [dist_comm, dist_eq_norm, add_right_comm, mul_assoc, geom, ← pow_add, ← geom, add_comm i]
    exact hi _ (by omega)
  obtain ⟨i, hi⟩ := (seq zero_lt_one).exists
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (f := fun j => f (j+i)) hr hi)
  rw [tendsto_add_atTop_iff_nat] at hz
  refine ⟨z, hz, fun j hj => Little.strict (fun c hc => ?_) (τnz _ _)⟩
  have hr0 := sub_pos.mpr hr
  refine (Near.ev hj (seq (mul_pos hc hr0))).mono fun h => ?_
  have hd := dist_le_of_le_geometric_of_tendsto₀ _ _ hr h ((tendsto_add_atTop_iff_nat _).mpr hz)
  rw [zero_add, dist_eq_norm, mul_right_comm, mul_div_cancel_right₀ _ hr0.ne'] at hd
  rwa [abs_norm, abs_of_pos (pow_pos (τ_pos _) _)]

lemma limit_signal (F : ℕ → Ten)
    (small : ∀ n : Hy ℕ, Huge n → ‖F n‖ ≺ τ n ^ 3)
    (inc : ∀ n : Hy ℕ, Huge n → ‖amplify (F (n+1)) - F n‖ ≺ τ n ^ 5) :
    ∃ z : Dip, ∀ n : Hy ℕ, Huge n →
      ‖normalize n (F n) - ((0, z) : Ten)‖ ≺ 1 := by
  let g n := (τ n ^ 2)⁻¹ • (F n).1
  let h n := (τ n ^ 4)⁻¹ • (F n).2
  have s2 n : (τ (n+1) ^ 2)⁻¹ = (τ n ^ 2)⁻¹ * 2 := by rw [τ_sq, τ_sq]; simp [R, pow_succ]
  have s4 n : (τ (n+1) ^ 4)⁻¹ = (τ n ^ 4)⁻¹ * 4 := by
    rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, ← inv_pow, s2, mul_pow, inv_pow]
    norm_num
  have ig (n : Hy ℕ) (hn : Huge n) : ‖g (n+1) - g n‖ ≺ τ n ^ 3 := by
    refine of_scale (τnz ..) ?_
    refine ((scale (inc n hn)).map_nhds continuousAt_fst).congr (Ev.of_forall ?_)
    intro
    simp only [Prod.smul_fst, Prod.fst_sub, amplify, g, s2, mul_smul]
    rw [← smul_sub, smul_smul, ← mul_inv, ← pow_add]
  have ih (n : Hy ℕ) (hn : Huge n) : ‖h (n+1) - h n‖ ≺ τ n ^ 1 := by
    refine of_scale (τnz ..) ?_
    refine ((scale (inc n hn)).map_nhds continuousAt_snd).congr (Ev.of_forall ?_)
    intro
    simp only [Prod.smul_snd, Prod.snd_sub, amplify, h, s4, mul_smul]
    rw [← smul_sub, smul_smul, ← mul_inv, ← pow_add]
  obtain ⟨z,hz,_⟩ := geometric h (by decide) ih
  obtain ⟨w,hw,err⟩ := geometric g (by decide) ig
  refine ⟨z, fun n hn => ?_⟩
  have g0 : Near (𝓝 0) (g n) :=
    (scale ((small n hn).trans (hn.τ_pow (by decide : 2 < 3)))).map_nhds continuousAt_fst
  have gw : Near (𝓝 w) (g n) := hw.comp hn
  have := gw.unique g0
  subst w
  have e : Near (𝓝 0) ((τ n ^ 5)⁻¹ • (F n).1) := by
    simpa only [sub_zero, g, smul_smul, ← mul_inv, ← pow_add] using scale (err n hn)
  have d : Near (𝓝 z) (h n) := hz.comp hn
  simpa only [normalize, h, dist_eq_norm] using near_nhds_iff.mp (e.prodMk d)

public theorem works [SecondAPI] [ADS.Patch.API] [Change.API] : EchoAPI where
  balance := balance
  telescope {m} base_ok d ok := by
    obtain ⟨z,hz⟩ := limit_signal (signal m d)
      (fun _ hn => small_flux ((ok hn).near.restrict neck_band))
      (fun _ hn => increment hn (base_ok hn) (ok hn))
    exact ⟨z, fun hn => hz _ hn⟩
  linear := linear

end Echo

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Rank.works
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.Echo.works

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
