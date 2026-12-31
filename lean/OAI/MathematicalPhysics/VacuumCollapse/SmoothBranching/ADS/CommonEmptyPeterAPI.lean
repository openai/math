module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterRot

/-!
# Scalar spherical harmonics and the sine operator: interfaces

For S³ use `[S3.Peter]`. E.g., `S3.Peter.approx_through`,
`(S3.Peter.forTarget ℂ).project_eigen`.
For S² use `[S2.Peter]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open MeasureTheory Filter Matrix Set
open scoped Topology ContDiff ComplexConjugate Real Matrix.Norms.Elementwise

namespace S3

structure PeterOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Prop where
  -- Angular projectors
  project_deg {f : S3 → E} : Continuous f → ∀ n, HasDegree n (project n f)
  project_of_deg {f : S3 → E} {n} : HasDegree n f → ∀ m, project m f = if m = n then f else 0
  project_eigen {f : S3 → E} : Cm S3 2 f →
    ∀ n, project n (lap f) = (-(n:ℝ)*(n+2)) • project n f
  complete {f : S3 → E} : Continuous f → (∀ n, project n f = 0) → f = 0
  deg_iff {f : S3 → E} {n} :
    HasDegree n f ↔ Cm S3 2 f ∧ lap f = (-(n:ℝ)*(n+2)) • f
  smooth {f : S3 → E} {n} : HasDegree n f → Cm S3 ∞ f
  Qderiv_project {f : S3 → E} : Cm S3 1 f →
    ∀ i n, Qderiv i (project n f) = project n (Qderiv i f)
  project_left {f : S3 → E} : Continuous f →
    ∀ n p, project n (fun q => f (p*q)) = fun q => project n f (p*q)
  project_right {f : S3 → E} : Continuous f →
    ∀ n p, project n (fun q => f (q*p)) = fun q => project n f (q*p)
  project_inv {f : S3 → E} : Continuous f →
    ∀ n, project n (fun q => f q⁻¹) = fun q => project n f q⁻¹
  parity {f : S3 → E} {n} : HasDegree n f → ∀ p, f (-p) = (-1:ℝ)^n • f p
  -- Finite spectrum
  through_iff {f : S3 → E} {n} :
    Through n f ↔ Continuous f ∧ ∀ m > n, project m f = 0
  smooth_through {f : S3 → E} {n} : Through n f → Cm S3 ∞ f
  smul_const {f : S3 → ℝ} {n} : Through n f → ∀ a : E, Through n (fun q => f q • a)
  add {f g : S3 → E} {n} : Through n f → Through n g → Through n (f + g)
  smul {f : S3 → ℝ} {g : S3 → E} {m n} :
    Through m f → Through n g → Through (m+n) (fun q => f q • g q)
  -- Approximate identity
  approx_tendsto {f : S3 → E} : Continuous f →
    Tendsto (fun n => ∫ q, approx n q • f q ∂prob3) atTop (𝓝 (f 1))
  smooth_approx {f : S3 → E} : Continuous f →
    ∀ n, Through n (fun p => ∫ q, approx n (q⁻¹*p) • f q ∂prob3)
  -- Smooth convergence
  rapid {f : S3 → E} : Cm S3 ∞ f → ∀ (k : ℕ) w, ∃ C, ∀ (n : ℕ) q,
    (n+1:ℝ)^k * ‖Qderivs w (project n f) q‖ ≤ C
  hasSum {f : S3 → E} : Cm S3 ∞ f → ∀ q, HasSum (fun n => project n f q) (f q)
  -- Wave equation
  sine_right {f : S3 → E} : Continuous f → ∀ t p,
    sine t f p = Real.sin t • ∫ u, f (p * polar t u) ∂prob2
  sine_left {f : S3 → E} : Continuous f → ∀ t p,
    sine t f p = Real.sin t • ∫ u, f (polar t u * p) ∂prob2
  sine_zero (f : S3 → E) : sine 0 f = 0
  slopeSine_zero {f : S3 → E} : Continuous f → slopeSine 0 f = f
  sine_pi (f : S3 → E) (t p) : sine (t+π) f p = -sine t f (-p)
  cm_sine {k} : k ≤ ∞ → ∀ {f : S3 → E}, Cm S3 k f →
    Cm ESU k (fun x => sine x.1 f x.2)
  cm_sine_param {k} : k ≤ ∞ →
    ∀ {n} {M : Mfd n}, Reg M ∞ →
    ∀ {f : M × S3 → E}, Cm (M ×ᵐ S3) k f →
    Cm (M ×ᵐ ESU) k (fun x => sine x.2.1 (fun p => f (x.1, p)) x.2.2)
  Qderiv_sine {f : S3 → E} : Cm S3 1 f →
    ∀ i t, Qderiv i (sine t f) = sine t (Qderiv i f)
  hasDerivAt_sine {f : S3 → E} : Cm S3 1 f →
    ∀ t p, HasDerivAt (fun s => sine s f p) (slopeSine t f p) t
  wave {f : S3 → E} : Cm S3 2 f →
    ∀ t p, HasDerivAt (fun s => slopeSine s f p) (lap (sine t f) p - sine t f p) t
  Ederiv_sine {f : ESU → E} : Cm ESU 1 f →
    ∀ i s t p, Ederiv i (fun x => sine s (fun q => f (x.1,q)) x.2) (t,p) =
      sine s (fun q => Ederiv i f (t,q)) p
  sine_project {f : S3 → E} : Continuous f →
    ∀ t n, project n (sine t f) = (Real.sin ((n+1)*t) / (n+1)) • project n f

class Peter : Prop where
  forTarget (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : PeterOn E
  -- Matrix coefficients
  cm_spin (n) : Cm S3 ∞ (spin n)
  Qderiv_spin (n i q) : Qderiv i (spin n) q = Spin.gen n i * spin n q
  project_eq_synth {f : S3 → ℂ} : Continuous f → ∀ n, project n f = synth n (hat n f)
  spin_deg (n i j) : HasDegree n (fun q => spin n q i j)
  hat_synth (n A) : hat n (synth n A) = A
  synth_deg (n A) : HasDegree n (synth n A)
  kernel_symm (n p q) : kernel n p q = kernel n q p
  kernel_deg (n q) : HasDegree n (kernel n q)
  kernel_cont (n) : Continuous (Function.uncurry (kernel n))
  kernel_bound (n p q) : |kernel n p q| ≤ (n+1:ℝ)^2
  rotate_through (x i) : Through 2 (fun q => (S2.rotate q x).1 i)
  z_deg : HasDegree 1 z
  -- Finite spectral support implies finite interpolation.
  interpolate (n) :
    ∃ (k : ℕ) (p : Fin k → S3) (w : Fin k → S3 → ℝ), (∀ i, Through n (w i)) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : S3 → E},
      Through n f → ∀ q, f q = ∑ i, w i q • f (p i)
  approx_through (n) : Through n (approx n)
  approx_pos (n q) : 0 ≤ approx n q
  integral_approx (n) : ∫ q, approx n q ∂prob3 = 1
  -- Symmetry
  sine_adjoint {f g : S3 → ℂ} : Continuous f → Continuous g → ∀ t,
    ∫ p, sine t f p * g p ∂area3 = ∫ p, f p * sine t g p ∂area3

end S3

namespace S2

structure PeterOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Prop where
  -- Hopf
  integral_hopf {f : S2 → E} : Continuous f →
    ∫ q, f (S3.hopf q) ∂prob3 = ∫ x, f x ∂prob2
  project_hopf {f : S2 → E} : Continuous f → ∀ n,
    S3.project (2*n) (f ∘ S3.hopf) = project n f ∘ S3.hopf
  deg_hopf {f : S2 → E} {n} :
    HasDegree n f ↔ S3.HasDegree (2*n) (f ∘ S3.hopf)
  project_rotate {f : S2 → E} : Continuous f → ∀ n q, project n (f ∘ rotate q) =
    project n f ∘ rotate q
  -- Angular projectors
  project_deg {f : S2 → E} : Continuous f → ∀ n, HasDegree n (project n f)
  project_of_deg {f : S2 → E} {n} : HasDegree n f → ∀ m, project m f = if m = n then f else 0
  project_eigen {f : S2 → E} : Cm S2 2 f →
    ∀ n, project n (lap f) = (-(n:ℝ)*(n+1)) • project n f
  complete {f : S2 → E} : Continuous f → (∀ n, project n f = 0) → f = 0
  deg_iff {f : S2 → E} {n} :
    HasDegree n f ↔ Cm S2 2 f ∧ lap f = (-(n:ℝ)*(n+1)) • f
  smooth {f : S2 → E} {n} : HasDegree n f → Cm S2 ∞ f
  parity {f : S2 → E} {n} : HasDegree n f → ∀ x, f (-x) = (-1:ℝ)^n • f x
  Rderiv_project {f : S2 → E} : Cm S2 1 f →
    ∀ i n, Rderiv i (project n f) = project n (Rderiv i f)
  rapid {f : S2 → E} : Cm S2 ∞ f → ∀ (k : ℕ) w, ∃ C, ∀ (n : ℕ) x,
    (n+1:ℝ)^k * ‖Rderivs w (project n f) x‖ ≤ C
  hasSum {f : S2 → E} : Cm S2 ∞ f → ∀ x, HasSum (fun n => project n f x) (f x)
  band_mul_coord {f : S2 → E} {n} : Continuous f → (∀ m > n, project m f = 0) →
    ∀ i m, n + 1 < m → project m (fun x => x.1 i • f x) = 0
  -- Zonal
  funk {n} {f : S2 → E} : HasDegree n f →
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) → ∀ x,
      ∫ y, g (x.1 ⬝ᵥ y.1) • f y ∂prob2 =
        ((∫ t in (-1:ℝ)..1, g t * legendre n t)/2) • f x

def midWeight (n : ℕ) : Fin (2*n+1) := ⟨n, by omega⟩

class Peter : Prop where
  forTarget (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : PeterOn E
  legendre_hopf (n p q) :
    (legendre n ((S3.hopf p).1 ⬝ᵥ (S3.hopf q).1) : ℂ) =
      S3.spin (2*n) (p⁻¹*q) (midWeight n) (midWeight n)
  kernel_symm (n x y) : kernel n x y = kernel n y x
  kernel_deg (n x) : HasDegree n (kernel n x)
  kernel_cont (n) : Continuous (Function.uncurry (kernel n))
  kernel_bound (n x y) : |kernel n x y| ≤ 2*n+1
  kernel_Rderivs (w) : ∃ C, ∀ (n : ℕ) x y,
    |Rderivs w (kernel n x) y| ≤ C * (n+1:ℝ)^(w.length+1)
  legendre_one (n) : legendre n 1 = 1
  legendre_lower (k : ℕ) : 1/(2*k+1:ℝ) ≤ |legendre (2*k) 0|
  legendre_rec (n : ℕ) (x) :
    (n+1:ℝ) * legendre (n+1) x = (2*n+1)*x*legendre n x - n*legendre (n-1) x
  legendre_neg (n x) : legendre n (-x) = (-1)^n * legendre n x
  legendre_bound (n x) : |x| ≤ 1 → |legendre n x| ≤ 1
  legendre_ode (n x) :
    (1-x^2) * deriv (deriv (legendre n)) x - 2*x * deriv (legendre n) x =
      -(n:ℝ)*(n+1)*legendre n x
  legendre_deriv_bound (n k : ℕ) (x) : |x| ≤ 1 →
    |(deriv^[k]) (legendre n) x| ≤ (n+1:ℝ)^(2*k)
  deriv_legendre (n x) : (1-x^2) * deriv (legendre n) x =
    n * (legendre (n-1) x - x * legendre n x)
  legendre_int (m n) :
    ∫ t in (-1:ℝ)..1, legendre m t * legendre n t =
      if m = n then 2/(2*n+1:ℝ) else 0

end S2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
