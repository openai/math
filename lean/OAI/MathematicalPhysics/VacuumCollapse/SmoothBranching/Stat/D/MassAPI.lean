module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Radialize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Moderate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.RBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Coherent mass symbol (V.D6)

Pairing two of the three inputs in the cubic residual yields an effective
linear term. The coherent correction anticipates that term in the linear
wave equation, by a mass symbol modeling that pairing.

Work at a physical point, frequencies scaled by `r/N` as throughout
the short-plane model. We have a spectrum and associated polarizations.
To pair a jet slot `i` with a wave, use `pt` (paired tone), integrated over
the spectrum frequency and summed over a discrete marking. `benchmark`
does this for a shifted observation of jets of the wave. For the mass
symbol `force` it is done with a different test: the output of the cubic
terms with that paired wave interacting with an unpaired tone.
We also formulate the desired short plane approximation
rules, and the coherent cancellation term itself.

The `BrightTheory`, `ForceTheory`, `FirstTheory` contracts at the end
provide respectively the physical brightness, mass symbol bounds,
and coherent cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

noncomputable section

/-!
## The total chart spectrum

The long chart spectral density, assembled in physical coordinates.
Its matrix-valued counterpart governing plane waves is this scalar times
a polarization matrix paired with itself. For the stress problem we just
need the scalar. Radial integration gives the corresponding brightness.

Throughout, physical frequency is scaled by `r/N`, where `r` is the radius
of the physical point. Thus, on a chart, to convert a normalized spatial
frequency to physical one, multiply it by `a = rho/B`.
-/

section
namespace Mass
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Micro
open Set MeasureTheory

@[expose] public section

def lampWeight (c : Chart) (y : V 4) : ℝ :=
  (lamp c y)^2 / (2 * Real.pi)^3

def rayScale (c : Chart) (y : V 4) : ℝ :=
  c.rho y / c.B

def localGlint (c : Chart) (q : Spectrum) (j : ℤ) (y : V 4) (ξ : V 3) : ℝ :=
  let a := rayScale c y
  lampWeight c y * c.rho y / a^3 * q j (y 0) (sp y, a⁻¹ • ξ)

/-- Scalar physical spectrum. -/
def glint (c : Chart) (q : Spectrum) : V 4 → V 3 → ℝ := fun x ξ =>
  ∑ j ∈ c.rowsAt x, localGlint c q j (c.coords j x) ξ

/-- Corresponding brightness. -/
def bright (s : V 4 → V 3 → ℝ) : Light := fun x p =>
  Gas.chi (rad p)^2 * Gas.radialize (s x) (dir p)

/-- A shorthand for zooming in physical phase space. -/
def probe {E : Type*} (f : V 4 → V 3 → E) (x : V 4) (p : V 3)
    (z : V 4 × V 3) : E :=
  f (x + rad x • z.1) (p + z.2)

def tail (ξ : V 3) : ℝ :=
  (1 + ‖ξ‖ + ‖ξ‖⁻¹)⁻¹

/-- Strong decay in both frequency ratios, and support. -/
structure Rapid [Freq] (s : Hy (V 4 → V 3 → ℝ)) : Prop where
  supp {x : Hy (V 4)} {ξ : Hy (V 3)} : Ev (x ≠ 0) →
    Ev ((x, ξ) ∈ tsupport (Function.uncurry s)) → ‖ξ‖ ≐ₛ 1
  jets {x : Hy (V 4)} (ξ : Hy (V 3)) : Ev (x ≠ 0) →
    ∀ n : ℕ, AllJetAt sharp (tail ξ ^ n) (probe s x ξ) 0

/-- Negligible discrepancy through all jets. -/
def LightNear [Freq] (u v : Hy Light) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄ (p : Hy (V 3)), Ev (x ≠ 0) →
    ∀ ⦃A : Hy ℝ⦄, Tame A → AllJetAt subpow A (probe (u - v) x p) 0

/-- Compact shell, possibly large, for one spectrum slice. -/
structure Shell (c : Chart) (q : Spectrum) (x : V 4) (l u : ℝ) : Prop where
  pos : 0 < l
  b_pos : 0 < c.B
  rho (j : ℤ) : j ∈ c.rowsAt x → 0 < c.rho (c.coords j x)
  cont (j : ℤ) : j ∈ c.rowsAt x → Continuous (localGlint c q j (c.coords j x))
  support {j : ℤ} : j ∈ c.rowsAt x →
    ∀ ξ, localGlint c q j (c.coords j x) ξ ≠ 0 → ‖ξ‖ ∈ Icc l u

end

public theorem profile_bright (s : V 4 → V 3 → ℝ) (x : V 4) :
    Gas.Profile 2 (bright s x) :=
  Gas.Profile.mk _

public theorem scroll_glint {c : Chart} (hc : c.Works) (q : Spectrum) (k : ℤ) :
    scroll k (glint c q) = glint c (fun j => q (j + k)) := by
  funext x ξ
  rw [scroll_apply, glint, glint]
  symm
  refine Finset.sum_equiv (Equiv.addLeft k) (fun j => (hc.add_mem_rowsAt k j x).symm) ?_
  intro j _
  change _ = localGlint c q (k+j) (c.coords (k+j) (Cyl.dy k x)) ξ
  rw [hc.coords_add, add_comm k]
  rfl

namespace Shell

variable {c : Chart} {q : Spectrum} {x : V 4} {l u : ℝ}

public theorem continuous (h : Shell c q x l u) : Continuous (glint c q x) :=
  continuous_finsetSum _ (fun j hj => h.cont j hj)

public theorem supp (h : Shell c q x l u) (ξ : V 3) (hξ : glint c q x ξ ≠ 0) :
    ‖ξ‖ ∈ Icc l u := by
  by_contra hn
  exact hξ (Finset.sum_eq_zero (fun _ hj => not_not.mp fun hne => hn (h.support hj ξ hne)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public theorem integral_glint (h : Shell c q x l u) {F : V 3 → E}
    (hF : ∀ ξ, ξ ≠ 0 → ContinuousAt F ξ) :
    (∫ ξ, glint c q x ξ • F ξ) = ∑ j ∈ c.rowsAt x,
      let y := c.coords j x
      lampWeight c y •
        ∫ ζ, q j (y 0) (sp y, ζ) • c.rho y • F (rayScale c y • ζ) := by
  simp only [glint, Finset.sum_smul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    let y := c.coords j x
    let a := rayScale c y
    have ha : 0 < a := div_pos (h.rho j hj) h.b_pos
    have hh := Measure.integral_comp_smul_of_nonneg volume
      (fun ξ => localGlint c q j y ξ • F ξ) a (hR := ha.le)
    rw [show Module.finrank ℝ (V 3) = 3 by simp [V]] at hh
    calc
      _ = a ^ 3 • ∫ ζ, localGlint c q j y (a • ζ) • F (a • ζ) := by
        rw [hh, smul_inv_smul₀ (pow_ne_zero _ ha.ne')]
      _ = _ := by
        rw [← integral_smul, ← integral_smul]
        congr 1
        funext ζ
        change a^3 • (lampWeight c y * c.rho y / a^3 * q j (y 0)
          (sp y, a⁻¹ • a • ζ)) • _ = lampWeight c y • q j (y 0) (sp y, ζ) • c.rho y • F (a • ζ)
        rw [inv_smul_smul₀ ha.ne']
        simp only [← mul_smul]
        congr 1
        field_simp
  · intro j hj
    refine Gas.integrable_momentum (b := u) h.pos
      (fun ξ hξ => (h.cont j hj).continuousAt.smul (hF ξ hξ)) ?_
    exact fun ξ hne => h.support hj ξ (fun he => hne (by rw [he, zero_smul]))

end Shell

/-! ## Brightness identities

We record the physical brightness returned by `bright`; stress of
brightness as a shine; and a calculation at the launch that will recover
the brightness section exactly.
-/

open Render.Gas EAlg Filter
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Unscaled physical spectrum on physical momentum. -/
@[expose] public def phaseDensity (s : V 4 → V 3 → ℝ) : V 4 → V 3 → ℝ :=
  fun x p => rad x ^ 2 * s x (rad x • p)

private theorem rad_comp (f : V 3 → ℝ) (p : V 3) {a : ℝ} (ha : 0 < a) :
    radialize (fun ξ => f (a • ξ)) p = (a ^ 4)⁻¹ * radialize f p := by
  rw [← radialize_smul _ _ ha, radialize, radialize]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [smul_comm a]

public theorem phys_bright (s : V 4 → V 3 → ℝ) {x : V 4} {p : V 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    phys (bright s) x p = radialize (phaseDensity s x) p := by
  replace hx := rad_pos_iff.mpr hx
  rw [phys, bright, rad_dir hp, chi_one, dir_dir, dir,
    radialize_smul _ _ (inv_pos.mpr <| rad_pos_iff.mpr hp)]
  unfold phaseDensity
  rw [radialize_mul, rad_comp _ _ hx]
  replace hp := rad_pos_iff.mpr hp
  field_simp

private theorem brightness_kernel (s : V 4 → V 3 → ℝ) (x : V 4) (G : Ten ℝ) (p : V 3) :
    bright s x p • kernelTen G p =
      radialize (s x) p • (chi (rad p)^2 / mass) • dualTen (bare (mat G) p) := by
  rw [bright, kernelTen, kernel, map_smul, ← mul_smul, ← mul_smul]
  congr 1
  by_cases h : chi (rad p) = 0
  · simp [h]
  have hp : 0 < rad p := lt_trans (by norm_num) (chi_support h).1
  rw [mask_one_of_chi h, dir, radialize_smul _ _ (inv_pos.mpr hp)]
  have hm := mass_pos
  field_simp

namespace Shell

variable {c : Chart} {q : Spectrum} {x : V 4} {l u : ℝ}

public theorem stress (h : Shell c q x l u) (g : Tensor)
    (hc : ∀ p, p ≠ 0 → ContinuousAt (bare (mat (g x))) p)
    (hm : ∀ r : ℝ, 0 < r → ∀ p, p ≠ 0 →
      bare (mat (g x)) (r • p) = r • bare (mat (g x)) p) :
    stressTen (g x) (bright (glint c q) x) = shine c g q x := by
  let K (p : V 3) := dualTen (bare (mat (g x)) p)
  have hk (p : V 3) (hp : p ≠ 0) : ContinuousAt K p :=
    dualTen.continuous.continuousAt.comp (hc p hp)
  have hmm (r : ℝ) (hr : 0 < r) (p : V 3) (hp : p ≠ 0) : K (r • p) = r • K p := by
    unfold K
    rw [hm r hr p hp, map_smul]
  simp only [stressTen, brightness_kernel]
  rw [integral_radialize h.pos h.continuous h.supp hk hmm, h.integral_glint hk, shine]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae ?_
  have : ∀ᵐ p : V 3 ∂volume, p ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [this] with p hp
  rw [rayScale, div_eq_mul_inv, mul_smul, hmm _ (h.rho j hj) _
    (smul_ne_zero (inv_ne_zero h.b_pos.ne') hp)]
  simp only [lampWeight, ← mul_smul, K]
  congr 1
  ring

private theorem radialize_glint (h : Shell c q x l u) {p : V 3} (hp : p ≠ 0) :
    radialize (glint c q x) p =
      ∑ j ∈ c.rowsAt x, radialize (localGlint c q j (c.coords j x)) p := by
  simp only [radialize, glint, Finset.mul_sum]
  refine integral_finsetSum _ fun j hj => ?_
  apply Integrable.integrableOn
  refine Continuous.integrable_of_hasCompactSupport
    ((continuous_id.pow 3).mul ((h.cont j hj).comp (continuous_id.smul continuous_const))) ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (u / ‖p‖)) fun r hr => ?_
  have hle := (h.support hj (r • p) (fun he => hr (by dsimp only; rw [he, mul_zero]))).2
  rw [norm_smul] at hle
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀ (norm_pos_iff.mpr hp)).mpr hle

private def initial (f : V 3 → ℝ) (ξ : V 3) : ℝ :=
  (f ξ / rad ξ ^ 2)^2

private theorem rad_initial {f : V 3 → ℝ} (hf : Profile 1 f) {p : V 3} (hp : rad p = 1) :
    radialize (initial f) p = f p ^ 2 * mass := by
  rw [radialize, ← integral_mass, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [initial, hf (r • p), pow_one, dir_smul hr, dir, rad_smul, abs_of_pos hr, hp, inv_one,
    one_smul, mul_one]
  field_simp

private theorem local_initial (j : ℤ) (y : V 4) (hb : 0 < c.B) (hy : 0 < c.rho y)
    {f : V 3 → ℝ} (hf : Profile 1 f) {part : ℝ}
    (he : ∀ ξ, lamp c y ^ 2 * q j (y 0) (sp y, ξ) =
      (Real.sqrt ((2 * Real.pi)^3 * c.B / mass) / c.rho y * part * f ξ / rad ξ ^ 2)^2)
    {p : V 3} (hp : rad p = 1) :
    radialize (localGlint c q j y) p = part ^ 2 * f p ^ 2 := by
  let a := rayScale c y
  have ha : 0 < a := div_pos hy hb
  have hm := mass_pos
  have pi := Real.pi_pos
  have h (ξ) :
      localGlint c q j y ξ =
        (part ^ 2 / (mass * a^4)) * initial f (a⁻¹ • ξ) := by
    calc
      _ = c.rho y / ((2 * Real.pi)^3 * a^3) *
          (lamp c y ^ 2 * q j (y 0) (sp y, a⁻¹ • ξ)) := by
        simp only [localGlint, lampWeight, a]
        ring
      _ = _ := by
        rw [he, div_pow, mul_pow _ (f _), mul_pow _ part, div_pow,
          Real.sq_sqrt (by positivity), initial]
        unfold a rayScale
        field_simp
  rw [funext h, radialize_mul, rad_comp _ _ (inv_pos.mpr ha), rad_initial hf hp]
  field_simp

/-- Recovery of section brightness from the partition identity. -/
public theorem trace (h : Shell c q x l u)
    {f : V 3 → ℝ} (hf : Profile 1 f) {part : ℤ → ℝ}
    (hs : ∑ j ∈ c.rowsAt x, (part j)^2 = 1)
    (he : ∀ j ∈ c.rowsAt x, ∀ ξ,
      let y := c.coords j x
      lamp c y ^ 2 * q j (y 0) (sp y, ξ) =
        (Real.sqrt ((2 * Real.pi)^3 * c.B / mass) / c.rho y * part j * f ξ / rad ξ ^ 2)^2) :
    bright (glint c q) x = f ^ 2 := by
  refine (profile_bright _ _).ext hf.sq (by decide) fun p hp => ?_
  have hne := rad_pos_iff.mp (show 0 < rad p by rw [hp]; norm_num)
  rw [bright, hp, chi_one, one_pow, one_mul, dir, hp, inv_one, one_smul, h.radialize_glint hne]
  rw [Finset.sum_congr rfl (fun j hj =>
    local_initial j _ h.b_pos (h.rho j hj) hf (he j hj) hp), ← Finset.sum_mul, hs, one_mul]
  rfl

end Shell
end Mass
end

section
namespace Mass

/-! ## Plane wave lemmas

Algebra of the wave data, its jets and phase. Bounds on runs of the
bilinear principal symbol; absolute sums over plane trains.
-/

public section
open scoped Ultra.Grow

open Ultra Micro Render EAlg Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

namespace Tone

theorem ext {t t' : Tone} (hk : t.k = t'.k) (ha : t.amp = t'.amp) : t = t' := by
  cases t
  cases t'
  congr

/-- Multiply amplitude. -/
@[expose] def scale (z : ℂ) (t : Tone) : Tone :=
  ⟨t.k, z • t.amp⟩

theorem jet_scale (t : Tone) (z : ℂ) : (t.scale z).jet = z • t.jet :=
  Jets.plane_smul ..

theorem atShift_scale (t : Tone) (b : V 4) (z : ℂ) :
    (t.scale z).atShift b = z • t.atShift b := by
  rw [atShift, jet_scale, atShift, smul_comm _ z]
  rfl

theorem jet_add (k : V 4) (u v : Ten ℂ) :
    jet ⟨k, u + v⟩ = jet ⟨k, u⟩ + jet ⟨k, v⟩ :=
  Jets.plane_add ..

theorem jet_zero (k : V 4) : jet ⟨k, 0⟩ = 0 := by
  simpa only [scale, zero_smul] using jet_scale ⟨k, 0⟩ 0

/-- Negate the frequency. -/
@[expose] def rev (t : Tone) : Tone := ⟨-t.k, t.amp⟩

theorem jet_rev (t : Tone) : t.rev.jet = t.jet.scale (-1 : ℝ) := by
  change Jets.plane (Complex.I • injectVec ℂ (-t.k)) t.amp = _
  rw [map_neg, smul_neg, jet, ← Jets.scale_ofReal, Jets.scale_plane,
    RCLike.ofReal_neg, RCLike.ofReal_one, neg_one_smul]

/-- Conjugate wave (both frequency reversal and conjugate amplitude). -/
@[expose] def adj (t : Tone) : Tone := ⟨-t.k, star t.amp⟩

theorem jet_adj (t : Tone) : t.adj.jet = star t.jet := by
  have h (w : Vec ℂ) (d : DiffSlot) : d.monom (star w) = star (d.monom w) := by
    cases d
    · exact (star_one ℂ).symm
    · rfl
    · exact (star_mul' ..).symm
  funext ⟨d, i⟩
  change d.monom (Complex.I • injectVec ℂ (-t.k)) * star (t.amp i) =
    star (d.monom (Complex.I • injectVec ℂ t.k) * t.amp i)
  rw [star_mul', ← h, star_smul, star_injectVec, Complex.star_def, Complex.conj_I,
    neg_smul, map_neg, smul_neg]

theorem atShift_zero (t : Tone) : t.atShift 0 = t.jet := by
  rw [atShift, dotProduct_zero, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

theorem atShift_adj (t : Tone) (b : V 4) : t.adj.atShift b = star (t.atShift b) := by
  rw [atShift, jet_adj, atShift, star_smul]
  congr 1
  change cis (-t.k ⬝ᵥ b) = _
  rw [neg_dotProduct, cis, cis, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ∞ω} {t : X → Tone} {z : X}

theorem contDiffAt_jet (hk : ContDiffAt ℝ n (fun w => (t w).k) z)
    (ha : ContDiffAt ℝ n (fun w => (t w).amp) z) :
    ContDiffAt ℝ n (fun w => (t w).jet) z := by
  have hi : ContDiff ℝ n (injectVec (ι := Fin 4) ℂ) :=
    (LinearMap.toContinuousLinearMap (injectVec (ι := Fin 4) ℂ)).contDiff
  exact Jets.plane_contDiff.contDiffAt.comp z (((hi.contDiffAt.comp z hk).const_smul
    Complex.I).prodMk ha)

theorem contDiffAt_atShift {b : X → V 4} (hb : ContDiffAt ℝ n b z)
    (hk : ContDiffAt ℝ n (fun w => (t w).k) z)
    (ha : ContDiffAt ℝ n (fun w => (t w).amp) z) :
    ContDiffAt ℝ n (fun w => (t w).atShift (b w)) z := by
  have h : ContDiffAt ℝ n (fun w => (t w).k ⬝ᵥ b w) z :=
    ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hk i).mul (contDiffAt_pi.mp hb i)
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z h).const_smul Complex.I).cexp.smul
    (contDiffAt_jet hk ha)

end Tone

section

variable {b : Budget} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {z : Hy X} {A B K : Hy ℝ}

theorem jets_injectVec {ι : Type*} [Fintype ι] {v : Hy (X → ι → ℝ)}
    (hv : AllJetAt b A v z) : AllJetAt b A (fun w => injectVec ℂ (v w)) z :=
  hv.map (LinearMap.toContinuousLinearMap (injectVec (ι := ι) ℂ))

theorem jets_csmul {ι : Type*} [Fintype ι] {c : Hy (X → ℂ)} {v : Hy (X → ι → ℂ)}
    (hc : AllJetAt b A c z) (hv : AllJetAt b B v z) :
    AllJetAt b (A * B) (fun w => c w • v w) z :=
  AllJetAt.pi fun i => hc.mul (hv.apply i)

private theorem monom {k : Hy (X → Vec ℂ)} (d : DiffSlot)
    (hk : AllJetAt b K k z) (hK : 1 ≲[b] K) :
    AllJetAt b (K ^ 2) (fun w => d.monom (k w)) z := by
  cases d
  · exact AllJetAt.const (c := id (1 : ℂ)) (by simp only [id_eq, norm_one]; ugrow [hK])
  · exact (hk.apply _).mono (by ugrow [hK])
  · exact ((hk.apply _).mul (hk.apply _)).mono (by ugrow [])

theorem Tone.jets {t : Hy (X → Tone)}
    (hk : AllJetAt b K (fun w => (t w).k) z)
    (ha : AllJetAt b A (fun w => (t w).amp) z)
    (hK : 1 ≲[b] K) :
    AllJetAt b (K^2 * A) (fun w => (t w).jet) z := by
  have hi : AllJetAt b 1 (fun _ => Complex.I) z := AllJetAt.const (by ugrow [])
  have hl : AllJetAt b K (fun w => Complex.I • injectVec ℂ (t w).k) z :=
    (jets_csmul hi (jets_injectVec hk)).mono (by ugrow [])
  exact AllJetAt.pi fun ⟨d, i⟩ => (monom d hl hK).mul (ha.apply i)

theorem Tone.jet_bound {t : Hy Tone} (hk : ‖t.k‖ ≲[b] 1) :
    ‖t.jet‖ ≲[b] ‖t.amp‖ :=
  (Tone.jets (X := ℝ) (z := 0) (t := fun _ => t)
    (AllJetAt.const hk) (AllJetAt.const (.refl _)) (.refl _)).val.trans (by ugrow [])

end

namespace Face

theorem run_scale_left (p : Face) (x : V 4) (u v : Tone) (a : ℂ) :
    p.run x (u.scale a) v = (p.run x u v).scale a := by
  refine Tone.ext rfl ?_
  simp only [run, Tone.scale, Finset.smul_sum, Pi.smul_apply, smul_eq_mul,
    mul_assoc, mul_smul]

theorem run_scale_right (p : Face) (x : V 4) (u v : Tone) (a : ℂ) :
    p.run x u (v.scale a) = (p.run x u v).scale a := by
  refine Tone.ext rfl ?_
  simp only [run, Tone.scale, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, ← mul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_left_comm (u.amp i) a]

theorem run_jet_add_left (p : Face) (x k : V 4) (u u' : Ten ℂ) (v : Tone) :
    (p.run x ⟨k, u + u'⟩ v).jet =
      (p.run x ⟨k, u⟩ v).jet + (p.run x ⟨k, u'⟩ v).jet := by
  simp only [run, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib, Tone.jet_add]

theorem run_jet_add_right (p : Face) (x k : V 4) (u : Tone) (v v' : Ten ℂ) :
    (p.run x u ⟨k, v + v'⟩).jet =
      (p.run x u ⟨k, v⟩).jet + (p.run x u ⟨k, v'⟩).jet := by
  simp only [run, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib, Tone.jet_add]

theorem run_rev {p : Face} {x : V 4} (hp : ∀ k l, p x (-k) (-l) = p x k l) (u v : Tone) :
    p.run x u.rev v.rev = (p.run x u v).rev := by
  refine Tone.ext (neg_add ..).symm ?_
  simp only [run, Tone.rev, hp]

theorem run_adj {p : Face} {x : V 4} (hp : ∀ k l, p x (-k) (-l) = p x k l) (u v : Tone) :
    p.run x u.adj v.adj = (p.run x u v).adj := by
  refine Tone.ext (neg_add ..).symm ?_
  simp only [run, Tone.adj, hp, star_sum, star_smul, star_mul', star_injectVec, Pi.star_apply]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_run_jet {n : ℕ∞ω} {p : Face} {x : X → V 4} {u v : X → Tone} {z : X}
    (hk : ContDiffAt ℝ n (fun w => (u w).k + (v w).k) z)
    (hu : ContDiffAt ℝ n (fun w => (u w).amp) z)
    (hv : ContDiffAt ℝ n (fun w => (v w).amp) z)
    (hp : ContDiffAt ℝ n (fun w => p (x w) (u w).k (v w).k) z) :
    ContDiffAt ℝ n (fun w => (p.run (x w) (u w) (v w)).jet) z := by
  have hi : ContDiff ℝ n (injectVec (ι := SymIx) ℂ) :=
    (LinearMap.toContinuousLinearMap (injectVec (ι := SymIx) ℂ)).contDiff
  refine Tone.contDiffAt_jet hk ?_
  simp only [run]
  exact ContDiffAt.sum fun i _ => .sum fun j _ =>
    ((contDiffAt_pi.mp hu i).mul (contDiffAt_pi.mp hv j)).smul <|
      hi.contDiffAt.comp z (contDiffAt_pi.mp (contDiffAt_pi.mp hp i) j)

theorem run_jets {b : Budget} {A C K L : Hy ℝ}
    {p : Hy Face} {x : Hy (X → V 4)} {u v : Hy (X → Tone)} {z : Hy X}
    (hk : AllJetAt b K (fun w => (u w).k + (v w).k) z)
    (hu : AllJetAt b A (fun w => (u w).amp) z)
    (hv : AllJetAt b C (fun w => (v w).amp) z)
    (hp : AllJetAt b L (fun w => p (x w) (u w).k (v w).k) z)
    (hK : 1 ≲[b] K) :
    AllJetAt b (K^2 * (A * C * L)) (fun w => (p.run (x w) (u w) (v w)).jet) z := by
  refine Tone.jets hk ?_ hK
  simp only [run]
  exact AllJetAt.sum fun i _ => .sum fun j _ =>
    jets_csmul ((hu.apply i).mul (hv.apply j)) (jets_injectVec ((hp.apply i).apply j))

end Face

variable [Freq]
local notation "N" => Freq.N

theorem short_zero : Short 0 := Freq.huge.pos.mono fun hn => by
  rw [norm_zero]
  exact Real.rpow_nonneg hn.le _

namespace Train

variable {u : Hy Train}

theorem Hard.bound {E : Type*} [SeminormedAddCommGroup E] {A : Hy ℝ} (hu : Hard u)
    {f : Hy (Tone → E)}
    (h : ∀ ⦃t : Hy Tone⦄, ‖t.k‖ ≐ₛ 1 → ‖f t‖ ≲ₛ A * ‖t.amp‖) :
    ‖u.sum f‖ ≲ₛ A := by
  refine Budget.Bound.trans (y := A * u.sum fun t => ‖t.amp‖) ?_ (by ugrow [hu.size])
  have : ∀ [UIdx], Nonempty u.ι := u.inhabitedIndex
  obtain ⟨C, hC, hp, h⟩ := subpow.uniform (fun i => i ∈ u.s) (fun i => ‖f (u.tone i)‖)
    (fun i => A * ‖(u.tone i).amp‖) (fun i hi => h (hu.freq i hi))
  refine ⟨C, hC, hp, ?_⟩
  filter_upwards [h] with i hi
  rw [abs_norm, abs_mul, abs_of_nonneg (show 0 ≤ u.sum (fun t => ‖t.amp‖) from
    Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [sum, sum, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  simpa only [abs_mul, abs_norm] using hi j hj

theorem Hard.jet (hu : Hard u) : ‖u.sum Tone.jet‖ ≲ₛ 1 := by
  apply hu.bound
  intro t ht
  simpa only [one_mul] using Tone.jet_bound ht.1

variable {x : Hy (V 4)} {f : Hy Tensor} {A B : Hy ℝ}

theorem Models.mono (hm : Models u x f A) (h : A ≲ₛ B) : Models u x f B :=
  fun b hb => (hm b hb).trans h

theorem Models.center (hm : Models u x f A) :
    ‖injectVec ℂ (N • jetS N f x) - u.sum Tone.jet‖ ≲ₛ A := by
  simpa only [shift, smul_zero, add_zero, sum, Tone.atShift_zero] using hm 0 short_zero

end Train

theorem Face.Smooth.run_bound {p : Hy Face} {x : Hy (V 4)} {u v : Hy Train}
    (hp : Face.Smooth p) (hx : Ev (x ≠ 0)) (hu : Train.Hard u) (hv : Train.Hard v) :
    ‖u.sum (fun s => v.sum (fun t => (p.run x s t).jet))‖ ≲ₛ N ^ (0.001 : ℝ) := by
  refine hu.bound (fun {s} hs => hv.bound (fun {t} ht => ?_))
  have hk : ‖s.k + t.k‖ ≲ₛ 1 := .trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hs.1.add ht.1)
  exact (Face.run_jets (X := ℝ) (z := 0) (u := fun _ => s) (v := fun _ => t) (x := fun _ => x)
    (.const hk) (.const (.refl _)) (.const (.refl _)) (.const (hp.crude hx hs ht))
    (.refl _)).val.trans (by ugrow [])

end

/-! ## Plane benchmarks -/

@[expose] public section

open EAlg Render Matrix

/-- Outer jet slot pairing multiplier. -/
def Tone.pair (i : JetIx) (t : Tone) : Tone :=
  t.scale (star (t.jet i))

/-- Root sign (`true` for unflipped) and polarization column. -/
abbrev Mark := Bool × SymIx

def asTone (k : V 4) (u : Mat 10 10) (a : Mark) : Tone :=
  ⟨if a.1 then k else -k, injectVec ℂ (fun i => u i a.2)⟩

def chartFreq (c : Chart) (g : Ten ℝ) (y : V 4) (ζ : V 3) : V 4 :=
  c.rho y • Bichar.wav (mat g) (c.B⁻¹ • ζ)

/-- Polarized plane waves in chart normalization. -/
def chartTone (c : Chart) (g : Ten ℝ) (β : Block) (y : V 4) (ζ : V 3) : Mark → Tone :=
  asTone (chartFreq c g y ζ) (Wave.amplitude g β (c.B⁻¹ • ζ))

/-- Paired jet benchmark as summed from charts. -/
def chartBenchmark (c : Chart) (d : Core) (q : Spectrum)
    (x : V 4) (i : JetIx) (b : V 4) : Jets ℂ :=
  ∑ j ∈ c.rowsAt x,
    let y := c.coords j x
    lampWeight c y • ∫ ζ, q j (y 0) (sp y, ζ) •
      ∑ a : Mark,
        let t := chartTone c (d.g x) (d.block x) y ζ a
        star (t.jet i) • t.atShift b

section Physical

variable (d : Core) (s : V 4 → V 3 → ℝ)

/-- Polarized plane waves in physical normalization. -/
def baseTone (d : Core) (x : V 4) (ξ : V 3) : Mark → Tone :=
  asTone (Bichar.wav (mat (d.g x)) ξ) (Wave.amplitude (d.g x) (d.block x) ξ)

/-- Paired wave density. -/
def pt (x : V 4) (i : JetIx) (ξ : V 3) (a : Mark) : Tone :=
  ((baseTone d x ξ a).pair i).scale (s x ξ)

/-- Paired jet benchmark. -/
def benchmark (x : V 4) (i : JetIx) (b : V 4) : Jets ℂ :=
  ∫ ξ, ∑ a, (pt d s x i ξ a).atShift b

attribute [irreducible] benchmark

/-! ## Cubic terms -/

variable (p : Face)

/-- Mixed bilinear primitive plane response; includes both orders. -/
def interaction (p : Face) (x : V 4) (u v : Tone) : Jets ℂ :=
  (p.run x u v).jet + (p.run x v u).jet

/-- Cubic terms seen in one pairing pattern; multiplicities and sign as in
`T(A,A,A) - 2Q(A,B(A,A))`, pairing across vertices in the latter case.
`w` outer, `u` the one paired with it, `v` the unpaired input, `mix` the B interactions. -/
def braid {K : Type} [RCLike K] (g : Jets ℝ) (w u v mix : Jets K) : Ten K :=
  (3 : ℝ) • act₃ (cubic g) w u v - (2 : ℝ) • act₂ (quad g) w mix

/-- Top-order plane response with the outer jet slot fixed. -/
def hit (x : V 4) (i : JetIx) (u v : Tone) : Ten ℂ :=
  braid (Jets.const (d.g x)) (Pi.single i 1) u.jet v.jet (interaction p x u v)

def scatter (x : V 4) (i : JetIx) (ξ : V 3) (v : Tone) : Ten ℂ :=
  ∑ a, hit d p x i (pt d s x i ξ a) v

def response (x : V 4) (v : Tone) : Ten ℂ :=
  ∑ i, ∫ ξ, scatter d s p x i ξ v

/-- Real matrix force. -/
def force (x k : V 4) : Mat 10 10 :=
  Matrix.of (fun i j => (response d s p x ⟨k, Pi.single j 1⟩ i).re)

attribute [irreducible] force

end Physical

/-- Mass input symbol in a chart (true zone; normalized frequency). -/
def launch (c : Chart) (d : Core) (s : V 4 → V 3 → ℝ) (p : Face)
    (j : ℤ) (y : V 4) (ζ : V 3) : Mat 10 10 :=
  let x := c.phys j y
  force d s p x (chartFreq c (d.g x) y ζ) *
    Wave.amplitude (d.g x) (d.block x) (c.B⁻¹ • ζ)

theorem force_scroll (d : Core) (s : V 4 → V 3 → ℝ) (p : Face) (k : ℤ) :
    force (scroll k d) (scroll k s) (scroll k p) = scroll k (force d s p) := by
  funext x l
  rw [scroll_apply, force, force]
  rfl

theorem launch_scroll (c : Chart) (d : Core) (s : V 4 → V 3 → ℝ) (p : Face) (j k : ℤ) :
    launch c (scroll k d) (scroll k s) (scroll k p) j = launch c d s p (j + k) := by
  funext y ζ
  simp only [launch, force_scroll, scroll_apply, add_comm j, c.phys_add]
  rfl

section

open Ultra
open scoped Matrix.Norms.Elementwise
variable [Freq]

/-- Symbol bounds with sharp constant in natural coordinates, for
a mass input (normalized frequency). -/
def Paid (c : Hy Chart) (m : Hy (V 4 → V 3 → Mat 10 10)) : Prop :=
  ∀ (b : Budget) ⦃y : Hy (V 4)⦄ ⦃ξ : Hy (V 3)⦄,
    sharp ≤ b → b ≤ subpow → Ev (y ∈ c.zone 1) → ‖ξ‖ ≐[b] 1 →
    AllJetAt b 1 (fun z : V 4 × V 3 => m (y + c.step z.1) (ξ + z.2)) 0

def PayNear (c : Hy Chart) (m m' : Hy (V 4 → V 3 → Mat 10 10)) : Prop :=
  ∀ ⦃y : Hy (V 4)⦄ ⦃ξ : Hy (V 3)⦄,
    Ev (y ∈ c.zone 1) → ‖ξ‖ ≐ₛ 1 → Tiny (dist (m y ξ) (m' y ξ))

end

/-! ## Coherent term and plane rules -/

open Ultra Micro

abbrev Primitive := Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor

/-- Action of a force matrix on a tone. -/
def Tone.bill (m : V 4 → Mat 10 10) (t : Tone) : Ten ℂ :=
  (m t.k).map Complex.ofReal *ᵥ t.amp

section

variable {Ω : Type} [Fintype Ω]

/-- The coherent term: cross pairings, minus the pre-paying mass contribution. -/
def cubicOne (d : Core) (B : Primitive) (A μ : Ω → Tensor) (t : Ω) : Tensor :=
  (∑ b, ((3 : ℝ) • cubicOp d (A b) (A b) (A t) -
    (2 : ℝ) • quadOp d (A b) (B (A b) (A t) + B (A t) (A b)))) - μ t

/-- Deterministic combination of columns. -/
def combo {E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Ω → E) (v : Ω → ℝ) : E :=
  ∑ t, v t • A t

end

/-- Row at one jet slot. -/
def sample {Ω : Type} (N : ℝ) (A : Ω → Tensor) (x : V 4) (i : JetIx) (t : Ω) : ℝ :=
  N * jetS N (A t) x i

variable [Freq]
local notation "N" => Freq.N

variable {Ω : Hy Type}

def Test (v : Family (Ω → ℝ)) : Prop :=
  OBall subpow 1 (fun i => (v i : ℂ)) 1

variable [∀ [UIdx], Fintype Ω]

/-- Model for outer pairings on short shifts. -/
def Pair (A : Family (Ω → Tensor))
    (bench : Hy (V 4 → JetIx → V 4 → Jets ℂ)) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) → ∀ (i : JetIx) ⦃b : Hy (V 4)⦄, Short b →
    ‖injectVec ℂ (∑ t, sample N A x i t • (N • jetS N (A t) (shift N x b))) -
        bench x i b‖ ≲ₛ N ^ (-0.004 : ℝ)

/-- Short plane approximation rules for the wave columns `A` and mass
columns `μ`. Unpaired columns in any test direction are modeled by a hard
train. Pairing against an outer slot is modeled by an integral benchmark. -/
structure PlaneRule (A μ : Family (Ω → Tensor))
    (m : Hy (V 4 → V 4 → Mat 10 10)) (bench : Hy (V 4 → JetIx → V 4 → Jets ℂ)) : Prop where
  unpaired {x : Hy (V 4)} : Ev (x ≠ 0) → ∀ ⦃v : Family (Ω → ℝ)⦄, Test v →
    ∃ u : Hy Train, Train.Hard u ∧
      Train.Models u x (combo A v) (N ^ (-0.004 : ℝ)) ∧
      ‖injectVec ℂ (N • combo μ v x) - u.sum (Tone.bill (m x))‖ ≲ₛ N ^ (-0.004 : ℝ)
  paired : Pair A bench

end

/-! ## Algebra of the mass response -/

public section

open EAlg Render Matrix

section
variable {K : Type} [RCLike K] (g : Jets ℝ)

theorem braid_scale (r : ℝ) (w u v m : Jets K) :
    braid (g.scale r) (w.scale r) (u.scale r) (v.scale r) (m.scale r) =
      r ^ 2 • braid g w u v m := by
  rw [braid, ← weight_cubic, ← weight_quad, (cubic_graded _).act_weight,
    (quad_graded _).act_weight, smul_comm _ (r^2), smul_comm (2 : ℝ) (r^2),
    ← smul_sub, braid]

theorem star_braid (w u v m : Jets K) :
    star (braid g w u v m) = braid g (star w) (star u) (star v) (star m) := by
  simp only [braid, star_sub, star_smul, star_trivial, star_act₂, star_act₃]

theorem injectVec_braid (w u v m : Jets ℝ) :
    injectVec K (braid g w u v m) =
      braid g (injectVec K w) (injectVec K u) (injectVec K v) (injectVec K m) := by
  simp only [braid, map_sub, map_smul, injectVec_act₂, injectVec_act₃]

theorem braid_add_left (w w' u v m : Jets K) :
    braid g (w + w') u v m =
      braid g w u v m + braid g w' u v m := by
  simp only [braid, act₃_add_left, act₂_add_left, smul_add, add_sub_add_comm]

theorem braid_smul_left (r : K) (w u v m : Jets K) :
    braid g (r • w) u v m = r • braid g w u v m := by
  rw [braid, act₃_smul_left, act₂_smul_left, smul_comm _ r, smul_comm (2 : ℝ) r,
    ← smul_sub, braid]

theorem braid_sum_left {ι : Type*} (s : Finset ι)
    (u v m : Jets K) (w : ι → Jets K) :
    braid g (∑ i ∈ s, w i) u v m =
      ∑ i ∈ s, braid g (w i) u v m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, braid, act₃_zero_left, act₂_zero_left,
      smul_zero, sub_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, braid_add_left, ih]

theorem braid_add_mid (w u u' v m m' : Jets K) :
    braid g w (u + u') v (m + m') =
      braid g w u v m + braid g w u' v m' := by
  simp only [braid, act₃_add_mid, act₂_add_right, smul_add, add_sub_add_comm]

theorem braid_smul_mid (r : K) (w u v m : Jets K) :
    braid g w (r • u) v (r • m) = r • braid g w u v m := by
  rw [braid, act₃_smul_mid, act₂_smul_right, smul_comm _ r, smul_comm (2 : ℝ) r,
    ← smul_sub, braid]

theorem braid_sum_mid {ι : Type*} (s : Finset ι)
    (w v : Jets K) (u m : ι → Jets K) :
    braid g w (∑ i ∈ s, u i) v (∑ i ∈ s, m i) =
      ∑ i ∈ s, braid g w (u i) v (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, braid, act₃_zero_mid, act₂_zero_right,
      smul_zero, sub_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, braid_add_mid, ih]

theorem braid_add_right (w u v v' m m' : Jets K) :
    braid g w u (v + v') (m + m') =
      braid g w u v m + braid g w u v' m' := by
  simp only [braid, act₃_add_right, act₂_add_right, smul_add, add_sub_add_comm]

theorem braid_smul_right (r : K) (w u v m : Jets K) :
    braid g w u (r • v) (r • m) = r • braid g w u v m := by
  rw [braid, act₃_smul_right, act₂_smul_right, smul_comm _ r, smul_comm (2 : ℝ) r,
    ← smul_sub, braid]

theorem braid_sum_right {ι : Type*} (s : Finset ι)
    (w u : Jets K) (v m : ι → Jets K) :
    braid g w u (∑ i ∈ s, v i) (∑ i ∈ s, m i) =
      ∑ i ∈ s, braid g w u (v i) (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, braid, act₃_zero_right, act₂_zero_right,
      smul_zero, sub_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, braid_add_right, ih]

end

variable (d : Core) (s : V 4 → V 3 → ℝ) (p : Face) (x : V 4) (i : JetIx)

theorem interaction_scale_left (u v : Tone) (z : ℂ) :
    interaction p x (u.scale z) v = z • interaction p x u v := by
  rw [interaction, Face.run_scale_left, Face.run_scale_right, Tone.jet_scale,
    Tone.jet_scale, ← smul_add, interaction]

theorem interaction_scale_right (u v : Tone) (z : ℂ) :
    interaction p x u (v.scale z) = z • interaction p x u v := by
  rw [interaction, Face.run_scale_right, Face.run_scale_left, Tone.jet_scale,
    Tone.jet_scale, ← smul_add, interaction]

theorem hit_scale_left (u v : Tone) (z : ℂ) :
    hit d p x i (u.scale z) v = z • hit d p x i u v := by
  rw [hit, Tone.jet_scale, interaction_scale_left, braid_smul_mid, hit]

theorem hit_scale_right (u v : Tone) (z : ℂ) :
    hit d p x i u (v.scale z) = z • hit d p x i u v := by
  rw [hit, Tone.jet_scale, interaction_scale_right, braid_smul_right, hit]

theorem hit_add_right (u : Tone) (k : V 4) (v v' : Ten ℂ) :
    hit d p x i u ⟨k, v + v'⟩ = hit d p x i u ⟨k, v⟩ + hit d p x i u ⟨k, v'⟩ := by
  rw [hit, Tone.jet_add, interaction, Face.run_jet_add_left, Face.run_jet_add_right,
    add_add_add_comm, braid_add_right]
  rfl

private theorem hit_pair (u v : Tone) :
    hit d p x i (u.pair i) v =
      braid (Jets.const (d.g x)) (Pi.single i (star (u.jet i))) u.jet v.jet
        (interaction p x u v) := by
  rw [Tone.pair, hit_scale_left, hit, ← braid_smul_left, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem star_outer (u : Tone) :
    Pi.single i (star (u.adj.jet i)) = star (Pi.single i (star (u.jet i)) : Jets ℂ) := by
  rw [Tone.jet_adj]
  funext j
  simp only [Pi.single_apply, Pi.star_apply]
  split
  · rfl
  · rw [star_zero]

private theorem rev_outer (u : Tone) :
    Pi.single i (star (u.rev.jet i)) =
      Jets.scale (-1 : ℝ) (Pi.single i (star (u.jet i))) := by
  rw [Tone.jet_rev]
  funext j
  simp only [Pi.single_apply, Jets.scale]
  split
  · subst_vars
    rw [star_smul, star_trivial]
  · rw [smul_zero]

private theorem scale_const (r : ℝ) (g : Ten ℝ) :
    (Jets.const g).scale r = Jets.const g := by
  funext ⟨a, i⟩
  cases a
  · change r ^ 0 • g i = _
    rw [pow_zero, one_smul]
    rfl
  · exact smul_zero _
  · exact smul_zero _

@[expose] def flipRoot : Mark ≃ Mark where
  toFun a := (!a.1, a.2)
  invFun a := (!a.1, a.2)
  left_inv a := by simp
  right_inv a := by simp

theorem flip_asTone (k : V 4) (u : Mat 10 10) (a : Mark) :
    asTone k u (flipRoot a) = (asTone k u a).rev := by
  rcases a with ⟨_ | _, i⟩
  · refine Tone.ext ?_ rfl
    exact (neg_neg k).symm
  · rfl

theorem flip_asTone_adj (k : V 4) (u : Mat 10 10) (a : Mark) :
    asTone k u (flipRoot a) = (asTone k u a).adj := by
  rw [flip_asTone]
  exact Tone.ext rfl (star_injectVec ..).symm

section Parity

variable (h : ∀ k l, p x (-k) (-l) = p x k l)
include h

private theorem paired_rev (u v : Tone) :
    hit d p x i (u.rev.pair i) v.rev = hit d p x i (u.pair i) v := by
  rw [hit_pair, rev_outer, Tone.jet_rev, Tone.jet_rev, interaction, Face.run_rev h,
    Face.run_rev h, Tone.jet_rev, Tone.jet_rev, ← Jets.scale_add]
  conv_lhs => rw [← scale_const (-1), braid_scale, neg_one_sq, one_smul]
  exact (hit_pair ..).symm

private theorem paired_adj (u v : Tone) :
    hit d p x i (u.adj.pair i) v.adj = star (hit d p x i (u.pair i) v) := by
  rw [hit_pair, star_outer, Tone.jet_adj, Tone.jet_adj, interaction, Face.run_adj h,
    Face.run_adj h, Tone.jet_adj, Tone.jet_adj, ← star_add, ← star_braid, hit_pair]
  rfl

theorem scatter_rev (ξ : V 3) (v : Tone) :
    scatter d s p x i ξ v.rev = scatter d s p x i ξ v := by
  unfold scatter
  rw [← Equiv.sum_comp flipRoot]
  exact Finset.sum_congr rfl fun a _ => by
    rw [pt, pt, hit_scale_left, hit_scale_left, baseTone, flip_asTone]
    rw [paired_rev d p x i h]

theorem scatter_adj (ξ : V 3) (v : Tone) :
    scatter d s p x i ξ v.adj = star (scatter d s p x i ξ v) := by
  unfold scatter
  rw [← Equiv.sum_comp flipRoot, star_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [pt, pt, hit_scale_left, hit_scale_left, baseTone, flip_asTone_adj]
    rw [paired_adj d p x i h, star_smul, Complex.star_def, Complex.conj_ofReal]

theorem response_rev (v : Tone) : response d s p x v.rev = response d s p x v := by
  simp only [response, scatter_rev d s p x _ h]

theorem response_adj (v : Tone) : response d s p x v.adj = star (response d s p x v) := by
  simp only [response, scatter_adj d s p x _ h, star_sum]
  let L : Ten ℂ ≃L[ℝ] Ten ℂ := starL ℝ
  exact Finset.sum_congr rfl fun i _ =>
    L.integral_comp_comm (fun ξ => scatter d s p x i ξ v)

theorem force_even (k : V 4) : force d s p x (-k) = force d s p x k := by
  rw [force, force]
  exact congrArg Matrix.of (funext fun i => funext fun j =>
    congrArg (fun a => (a i).re) (response_rev d s p x h ⟨k, Pi.single j 1⟩))

theorem force_column (k : V 4) (l j : SymIx) :
    (force d s p x k l j : ℂ) = response d s p x ⟨k, Pi.single j 1⟩ l := by
  let v : Tone := ⟨k, Pi.single j 1⟩
  have he : v.adj = v.rev := by simp only [v, Tone.adj, Tone.rev, Pi.star_single, star_one]
  have hr : star (response d s p x v) = response d s p x v := by
    rw [← response_adj d s p x h, he, response_rev d s p x h]
  rw [force]
  exact Complex.conj_eq_iff_re.mp (congrFun hr l)

end Parity
end

end Mass
end

/-!
## Interfaces at the coherent mass correction

The physical spectrum is available before the launch construction.
It is used for brightness and for prescribing the mass. The latter also
uses the bilinear short-face symbol. Then, with the waves launched
(accounting for the prescribed mass), the short plane approximation
rules imply coherent cancellation.
-/

@[expose] public section

open Ultra Micro Render

/-- Gas propagation hypotheses for the data: for each requested
order, stability on a tube of sufficient regularity with
level-two standard constants. Available for instance on an
early compact gentle family. -/
def Weather (d : Hy Core) : Prop :=
  ∀ j : ℕ, ∃ (K : Hy (Set Seed)) (p : Hy (ℝ × ℝ)), Std 2 p ∧
    Ev (d.1 ∈ K ∧ 0 < p.1 ∧ Gas.Uniform 1 j (Gas.tube 1 (j+8) K p.1) p.2)

theorem Weather.of_harbor [Gas.BoundsAPI] {d : Hy Core} {k : Hy ℕ}
    {K : Hy (Set Seed)} (hk : Huge 0 ↑k) (hs : Std 2 K)
    (hd : Ev (Gas.Harbor k 1 k K ∧ d.1 ∈ K)) :
    Weather d := by
  intro j
  have hj : Ev (j+8 ≤ k) := (hk _ (.const (Nat.cast (j+8)))).mono fun h =>
    Nat.cast_le.mp h.le
  have hu : Ev (∃ p : ℝ × ℝ, 0 < p.1 ∧ Gas.Uniform 1 j (Gas.tube 1 (j+8) K p.1) p.2) := by
    filter_upwards [hj, hd] with _ hj hd
    obtain ⟨δ, hδ, C, hC⟩ := hd.1.stability hj hj
    exact ⟨(δ,C), hδ, hC⟩
  rw [Std.ev_exists (k := 2) (by ustd [hs])] at hu
  obtain ⟨p, hp, hu⟩ := hu
  exact ⟨K, p, hp, (hd.mono And.right).and hu⟩

namespace Mass

local notation "N" => Freq.N

/-- Physical spectrum from launch spectra. -/
def sun (c : Chart) (d : Core) : V 4 → V 3 → ℝ :=
  glint c (spectrum c d.g d.launch)

/-- Mass inputs per launch. -/
def budget (c : Chart) (d : Core) (p : Face) :
    ℤ → V 4 → V 3 → Mat 10 10 :=
  launch c d (sun c d) p

theorem sun_scroll {c : Chart} (hc : c.Works) (d : Core) (k : ℤ) :
    sun c (scroll k d) = scroll k (sun c d) := by
  rw [sun, sun, scroll_glint hc]
  exact congrArg _ (funext fun _ => spectrum_scroll ..)

theorem budget_scroll {c : Chart} (hc : c.Works) (d : Core) (p : Face) (j k : ℤ) :
    budget c (scroll k d) (scroll k p) j = budget c d p (j + k) := by
  rw [budget, sun_scroll hc, launch_scroll]
  rfl

/-- The data for the brightness approximation. -/
structure Day [Freq] (c : Hy Chart) (d : Hy Core) : Prop where
  background : Background d
  weather : Weather d
  calibrated : Chart.Calibrated c d.g

theorem Day.valid [Freq] {c : Hy Chart} {d : Hy Core} (h : Day c d) :
    Chart.Valid c :=
  h.calibrated.valid

/-- Spectral brightness, its accuracy and the corresponding stress. -/
class BrightTheory : Prop where
  rapid [Freq] [Later] {c : Hy Chart} {d : Hy Core} :
    Day c d → Rapid (sun c d)
  near [Freq] [Later] {c : Hy Chart} {d d' : Hy Core} :
    Day c d → Day c d' → Nudge d d' →
      (Function.uncurry (sun c d) ≋ Function.uncurry (sun c d'))
  bench [Freq] [Later] {c : Hy Chart} {d : Hy Core} :
    Day c d → Ev (benchmark d (sun c d) = chartBenchmark c d (spectrum c d.g d.launch))
  light [Freq] [Later] {c : Hy Chart} {d : Hy Core} :
    Day c d → LightNear (bright (sun c d)) (Gas.light d.g (d.launch^2))
  shine_mist [Freq] [Later] {c : Hy Chart} {d : Hy Core} {w : Hy Tensor} {H : Hy Launch} :
    Day c d → CNice subpow 1 N⁻¹ w → LightCost subpow H N⁻¹ →
    ∀ x : Hy (V 4),
      ‖shine c (d.g + w) (spectrum c (d.g + w) (d.launch + H)) x -
        mist d w H x‖ ≲ₛ N ^ (-2 : ℝ)

/-- The mass symbol is suitable for the launch. -/
class ForceTheory : Prop where
  paid [Freq] [Later] {d : Hy Core} {c : Hy Chart}
      {s : Hy (V 4 → V 3 → ℝ)} {p : Hy Face} :
    Chart.Valid c → Background d → Rapid s → Face.Smooth p →
      ∀ j : Hy ℤ, Paid c (launch c d s p j)
  near [Freq] [Later] {d d' : Hy Core} {c : Hy Chart}
      {s s' : Hy (V 4 → V 3 → ℝ)} {p p' : Hy Face} :
    Chart.Valid c → Background d → Background d' →
    Rapid s → Rapid s' → Face.Smooth p → Face.Smooth p' →
    Nudge d d' → (Function.uncurry s ≋ Function.uncurry s') → Face.Near p p' →
      ∀ j : Hy ℤ, PayNear c (launch c d s p j) (launch c d' s' p' j)

/-- Coherent cancellation in the first chaos, as an HS (all outputs)
estimate. We assume a white input estimate, and bundling of the output. -/
class FirstTheory : Prop where
  cancel [Freq] [Later] {d : Hy Core} {s : Hy (V 4 → V 3 → ℝ)}
      {p : Hy Face} {B : Hy Primitive}
      {P Ω : Hy Type} [∀ [UIdx], Nonempty P] [∀ [UIdx], Nonempty Ω]
      [∀ [UIdx], Fintype Ω]
      {A μ : Family (P → Ω → Tensor)} :
    Background d → Rapid s → Face.Smooth p →
    Face.Approximates p (fun a b => B a b) →
    Nat.cast (Fintype.card Ω) ≲[poly] 1 →
    MBill (mask false) true True N A (Npow (-2.5)) →
    (∀ r : Family P, PlaneRule (A r) (μ r) (force d s p) (benchmark d s)) →
    (∀ (r : Family P) (t : Family Ω), CBundle False N (cubicOne d B (A r) (μ r) t)) →
    MBill (mask true) true False N (fun r => cubicOne d B (A r) (μ r))
      (Npow (-1 - theta / 8))

namespace Day

variable [Freq] [Later] [BrightTheory] {c : Hy Chart} {d d' : Hy Core} {p p' : Hy Face}

theorem rapid (h : Day c d) : Rapid (sun c d) :=
  BrightTheory.rapid h

variable [ForceTheory]

theorem paid (h : Day c d) (hp : Face.Smooth p) (j : Hy ℤ) :
    Paid c (budget c d p j) :=
  ForceTheory.paid h.valid h.background h.rapid hp j

theorem payNear (h : Day c d) (h' : Day c d') (hd : Nudge d d')
    (hp : Face.Smooth p) (hp' : Face.Smooth p') (hn : Face.Near p p') (j : Hy ℤ) :
    PayNear c (budget c d p j) (budget c d' p' j) :=
  ForceTheory.near h.valid h.background h'.background h.rapid h'.rapid hp hp'
    hd (BrightTheory.near h h' hd) hn j

end Day

end Mass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
