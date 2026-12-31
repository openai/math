module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRBeacon
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import OAI.Analysis.Langlands.Age.Atoms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleComp
import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.PrismRead
import OAI.Analysis.Langlands.FourierBasic

/-!
# The beacon in mode coordinates

Cf. `OAI.Analysis.Langlands.Age.Note` (sample identities),
`OAI.Analysis.Langlands.Age.Score.Atoms.Center` (cancel a frequency by a half-period).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Analysis.Langlands

open _root_.MeasureTheory Multiplicative Ink Skew
open scoped RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- Mode realization. Its last clause pins the beacon to the central mode samples. -/
theorem playback (Z : UDual R.G → Measure ℝ) (h : R.M.Atoms Z) :
    ∃ D : R.M.Space →ₗᵢ[ℝ] lp (fun i : UDual R.G × ℝ ↦ i.1.Mat) 2,
      (∀ f X t, D (R.M.vec f) (X, t) = √((Z X).real {t}) • f.sample X t) ∧
      (∀ {b} {C : Response R}, SkyBeacon b C → ∀ (A : Mat ι) X (t : ℝ),
        D (C A) (X, t) = √((Z X).real {t}) •
          (if t = 0 then X.fourier (fun g ↦ ⟪A, R.north g⟫) else 0)) := by
  have hint (f : Age R.G) : Integrable (fun z ↦ (f.sig z : ℂ)) (TimeGroup.kappa R.G) :=
    f.regular.integrable.ofReal
  let lin (i : UDual R.G × ℝ) : Age R.G →ₗ[ℝ] i.1.Mat := {
    toFun f := f.sample i.1 i.2
    map_add' f g := by
      unfold Age.sample
      rw [← _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_add (hint f) (hint g)]
      congr 1
      ext z
      simp
    map_smul' c f := by
      unfold Age.sample
      rw [RingHom.id_apply, ← Complex.coe_smul, ← _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_smul]
      congr 1
      ext z
      simp }
  let L (i : UDual R.G × ℝ) := √((Z i.1).real {i.2}) • lin i
  obtain ⟨D, d⟩ := R.readouts L (fun f ↦ by
    convert h f using 1
    funext i
    simp [L, lin, norm_smul, mul_pow, Real.sq_sqrt measureReal_nonneg, Age.atom, Function.uncurry])
  have read (f : Age R.G) X t :
      D (R.M.vec f) (X, t) = √((Z X).real {t}) • f.sample X t :=
    d f _
  refine ⟨D, read, ?_⟩
  intro b C hc A X t
  obtain ⟨f, moment, e⟩ := hc.central A
  rw [e]
  let k t := (lp.evalCLM ℝ _ _ (X, t)).comp D.toContinuousLinearMap
  have eq (g : Age R.G) t : k t (R.M.vec g) = √((Z X).real {t}) • g.sample X t :=
    read g X t
  have slide (g : Age R.G) (t s : ℝ) :
      (g.slide s).sample X t = Complex.exp (Complex.I * t * s) • g.sample X t := by
    rw [Age.slide]
    rw [Age.sample, Age.sample]
    simp only [Age.sig_left]
    rw [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_mul_left (hint g)]
    erw [TimeMode.ρ_apply]
    simp [timeChar_apply]
  split
  next hz =>
    subst t
    apply R.steady_fixed (k 0)
    intro s
    rw [eq, slide, Age.sample, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_eq_fourier_angFT (hint f)]
    simp [angFT_zero, integral_complex_ofReal, moment]
  next hz =>
    rw [smul_zero]
    apply R.alternating_fixed (k t) (Real.pi/t)
    intro g
    rw [eq, eq, slide]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast hz
    push_cast
    rw [show Complex.I * t * ((Real.pi:ℂ) / t) = Real.pi * Complex.I by field_simp,
      Complex.exp_pi_mul_I]
    simp

end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
