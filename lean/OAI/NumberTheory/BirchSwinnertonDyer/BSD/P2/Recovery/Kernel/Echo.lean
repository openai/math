module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyUpper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel

open P1 Common Filter Finset
open scoped Classical Matrix Matrix.Norms.Frobenius ComplexConjugate Topology HilbertSchmidt

variable (k : Kernel) {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (j : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ))

/-- Seam for the pair. -/
def pair (a : ℝ) (g : Gal(F/ℚ)) : Seam :=
  k.probe j H 0 1 + k.probe j H a g

lemma pair_nonneg (a : ℝ) (g : Gal(F/ℚ)) : 0 ≤ k.pair j H a g :=
  add_nonneg (k.probe_nonneg _ _ _ _) (k.probe_nonneg _ _ _ _)

lemma pair_compact (a : ℝ) (g : Gal(F/ℚ)) : (k.pair j H a g).Compact :=
  (k.probe_compact ..).add (k.probe_compact ..)

/-- The normalized length. -/
def echo (a : ℝ) (g : Gal(F/ℚ)) : ℝ := (k.pair j H a g).energy

/-- Twice the energy of the base probe. -/
def twice : ℝ := 2 * (k.probe j H 0 1).energy

def coeff (g : Gal(F/ℚ)) (y : ℝ) : ℂ :=
  ∑ r, P1.mult r y * (k.theta y : ℂ)^2 * color H r g

def mass (y : ℝ) : ℝ := ∑ r, P1.mult r y * (k.theta y)^2 * fixedDim H r

private def power (f : Gal(F/ℚ) → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ r, P1.mult r y * ‖P1.fourier r f (center y)‖^2

private lemma read_energy {p : Seam} {f : Gal(F/ℚ) → ℝ → ℝ} (h : p.Modulates j f) :
    HasSum (power f) (2 * p.energy) := by
  rw [h.energy, spectralEnergy, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hasSum_sum (fun r _ => ((h.bvSignal (Seam.bv _)).fourier_summable r).hasSum)

lemma theta_neg (y : ℝ) : k.theta (-y) = k.theta y := by
  apply Complex.ofReal_injective
  rw [← k.lap, show Complex.I * ↑(-y) = conj (Complex.I*y) by simp, laplace_ofReal_conj,
    k.lap, Complex.conj_ofReal]

omit [IsGalois ℚ F] in
private lemma nsq (a : ℝ) (g : Gal(F/ℚ)) (r : Irr Gal(F/ℚ)) (y : ℝ) :
    ‖P1.fourier r (k.probe_signal H a g) (center y)‖^2 = (k.theta y)^2 * fixedDim H r := by
  rw [probe_fourier, norm_smul, mul_pow, mode_norm]
  simp [Complex.norm_exp]

private lemma single (a : ℝ) (g : Gal(F/ℚ)) :
    HasSum (k.mass H) (2 * (k.probe j H a g).energy) := by
  convert read_energy j (k.modulates j H a g) using 1
  funext y
  simp [mass,power,nsq,mul_assoc]

lemma sum_mass : HasSum (k.mass H) (k.twice j H) := single ..

lemma probe_energy (a : ℝ) (g : Gal(F/ℚ)) :
    (k.probe j H a g).energy = (k.probe j H 0 1).energy :=
  mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((k.single ..).unique (k.single ..))

lemma coeff_one (y : ℝ) : k.coeff H 1 y = k.mass H y := by simp [coeff,mass,color_one]

lemma coeff_le (g : Gal(F/ℚ)) (y : ℝ) : ‖k.coeff H g y‖ ≤ k.mass H y :=
  norm_sum_le_of_le _ fun r _ => by
    rw [norm_mul, norm_mul, norm_pow]
    simp
    exact mul_le_mul_of_nonneg_left (color_norm ..) (by positivity)

lemma coeff_neg (g : Gal(F/ℚ)) (y : ℝ) : k.coeff H g (-y) = conj (k.coeff H g y) := by
  let e : Equiv.Perm (Irr Gal(F/ℚ)) := ⟨star,star,star_star,star_star⟩
  rw [coeff, coeff, ← Equiv.sum_comp e]
  simp [e,color_star,P1.mult_star,k.theta_neg]

variable (a : ℝ) (g : Gal(F/ℚ))

include j in
private lemma mixed (y : ℝ) :
    (power (k.probe_signal H 0 1 + k.probe_signal H a g) y) / 2 - k.mass H y =
      (Complex.exp (Complex.I*y*a) * k.coeff H g y).re := by
  rw [power, div_eq_mul_inv, sum_mul, mass, ← sum_sub_distrib, coeff, mul_sum, Complex.re_sum]
  refine sum_congr rfl (fun r _ => ?_)
  rw [fourier_add_center _ (k.modulates j H 0 1).integrable (k.modulates j H a g).integrable,
    norm_add_sq (𝕜 := ℂ), nsq, nsq, probe_fourier, probe_fourier, inner_smul_left,
    inner_smul_right, mode_inner]
  simp only [RCLike.re_to_complex, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Complex.conj_ofReal]
  rw [show Complex.exp (Complex.I*y*a) * (_ * _ * color H r g) =
    (P1.mult r y : ℂ) * (k.theta y * (Complex.exp (Complex.I*y*a) * k.theta y * color H r g)) from ?_,
    Complex.mul_re ((mult r y : ℕ) : ℂ), Complex.natCast_re, Complex.natCast_im]
  · ring
  · ring

/-- The echo expansion. For H bottom, the coefficient at y is
a sum over r of multiplicity times θ² times conjugate character. -/
theorem echo_sum :
    HasSum (fun y : ℝ => Complex.exp (Complex.I*y*a) * k.coeff H g y)
      (↑(k.echo j H a g - k.twice j H)) := by
  have h : (k.pair j H a g).Modulates j (k.probe_signal H 0 1 + k.probe_signal H a g) := by
    intro z
    simp only [pair, Seam.toProfile_add, Profile.bal_add, Pi.add_apply]
    exact congrArg₂ _ (k.modulates ..) (k.modulates ..)
  let f (y : ℝ) := Complex.exp (Complex.I*y*a) * k.coeff H g y
  have hs : Summable f :=
    (k.sum_mass j H).summable.of_norm_bounded fun y => by
      simpa [f,Complex.norm_exp] using k.coeff_le H g y
  have hc : conj (∑' y, f y) = ∑' y, f y := by
    rw [Complex.conj_tsum]
    exact (tsum_congr (g := fun y => f (-y)) (fun y => by
      simp [f, ← Complex.exp_conj, k.coeff_neg])).trans (Equiv.tsum_eq (Equiv.neg ℝ) f)
  have hm := ((read_energy j h).div_const 2).sub (k.sum_mass j H)
  simp_rw [k.mixed j, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at hm
  rw [echo, hm.unique (Complex.hasSum_re hs.hasSum), Complex.conj_eq_iff_re.mp hc]
  exact hs.hasSum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel
