module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SkyEcho
import OAI.Analysis.Langlands.Age.Convolve

/-! # Spectral response beacon -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Matrix Matrix Ink Skew _root_.MeasureTheory Multiplicative
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Spectrum

open Analysis.Langlands MeasureTheory.Langlands

variable (R : Spectrum ι)

lemma ray_scalar {f : Age R.G} (h : f.Scalar) (g : R.G) :
    R.ray f = ∫ t : ℝ, f.sig (ofAdd t,g) := by
  rw [ray_def, TimeGroup.kappa, integral_prod _ f.regular.integrable]
  change _ = ∫ t : Multiplicative ℝ, f.sig (t,g)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have e (x : R.G) : f.sig (t,x) = f.sig (t,g) := by
    rw [Age.sig_apply, Age.sig_apply, h (t,x), h (t,g)]
    rfl
  simp only [show (fun x => f.sig (t,x)) = fun _ => f.sig (t,g) from funext e]
  simp

lemma fuel :
    ∃ a b, Flame R a ∧ Flame R b ∧ (a.convolve b).Scalar ∧ R.ray (a.convolve b) = 1 := by
  obtain ⟨f,hf,sc,p⟩ := R.plateau 1 zero_le_one
  have x : Flame R f := ⟨hf.nonneg,hf.compact,hf.continuous⟩
  have tile := x.tile x
  have pos : 0 < f.convolve f 1 := by
    rw [Age.convolve_apply x.compact x.compact]
    refine integral_pos_of_integrable_nonneg_nonzero
      (x.cont.mul (x.cont.comp (continuous_inv.mul continuous_const)))
      (x.int_conv x _) (fun _ => mul_nonneg (x.nn _) (x.nn _)) (x := 1) ?_
    simp [p 1 (by simp)]
  have rp : 0 < R.ray (f.convolve f) :=
    integral_pos_of_integrable_nonneg_nonzero (Age.continuous_rt.mul tile.continuous)
      (f.convolve f).regular.integrable (Age.sig_nonneg.mpr tile.nonneg)
      (mul_pos (Age.rt_pos 1) pos).ne'
  let t := (R.ray (f.convolve f))⁻¹
  have hy := hf.smul (show 0 ≤ t from (inv_pos.mpr rp).le)
  have y : Flame R (t • f) := ⟨hy.nonneg,hy.compact,hy.continuous⟩
  refine ⟨_,_,y,x,fun z => ?_,?_⟩
  · rw [Age.convolve_apply y.compact x.compact, Age.convolve_apply y.compact x.compact]
    refine integral_congr_ae (Filter.Eventually.of_forall fun i => ?_)
    dsimp only
    rw [sc (i⁻¹*z), sc (i⁻¹*(z.1,1))]
    rfl
  · have e : (t • f).convolve f = t • (f.convolve f) := by
      ext z
      rw [Age.convolve_apply y.compact x.compact, Age.smul_apply, Age.convolve_apply x.compact x.compact]
      simp only [Age.smul_apply, mul_assoc, integral_const_mul]
    rw [e, map_smul]
    exact inv_mul_cancel₀ rp.ne'

def reader (Z : Mat ι) : Mat ι →ₗ[ℝ] ℝ where
  toFun A := ⟪Z, (normFactor ι)⁻¹ • Aᴴ⟫
  map_add' A B := by simp [smul_add, inner_add_right]
  map_smul' c A := by rw [conjTranspose_smul, star_trivial, smul_comm, real_inner_smul_right]; rfl

lemma north_int {f : Age R.G} (sc : f.Scalar) (mass : R.ray f = 1) (Z) (g) :
    (∫ t : ℝ, ((R.northShade Z).mark f).sig (ofAdd t,g)) = ⟪Z,R.north g⟫ := by
  have h : (∫ t : ℝ, f.sig (ofAdd t,g)) = 1 := (R.ray_scalar sc g).symm.trans mass
  simp only [Age.sig_apply, northShade_apply, ← mul_assoc] at *
  rw [integral_mul_const, h, one_mul]

variable [Nonempty ι]

lemma north_size (g) : ‖R.north g‖ ^ 2 = 2 := by
  rw [north, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, normFactor,
    Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, real_inner_eq_re_trace]
  rw [trace_mul_comm]
  simp [R.unitary]

lemma sky_size {b} (atom : R.M.AtomLaw R.U b) {f : Age R.G} (sc : f.Scalar)
    (mass : R.ray f = 1) : (R.sky f).hsSq = 2*b := by
  have p Z : ‖R.sky f Z‖^2 = b * ∫ g, ⟪Z,R.north g⟫^2 ∂haarProb R.G :=
    atom (reader Z) _ (R.north_int sc mass Z)
  have cont : Continuous R.north := (continuous_const (y := (normFactor ι)⁻¹)).smul R.scout_cont
  have int (Z : Mat ι) : Integrable (fun g => ⟪Z,R.north g⟫^2) (haarProb R.G) :=
    ((continuous_const.inner cont).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Response.hsSq_sum, p, ← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => int (Response.basis ι i))]
  simp [OrthonormalBasis.sum_sq_inner_right, R.north_size, mul_comm]

theorem exists_skyBeacon {b} (atom : R.M.AtomLaw R.U b) :
    ∃ C : Response R, SkyBeacon b C := by
  obtain ⟨a,c,x,y,sc,mass⟩ := R.fuel
  refine ⟨R.sky (a.convolve c), ?_, R.sky_size atom sc mass, ?_⟩
  · intro Z
    exact ⟨_,R.north_int sc mass Z,rfl⟩
  · intro S s r D hs hr hd
    change R.echo D _ = _
    rw [S.echo_formula hs hr hd x y, mass, Study.reachCoeff, Study.slope,
      profile, ← vol_sq, ← div_pow, Real.sqrt_sq (div_nonneg (vol_pos _).le Jθ_pos.le)]
    ring

end Spectrum
end OAI.NumberTheory.Langlands.BlochKato.SR
