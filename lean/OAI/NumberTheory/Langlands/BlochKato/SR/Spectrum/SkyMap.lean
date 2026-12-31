module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.SignalCloud
public import OAI.NumberTheory.Langlands.BlochKato.SR.FlameConv
import OAI.Analysis.Langlands.Age.Convolve

/-! # Sky map: encode the distinguished direction in spectral tests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

open Analysis.Langlands

open Ink Skew _root_.MeasureTheory TimeGroup
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

def northShade (Z : Mat ι) : R.Shade :=
  Shade.scoutMap (((normFactor ι)⁻¹ • innerSL ℝ Z).lipschitzWith)

lemma northShade_apply (Z : Mat ι) (f) (z : R.Time) :
    (R.northShade Z).mark f z = f z * ⟪Z,R.north z.2⟫ := by
  rw [north, real_inner_smul_right]
  rfl

def still : Age R.G →ₗ[ℝ] R.M.Space :=
  R.M.fixed.starProjection.toLinearMap.comp R.M.vec

/-- A response-shaped map. -/
def sky (f : Age R.G) : Response R where
  toFun Z := R.still ((R.northShade Z).mark f)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext z
    simp [northShade_apply, inner_add_left, mul_add]
  map_smul' c X := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext z
    simp [northShade_apply, real_inner_smul_left, mul_left_comm]

lemma sky_apply (f) (Z) : R.sky f Z = R.still ((R.northShade Z).mark f) := rfl

lemma sky_add (f g) : R.sky (f+g) = R.sky f + R.sky g := by
  apply LinearMap.ext
  intro Z
  rw [LinearMap.add_apply, sky_apply, sky_apply, sky_apply, ← map_add]
  congr 1
  ext z
  simp [northShade_apply, add_mul]

def echo (D : Response R) (f) := D.pair (R.sky f)

lemma echo_add (D) (f g) : R.echo D (f+g) = R.echo D f + R.echo D g := by
  simp [echo, Response.pair, sky_add, inner_add_left]

lemma echo_zero (D) : R.echo D 0 = 0 := by simpa using R.echo_add D 0 0

namespace Cloud

variable {R} (C D : R.Cloud)

def mix (p : C.I × D.I) := (normFactor ι)⁻¹ • (C.vertex p.1 * D.vertex p.2)

def sparks (f g : Age R.G) (p : C.I × D.I) :=
  ((C.mask p.1).mark f).convolve ((D.mask p.2).mark g)

/-- A cloud can safely be used for localizing a flame. -/
structure Safe (f : Age R.G) : Prop where
  flame : Flame R f
  ok : ∀ i, Flame R ((C.mask i).mark f)

variable {C D} {f g : Age R.G}

private lemma split (h : C.Safe f) (k : D.Safe g) (s : C.I × D.I → ℝ)
    (β : R.G → ℝ) (e : ∀ a b, β (a*b) = ∑ p, s p * ((C.mask p.1).val a * (D.mask p.2).val b)) (z) :
    f.convolve g z * β z.2 = (∑ p, s p • C.sparks D f g p) z := by
  rw [Age.convolve_apply h.flame.compact k.flame.compact, ← integral_mul_const]
  have ap (p) : C.sparks D f g p z =
      ∫ y, (C.mask p.1).mark f y * (D.mask p.2).mark g (y⁻¹*z) ∂kappa R.G :=
    Age.convolve_apply (h.ok _).compact (k.ok _).compact z
  simp only [Age.sum_apply, Age.smul_apply, ap, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ => ((h.ok _).int_conv (k.ok _) z).const_mul (s p))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have eq := e y.2 (y⁻¹*z).2
  rw [← Prod.snd_mul, mul_inv_cancel_left] at eq
  dsimp only
  rw [eq, Finset.mul_sum]
  apply Finset.sum_congr rfl fun p _ => ?_
  rw [Shade.mark_apply, Shade.mark_apply]
  ring

lemma Safe.sum (h : C.Safe f) (k : D.Safe g) :
    ∑ p, C.sparks D f g p = f.convolve g := by
  ext z
  have e (a b : R.G) : (1:ℝ) = ∑ p : C.I × D.I, 1 * ((C.mask p.1).val a * (D.mask p.2).val b) := by
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, C.total, D.total]
  simpa only [mul_one, one_smul] using (split h k (fun _ => 1) (fun _ => 1) e z).symm

lemma Safe.sky (h : C.Safe f) (k : D.Safe g) (Z) :
    R.sky (f.convolve g) Z = ∑ p, ⟪Z,C.mix D p⟫ • R.still (C.sparks D f g p) := by
  simp only [sky_apply, ← map_smul R.still, ← map_sum]
  congr 1
  ext z
  rw [northShade_apply]
  refine split h k _ (fun a => ⟪Z,R.north a⟫) ?_ z
  intro a b
  rw [show R.north (a*b) = (normFactor ι)⁻¹ • R.scout (a*b) from rfl, scout_mul,
    ← C.spans, ← D.spans, Fintype.sum_prod_type]
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum, Finset.smul_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, real_inner_smul_right, mix]
  ring

lemma Safe.echo (h : C.Safe f) (k : D.Safe g) (W : Response R) :
    R.echo W (f.convolve g) = ∑ p, ⟪R.still (C.sparks D f g p),W (C.mix D p)⟫ := by
  rw [Spectrum.echo, Response.pair_sum]
  simp only [h.sky k, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  simp only [← real_inner_smul_right, ← map_smul W, ← inner_sum, ← map_sum,
    (Response.basis ι).sum_repr']

end Cloud
end OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
