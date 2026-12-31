module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRBeacon
import OAI.NumberTheory.Langlands.BlochKato.SR.Linearity

/-!
# Directional graph precision

For response in direction `Z`, the matrix `twin Z g` can be bounded
above, giving a lower bound on precision. We will use `±Z` close to
`north g` with the same sign, hence bounds close to `±1`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Ink _root_.Matrix Skew
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

namespace Spectrum

open Analysis.Langlands Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- Twice the directional cast onto the label axis (a Hermitian matrix). -/
def twin (Z : Mat ι) (g : R.G) :=
  normFactor ι • (Z * R.U g + (R.U g)ᴴ * Zᴴ)

/-- Strict bound on the cast. -/
def Lit (Z : Mat ι) (g : R.G) (d : ℝ) : Prop :=
  ((2*d) • 1 - R.twin Z g).PosDef

/-- Scalar precision predictor, `m` the cross coefficient. -/
def beam (s r m : ℝ) (z : R.Time) :=
  Real.exp s + Real.exp r / Age.u z - m / Age.rt z

def stop (s r t d : ℝ) := 4 * t * d * vol (s+r)

private def push (s r : ℝ) (z : R.Time) : Mat (PairIx ι) →ₗ[ℝ] Mat ι where
  toFun A := (R.graph z)ᴴ * wrap s r A * R.graph z
  map_add' _ _ := by simp [wrap, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [wrap]

private lemma push_pos (s r) (z : R.Time) {A} (h : Matrix.PosSemidef A) :
    (R.push s r z A).PosSemidef :=
  (h.mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _

private lemma push_val (s r) (z : R.Time) (Q : Slice ι) :
    R.push s r z Q.val = R.net (focus s r Q) z := by
  rw [net, focus_prec]; rfl

private lemma push_J (s r) (z : R.Time) (Z : Mat ι) :
    R.push s r z (J Z).val = (-(vol (s+r) / Age.rt z)) • R.twin Z z.2 := by
  rw [J_val, map_smul]
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, wrap_eq, graph, smul_zero]
  rw [Matrix.mul_assoc, fromBlocks_mul_fromRows,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [twin, div_eq_mul_inv, smul_add, smul_smul]
  ring_nf

lemma beam_gap (s r) (z : R.Time) {t : ℝ} (ht : 0 < t)
    {Z d} (lit : R.Lit Z z.2 d) :
    (R.net (focus s r (Skew.point (t • Z))) z - R.beam s r (stop s r t d) z • 1).PosDef := by
  have p := R.push_pos s r z (remnant_lower (Skew.point (t • Z)))
  have one := R.push_val s r z 1
  rw [focus_one, net_rect, Cov.Point.val_one] at one
  have e : (Cov.log (Skew.point (t • Z))).val = t • (J Z).val := by
    rw [Skew.point, Cov.log_exp, map_smul]; rfl
  rw [remnant, map_sub, map_sub, one, e, map_smul, map_smul, push_val, push_J] at p
  have a : 0 < 2*t*vol (s+r)/(Age.rt z) :=
    div_pos (mul_pos (by positivity) (vol_pos _)) (Age.rt_pos _)
  unfold Lit at lit
  convert (lit.smul a).add_posSemidef p using 1
  unfold beam stop
  module

end Spectrum
end OAI.NumberTheory.Langlands.BlochKato.SR
