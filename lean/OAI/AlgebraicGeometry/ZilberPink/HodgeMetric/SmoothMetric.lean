module

import Mathlib.Analysis.Calculus.FDeriv.Star
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.NormalFrames
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter _root_.Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

variable {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ}

lemma smooth_H (h : Regular B F z) :
    ContDiffAt ℝ 3 (fun w => B.H (F w)) z := by
  classical
  let G w := if hw : B.Positive (F w) then hw.flag else h.self_of_nhds.1.flag
  have e : F =ᶠ[𝓝 z] fun w => (G w).fil := by
    filter_upwards [h] with w hw
    dsimp [G]; rw [dite_eq_left hw.1]; rfl
  let r : ((n → ℂ) →L[ℂ] n → ℂ) →ₗ[ℝ] Mat n :=
    ⟨⟨fun f => of fun i j => f (Pi.single j 1) i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have P (p) : ContDiffAt ℝ 3 (fun w => B.P (F w) p) z := by
    refine ((r.toContinuousLinearMap.analyticAt _).comp
      ((h.self_of_nhds.2.congr e).analyticAt_P p)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h] with w hw
    ext i j
    change _ = (G w).P p (Pi.single j 1) i
    rw [show G w = hw.1.flag from dite_eq_left hw.1, ← hw.1.P_mulVec]
    simp
  unfold Pairing.H Pairing.C Pairing.gr
  exact contDiffAt_const.mul (.sum fun p _ => (contDiffAt_const (c := (-1 : ℂ)^p)).smul ((P p).sub (P (p+1))))

variable {p : n → ℤ} {g : Gauge n}

@[expose]
def rates (B : Pairing n) (F : ℂ → Filtration n) (z v : ℂ) :=
  fderiv ℝ (fun w => B.H (F w)) z v

lemma read_rates (hz : Regular B F z) (h : Ortho B F p g z) (v) :
    star (g z).val * rates B F z v * (g z).val = (-2 : ℂ) • psi p g z v := by
  let := Schwarz.of_prerequisites
  have s := Schwarz.harmonic hz h
  let G w := (g w).val
  let H w := B.H (F w)
  have dg : DifferentiableAt ℝ G z := h.smooth.differentiableAt (by decide)
  have dh : DifferentiableAt ℝ H z := (smooth_H hz).differentiableAt (by decide)
  have e : (fun w => star (G w) * H w * G w) =ᶠ[𝓝 z] fun _ => 1 :=
    h.frames.mono fun _ t => t.metric
  have dg' : fderiv ℝ G z v = G z * flat g z v := by
    rw [flat,← mul_assoc,Units.mul_inv,one_mul]
  have d := prodD (dg.star.mul dh) dg v
  erw [e.fderiv_eq, fderiv_const, _root_.zero_apply,
    prodD dg.star dh, fderiv_star (𝕜 := ℝ) (f := G)] at d
  change 0 = star (G z) * H z * fderiv ℝ G z v +
    (star (G z) * rates B F z v + star (fderiv ℝ G z v) * H z) * G z at d
  have m : star (G z) * H z * G z = 1 := e.self_of_nhds
  rw [dg',star_mul,← mul_assoc _ (G z),m,one_mul,add_mul,mul_assoc (star (flat _ _ _)),
      mul_assoc (star (flat _ _ _)),m,mul_one,s.decomp,star_add,s.skew,
      show star (psi p g z v) = psi p g z v by simp [psi,add_comm]] at d
  rw [neg_smul,two_smul ℂ]
  change star (G z) * _ * G z = _
  rw [eq_neg_iff_add_eq_zero,d]
  abel

open Complex (I)

@[expose] def beat (B : Pairing n) (F : ℂ → Filtration n) (z : ℂ) :=
  (-1/4 : ℂ) • (rates B F z 1 - I • rates B F z I)

/-- The Higgs field read from metric variation. -/
lemma beat_eq (hz : Regular B F z) (h : Ortho B F p g z) :
    star (g z).val * beat B F z * (g z).val = theta p g z 1 := by
  let := Schwarz.of_prerequisites
  rw [beat, Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,read_rates hz h,read_rates hz h,
    psi,psi,(Schwarz.harmonic hz h).hol I,star_smul,Complex.star_def,Complex.conj_I]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  ring

lemma theta_smooth (hz : Regular B F z) (h : Ortho B F p g z) :
    ContDiffAt ℝ 2 (fun w => theta p g w 1) z := by
  have c v : ContDiffAt ℝ 2 (fun w => rates B F w v) z :=
    ((smooth_H hz).fderiv_right (by decide)).clm_apply contDiffAt_const
  have d : ContDiffAt ℝ 2 (beat B F) z :=
    (contDiffAt_const (c := (-1/4 : ℂ))).smul ((c _).sub ((contDiffAt_const (c := I)).smul (c _)))
  have st : ContDiffAt ℝ 2 (fun w => star (g w).val) z :=
    (starL' ℝ).contDiff.contDiffAt.comp z h.smooth
  exact ((st.mul d).mul h.smooth).congr_of_eventuallyEq
    (((eventually_eventually_nhds.mpr hz).and h.eventually).mono fun _ e => (beat_eq e.1 e.2).symm)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
