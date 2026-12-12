module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Energy
public import OAI.NumberTheory.Transcendence.Shared.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Star


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter _root_.Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

open Laplacian
open Complex (I)

namespace Bochner

variable {z : ℂ}

lemma cr_lap {T A : ℂ → Mat n} (c : ContDiffAt ℝ 2 T z)
    (d : DifferentiableAt ℝ A z) (a : A z = 0)
    (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ T w 1 + I • fderiv ℝ T w I =
      T w * A w - A w * T w) :
    Δ T z =
      let g := I • fderiv ℝ A z I - fderiv ℝ A z 1
      g * T z - T z * g := by
  let L : (ℂ →L[ℝ] Mat n) →L[ℝ] Mat n :=
    ContinuousLinearMap.apply ℝ _ 1 + I • ContinuousLinearMap.apply ℝ _ I
  have dt := c.differentiableAt (by decide)
  have h : L ∘ fderiv ℝ T =ᶠ[𝓝 z] (fun w => T w * A w) - (fun w => A w * T w) := cr
  let H := fderiv ℝ (fderiv ℝ T) z
  have e v : H v 1 + I • H v I = T z * fderiv ℝ A z v - fderiv ℝ A z v * T z := by
    have tt := (c.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
    change (L.comp H) v = _
    erw [← (L.hasFDerivAt.comp z tt.hasFDerivAt).fderiv,h.fderiv_eq,
      fderiv_sub (dt.mul d) (d.mul dt)]
    change fderiv ℝ (fun w => T w * A w) z v - fderiv ℝ (fun w => A w * T w) z v = _
    erw [prodD dt d, prodD d dt,a,mul_zero,zero_mul,zero_add,add_zero]
  rw [Lap.coord Complex.orthonormalBasisOneI,Fin.sum_univ_two]
  rw [Complex.coe_orthonormalBasisOneI]
  dsimp only
  change H 1 1 + H I I = _
  have s : H 1 I = H I 1 := c.isSymmSndFDerivAt (by simp) _ _
  calc
    _ = (H 1 1 + I • H 1 I) - I • (H I 1 + I • H I I) := by
      rw [s,smul_add,smul_smul,Complex.I_mul_I,neg_smul,one_smul]; abel
    _ = _ := by
      rw [e,e,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
      abel

lemma skew_deriv {X : ℂ → Mat n} (d : DifferentiableAt ℝ X z)
    (s : ∀ᶠ w in 𝓝 z, star (X w) = -X w) (v : ℂ) :
    star (fderiv ℝ X z v) = -fderiv ℝ X z v := by
  have e : star X =ᶠ[𝓝 z] -X := s
  have := congrArg (fun L : ℂ →L[ℝ] Mat n => L v) e.fderiv_eq
  erw [d.hasFDerivAt.neg.fderiv,fderiv_star (𝕜 := ℝ) (f := X)] at this
  exact this

lemma pair_skew {X : Mat n} (s : star X = -X) (T : Mat n) :
    pair (commTerm T) X = 0 := by
  have e := pair_symm (commTerm T) X
  rw [pair_def,pair_def,s,neg_mul,trace_neg,trace_mul_comm X,Complex.neg_re,
      show star (commTerm T) = commTerm T by simp [commTerm]] at e
  rw [pair_def,show star (commTerm T) = commTerm T by simp [commTerm]]
  linarith

lemma bochner {T X Y : ℂ → Mat n} (c : ContDiffAt ℝ 2 T z)
    (dx : DifferentiableAt ℝ X z) (dy : DifferentiableAt ℝ Y z)
    (sx : ∀ᶠ w in 𝓝 z, star (X w) = -X w)
    (sy : ∀ᶠ w in 𝓝 z, star (Y w) = -Y w)
    (x0 : X z = 0) (y0 : Y z = 0)
    (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ T w 1 + I • fderiv ℝ T w I =
      T w * (X w + I • Y w) - (X w + I • Y w) * T w)
    (curvature : fderiv ℝ Y z 1 - fderiv ℝ X z I = (2 * I) • commTerm (T z)) :
    pair (T z) (Δ T z) = 2 * ‖commTerm (T z)‖^2 := by
  let A := X + I • Y
  have l := cr_lap c (dx.add (dy.const_smul I)) (by simp [x0,y0]) cr
  have da v : fderiv ℝ A z v = fderiv ℝ X z v + I • fderiv ℝ Y z v := by
    erw [(dx.hasFDerivAt.add (dy.hasFDerivAt.const_smul I)).fderiv]
    rfl
  have e : I • fderiv ℝ A z I - fderiv ℝ A z 1 =
      (2:ℝ) • commTerm (T z) - fderiv ℝ X z 1 - fderiv ℝ Y z I := by
    rw [da,da,show fderiv ℝ Y z 1 = (2 * I) • commTerm (T z) + fderiv ℝ X z I from
      sub_eq_iff_eq_add.mp curvature,two_smul ℝ]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  dsimp only at l
  erw [pair_symm,l,pair_comm,e,pair_symm,map_sub,map_sub,map_smul,
    pair_self,pair_skew (skew_deriv dx sx _),pair_skew (skew_deriv dy sy _),sub_zero,sub_zero]
  rfl

end Bochner

lemma theta_lap {p : n → ℤ} {g : Gauge n} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, Harmonic p g w)
    (c : ContDiffAt ℝ 2 (fun w => theta p g w 1) z)
    (a : ∀ v, head p g z v = 0) :
    pair (theta p g z 1) (Δ (fun w => theta p g w 1) z) =
      2 * ‖commTerm (theta p g z 1)‖ ^ 2 := by
  have q := h.self_of_nhds
  apply Bochner.bochner c (q.head_diff 1) (q.head_diff I)
    (h.mono fun _ t => t.skew 1) (h.mono fun _ t => t.skew I) (a _) (a _)
  · filter_upwards [h,eventually_eventually_nhds.mpr h] with w s e
    have de : fderiv ℝ (theta p g · I) w 1 = I • fderiv ℝ (theta p g · 1) w 1 := by
      have ee : (theta p g · I) =ᶠ[𝓝 w] I • (theta p g · 1) :=
        e.mono fun _ t => t.hol I
      erw [ee.fderiv_eq]
      erw [((s.theta_diff 1).hasFDerivAt.const_smul I).fderiv]
      rfl
    have key := s.closed 1 I
    rw [extD,de,wedge,wedge,s.hol I,Matrix.mul_smul,Matrix.smul_mul] at key
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply smul_right_injective _ Complex.I_ne_zero
    simp only [smul_add,smul_sub,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
    rw [← sub_eq_zero,← key]
    abel
  · have j := q.curvature 1 I
    rw [curv,wedge,a,a,zero_mul,sub_self,add_zero,
      wedge,wedge,starOne,starOne,q.hol I,star_smul,Complex.star_def,Complex.conj_I] at j
    change extD (head p g) z 1 I = _
    rw [j,commTerm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    module

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
