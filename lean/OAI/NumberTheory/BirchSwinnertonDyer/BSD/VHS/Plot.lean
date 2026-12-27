module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Bochner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Normal
import Mathlib.Analysis.Analytic.Constructions

/-!
Metric properties of variations on plots.
The canonical metric and grading are real analytic. In a normal frame,
the metric logarithmic derivative is -2 times the frame logarithmic derivative,
and equals 2i times the grading derivative in the quarter-turned direction.
This implies the harmonic map equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate



structure Plot (ι : Type*) where
  w : ι → ℤ
  B : Matrix ι ι ℂ
  F : ℂ → Fil ι

namespace Plot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def h (P : Plot ι) (z : ℂ) := polarMetric P.w P.B (P.F z)

def H (P : Plot ι) (z : ℂ) := polarGrading P.w P.B (P.F z)

def Good (P : Plot ι) (z : ℂ) := GoodAt P.w P.B P.F z

structure Gauge (P : Plot ι) (z : ℂ) where
  g : ℂ → Matrix ι ι ℂ
  R : Matrix ι ι ℂ
  normal : NormalAt P.w P.B P.F z g R

def D (w : ι → ℤ) : Matrix ι ι ℂ :=
  diagonal (fun i => (w i : ℂ))

variable {P : Plot ι} {z : ℂ}

lemma gauge (hz : P.Good z) : Nonempty (Gauge P z) := by
  change GoodAt .. at hz
  obtain ⟨g,R,n,-⟩ := hz.normal hz.polar.frame
  exact ⟨⟨g,R,n⟩⟩

namespace Gauge
variable (N : Gauge P z)
include N

lemma ortho : Ortho P.w P.B (P.F z) (N.g z) := N.normal.ortho.self_of_nhds

lemma unit : IsUnit (N.g z) := N.ortho.isUnit

lemma white : White (P.h z) (N.g z) := N.ortho.white

lemma grading : observe (N.g z) (P.H z) = D P.w := by
  rw [observe_def,H,N.ortho.grading,mat_inv_mul_cancel N.unit,D]

lemma regular : Regular P.h z := by
  refine ⟨?_, N.normal.ortho.mono fun t ot => ⟨_,ot.white⟩⟩
  have j := jet 1 (an_inv N.normal.analytic N.unit)
  exact ((j.adj.mul j).congr (g := P.h)
    (N.normal.ortho.mono fun t ot => ot.metric_eq.symm)).an

lemma an_H : AnalyticAt ℝ P.H z :=
  have a := N.normal.analytic
  ((a.mul analyticAt_const).mul (an_inv a N.unit)).congr
    (N.normal.ortho.mono fun _ ot => ot.grading_eq.symm)

def tangent (v : ℂ) := v • N.R + conj v • N.Rᴴ

lemma tangent_adj (v : ℂ) : (N.tangent v)ᴴ = N.tangent v := by
  simp [tangent,add_comm]

lemma jet_g (v : ℂ) : Jet z v N.g (N.g z * N.tangent v) :=
  ⟨N.normal.analytic,N.normal.derivative v⟩

lemma alpha_tangent (v : ℂ) :
    observe (N.g z) (alpha P.h v z) = (-2 : ℂ) • N.tangent v := by
  have j := N.jet_g v
  have e := ((j.adj.mul (N.regular.jet_alpha v)).mul j).compare (jet_const 1)
    (N.normal.ortho.mono fun t ot => ot.metric)
  rw [add_mul,conjTranspose_mul,N.tangent_adj,mul_assoc (N.tangent v),mul_assoc (N.tangent v),N.white.eq,mul_one,
      ← mul_assoc _ (P.h z),N.white.observe,
      ← mul_assoc,N.white.eq,one_mul] at e
  rw [neg_smul,two_smul,eq_neg_iff_add_eq_zero]
  rwa [← add_assoc,add_comm (observe _ _)]

lemma dd_grading (v : ℂ) :
    observe (N.g z) (dd v P.H z) = N.tangent v * D P.w - D P.w * N.tangent v := by
  have e := ((jet v N.an_H).mul (N.jet_g v)).compare
    ((N.jet_g v).right (D P.w))
    (N.normal.ortho.mono fun t ot => ot.grading)
  rw [observe_spec N.unit (dd ..),← mul_assoc,observe_spec N.unit (P.H z),
      N.grading,mul_assoc,mul_assoc,← mul_add] at e
  exact eq_sub_of_add_eq (N.unit.mul_left_cancel e)

lemma tangent_D (v : ℂ) :
    N.tangent (Complex.I * v) * D P.w - D P.w * N.tangent (Complex.I * v) =
    Complex.I • N.tangent v := by
  have r : N.R * D P.w - D P.w * N.R = N.R := by
    ext i j
    rw [D,Matrix.sub_apply,mul_diagonal,diagonal_mul]
    by_cases e : P.w i = P.w j - 1
    · rw [e]
      push_cast
      ring
    · simp [N.normal.lower i j e]
  have adj : (D P.w)ᴴ = D P.w := by simp [D]
  have s := congrArg conjTranspose r
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,adj] at s
  rw [tangent,tangent,map_mul,Complex.conj_I,neg_mul,neg_smul,← sub_eq_add_neg,
      sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm]
  rw [sub_sub_sub_comm,← smul_sub,r,← smul_sub,
      ← neg_sub (D P.w * N.Rᴴ),s,smul_neg,sub_neg_eq_add,smul_add,smul_smul,smul_smul]

lemma comm :
    observe (N.g z) (alpha P.h Complex.I z) * D P.w -
      D P.w * observe (N.g z) (alpha P.h Complex.I z) =
      Complex.I • observe (N.g z) (alpha P.h 1 z) := by
  have e := N.tangent_D 1
  rw [mul_one] at e
  rw [N.alpha_tangent,N.alpha_tangent,smul_mul_assoc,mul_smul_comm,← smul_sub,e,smul_comm]

end Gauge

namespace Good
variable (hz : P.Good z)
include hz

lemma regular : Regular P.h z := (gauge hz).some.regular

lemma an_H : AnalyticAt ℝ P.H z := (gauge hz).some.an_H

lemma alpha_eq (v : ℂ) :
    alpha P.h v z = (2 * Complex.I) • dd (Complex.I * v) P.H z := by
  obtain ⟨N⟩ := gauge hz
  apply observe_inj N.unit
  rw [N.alpha_tangent,map_smul,N.dd_grading,N.tangent_D,smul_smul,
      mul_assoc,Complex.I_mul_I,mul_neg_one]

lemma dd_eq (v : ℂ) :
    dd v P.H z = (Complex.I / 2) • alpha P.h (Complex.I * v) z := by
  have c : Complex.I / 2 * (2 * Complex.I) = -1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0), Complex.I_mul_I]
  rw [hz.alpha_eq,← mul_assoc,Complex.I_mul_I,neg_one_mul,smul_smul,c,dd,dd,
      map_neg,neg_one_smul,neg_neg]

end Good

lemma harmonic (h : ∀ᶠ t in 𝓝 z, P.Good t) : Harm P.h z := by
  have a := h.self_of_nhds.an_H
  have jx := (jet 1 (an_dd a Complex.I)).csmul (2 * Complex.I)
  have jy := ((jet Complex.I (an_dd a 1)).csmul (2 * Complex.I)).neg
  have ex : (fun t => (2 * Complex.I) • dd Complex.I P.H t) =ᶠ[𝓝 z] alpha P.h 1 := by
    filter_upwards [h] with t ht
    rw [ht.alpha_eq,mul_one]
  have ey : (fun t => -((2 * Complex.I) • dd 1 P.H t)) =ᶠ[𝓝 z] alpha P.h Complex.I := by
    filter_upwards [h] with t ht
    rw [ht.alpha_eq,Complex.I_mul_I,dd,dd,map_neg,smul_neg]
  rw [Harm,(jx.congr ex).der,(jy.congr ey).der,dd_comm a,add_neg_cancel]

lemma energy_estimate (w : ι → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Plot ι), P.w = w →
      ∀ {z : ℂ}, (∀ᶠ t in 𝓝 z, P.Good t) →
        energy P.h z ^ 2 ≤ C * lap (energy P.h) z := by
  obtain ⟨C,hC,h⟩ := curvature (D w)
  refine ⟨C,hC,?_⟩
  rintro P rfl z he
  obtain ⟨N⟩ := gauge he.self_of_nhds
  exact h N.regular ((eventually_eventually_nhds.mpr he).mono fun _ => harmonic) N.white N.comm

private def toR (w : ι → ℤ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (-1 / 2 : ℂ) • (IFT.lower w).toLinearMap

private lemma toR_eq (N : Gauge P z) :
    toR P.w (observe (N.g z) (alpha P.h 1 z)) = N.R := by
  rw [N.alpha_tangent,toR,LinearMap.smul_apply,map_smul,smul_smul,
      show (-1/2:ℂ) * -2 = 1 by norm_num, one_smul]
  ext i j
  change IFT.lower P.w _ _ _ = _
  rw [IFT.lower_apply,Gauge.tangent,one_smul,map_one,one_smul]
  split
  · rw [Matrix.add_apply,conjTranspose_apply,N.normal.lower j i (by omega),star_zero,add_zero]
  · rw [N.normal.lower i j (by omega)]

lemma R_estimate (w : ι → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Plot ι), P.w = w →
      ∀ {z : ℂ} (N : P.Gauge z), ‖N.R‖ ^ 2 ≤ C * energy P.h z := by
  obtain ⟨C,hC,h⟩ := mass_bound ((toR w).restrictScalars ℝ)
  refine ⟨C,hC,?_⟩
  rintro P rfl z N
  rw [N.regular.energy_eq N.white,← toR_eq N]
  exact h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Plot
