module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The double point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B}
  {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {M : G.Choice}

open Polynomial

variable {p : B.H.Pt}

private lemma eval_divX {p : ℂ[X]} (hp : p.coeff 0 = 0) (z : ℂ) :
    p.eval z = z * p.divX.eval z := by
  have h := congrArg (eval z) p.divX_mul_X_add
  simpa [hp,mul_comm] using h.symm

def carol (G : Geometry B) (p : B.H.Pt) (z : ℂ) := (G.eval p).divX.divX.eval z

lemma doublePoint_zero : carol G p 0 = (G.eval p).coeff 2 := by
  rw [carol,← coeff_zero_eq_eval_zero, coeff_divX, coeff_divX]

lemma doublePoint_eval (g : G.Good) (d : Geometry.Edge p) (z) :
    (G.eval p).eval z = z ^ 2 * carol G p z := by
  rw [eval_divX,eval_divX,← mul_assoc,pow_two]
  · rfl
  · rw [coeff_divX]; exact (g.double p d).1
  · rw [Plain.Strip.eval,coeff_map,g.zero,map_zero]

lemma doublePoint_analytic : AnalyticAt ℂ (carol G p) 0 := AnalyticOnNhd.eval_polynomial _ _ trivial

lemma doublePoint_ne (g : G.Good) (d : Geometry.Edge p) : carol G p 0 ≠ 0 := by
  rw [doublePoint_zero]; exact (g.double p d).2

def canticle (T : LineCohomology.Line G n) (p : B.H.Pt) (z : ℂ) :=
  (carol G p z)⁻¹ • (T.num p).map (fun q => q.divX.eval z) - 1

lemma canticle_zero : canticle T p 0 = T.A p := by
  simp only [canticle,LineCohomology.Line.A,doublePoint_zero,← coeff_zero_eq_eval_zero,coeff_divX, Nat.zero_add]

open scoped Matrix.Norms.Elementwise

lemma canticle_analytic (g : G.Good) (d : Geometry.Edge p) :
    AnalyticAt ℂ (canticle T p) 0 := by
  refine (AnalyticAt.smul (doublePoint_analytic.inv (doublePoint_ne g d)) ?_).sub analyticAt_const
  exact analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr
    (fun j => AnalyticOnNhd.eval_polynomial _ _ trivial))

lemma canticle_eval (g : G.Good) (h : T.Good M) (d : Geometry.Edge p)
    {z} (k : G.toStrip.Good p z) :
    canticle T p z = (z / (G.eval p).eval z) • (T.num p).map (eval z) - 1 := by
  have e := doublePoint_eval g d z
  have ne : z ≠ 0 := by intro hz; exact k (e.trans (by simp [hz]))
  unfold canticle
  congr 1
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply]
  rw [eval_divX (p := T.num p i j), e, ← mul_assoc, pow_two]
  · rw [div_mul_eq_mul_div, div_mul_eq_div_div,div_self (mul_ne_zero ne ne),one_div]
  · exact congrArg (fun a => a i j) (h.double p d).1

def stanza (G : Geometry B) (n : Type) [DecidableEq n] (z : ℂ) :
    Matrix n (G.Index n) ℂ := .of fun i j => if i = j.2 then z ^ j.1.val else 0

def doubleFrame (G : Geometry B) (n : Type) [DecidableEq n] (p : B.H.Pt) (z : ℂ) :=
  (carol G p z)⁻¹ • stanza G n z

omit [Fintype n] in
lemma doubleFrame_zero : doubleFrame G n p 0 = G.R n p := by
  rw [doubleFrame,Geometry.R,doublePoint_zero]
  congr 1; ext i j
  simp only [stanza,of_apply]
  by_cases h : j.1.val = 0
  · simp [h]
  · simp [h,zero_pow h]

omit [FiniteDimensional ℚ E] [Fintype ι] [Fintype n] in
lemma stanza_continuous : Continuous (stanza G n) := by
  apply continuous_matrix; intro i j
  simp only [stanza,of_apply]
  split_ifs
  · fun_prop
  · exact continuous_const

omit [Fintype n] in
lemma doubleFrame_continuous (g : G.Good) (d : Geometry.Edge p) :
    ContinuousAt (doubleFrame G n p) 0 :=
  (doublePoint_analytic.continuousAt.inv₀ (doublePoint_ne g d)).smul stanza_continuous.continuousAt

lemma differential_eq (T : LineCohomology.Line G n) (x : G.H.Mark)
    {z} (b : G.base.pt (G.H.loc x) = p) (v : G.H.loc x G.z = z) :
    T.differential x = ((G.eval p).eval z)⁻¹ • ((T.split.P x).val * stanza G n z) := by
  ext i j
  rw [LineCohomology.Line.differential, of_apply, Matrix.smul_apply, mul_apply]
  simp only [b,v,stanza,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true, smul_eq_mul]
  ring

lemma differential_dry (T : LineCohomology.Line G n) (g : G.Good) (d : Geometry.Edge p)
    (x : G.H.Mark) {z} (b : G.base.pt (G.H.loc x) = p) (v : G.H.loc x G.z = z)
    (nZ : z ≠ 0) :
    z • T.differential x = (z⁻¹ • (T.split.P x).val) * doubleFrame G n p z := by
  rw [differential_eq T x b v,doublePoint_eval g d,doubleFrame,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,pow_two,
    mul_inv,mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ nZ,one_mul]
