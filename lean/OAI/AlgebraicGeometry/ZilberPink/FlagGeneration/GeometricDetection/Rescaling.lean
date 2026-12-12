module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Rescaling arc filtrations
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

namespace FormalTransport

omit [CharZero K] in
lemma deriv_re (a : K) (f : K⟦X⟧) :
    derivative (R := K) (rescale a f) = C a * rescale a (derivative (R := K) f) := by
  ext
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ']
  ring

variable (W V : FormalTransport K n)

lemma resize (a : K)
    (ho : V.ω = C a • W.ω.map (rescale a)) (hg : V.G = W.G.map (rescale a)) :
    W.M.map (rescale a) = V.M := by
  have p : W.P.map (rescale a) = V.P := by
    apply IVP.unique _ V.ode
    · rw [V.init,← W.init]
      ext i j
      simp only [Matrix.map_apply,← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
      simp
    · rw [ho, Matrix.mul_smul, ← Matrix.map_mul, ← W.ode]
      exact ext fun i j => deriv_re a (W.P i j)
  rw [M,M, Matrix.map_mul,p,← hg]

lemma resize_mem (a : Kˣ)
    (ho : V.ω = C (a : K) • W.ω.map (rescale (a : K))) (hg : V.G = W.G.map (rescale (a : K)))
    (he : V.e = W.e) (i : ℤ) (v : n → K⸨X⸩) :
    LaurentSeries.rescale a ∘ v ∈ V.F i ↔ v ∈ W.F i := by
  let t := (LaurentSeries.rescale a).toRingHom
  have f : W.F.vecScale t = V.F := by
    rw [F,F,ModuleFlag.scale_frame,← W.resize V a ho hg,he]
    congr 1
    rw [LaurentSeries.coe_algebraMap]
    exact ext fun _ _ => LaurentSeries.rescale_coe ..
  rw [← f]
  exact OAI.NumberTheory.Transcendence.Groups.vecMap_mem_vecSpan_iff t

lemma idle_P (h : W.ω = 0) : W.P = 1 := by
  apply IVP.unique W.ode
  · rw [h,mul_zero]
    ext i j : 1
    simp [one_apply,apply_ite (derivative (R := K))]
  · rw [W.init, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]

lemma idle (h : W.ω = 0) {g : Matrix n n K} (e : W.G = g.map C) :
    W.F = (framed g W.e).vecScale (algebraMap _ _) := by
  rw [F,M,idle_P _ h,one_mul,e,ModuleFlag.scale_frame]
  congr 1
  ext i j : 1
  exact (IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ (g i j)).symm
