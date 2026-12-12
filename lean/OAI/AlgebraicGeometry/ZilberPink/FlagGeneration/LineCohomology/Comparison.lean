module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ResiduePairing

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Comparison

Primitive interpretation and invertible comparison.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ

lemma spark_top_der (a) {y t} (e : Branch (h.lens b).z y t) :
    HasDerivAt (fun s => topV (h.normalizedPrimitive b (y s) a))
      (L.note (h.lens b) (y t) a) t := by
  have d := topV.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((h.hot b a).warm e)
  exact d

lemma agrees_of (x : M.Fiber b → Sp)
    (k : ∀ u, baseV (x u) = 0)
    (q : ∀ (u v : M.Fiber b) (e : G.U.loc u = G.U.loc v), stepMat L.L e *ᵥ x u = x v) :
    (L.fiberVariation (h.lens b)).Agrees (fun u => topV (x u)) := by
  intro u v z
  have e : G.U.loc u = G.U.loc v := h.same rfl z
  have a := h.step_rise e (topV (x u))
  rw [rise_of (k u),q] at a
  rw [h.change_eq _ z]
  exact congrArg topV a

lemma exact_of_zero {a} (z : h.fiberPeriod b a = 0) (f) :
    (L.wave (h.lens b) a f).Exact := by
  refine ⟨fun u => topV (h.normalizedPrimitive b u a),
    h.agrees_of (fun u => h.normalizedPrimitive b u a) (fun u => (h.spark_base u a).trans z)
      (fun u v e => h.spark_step u v e a),
    fun e => h.spark_top_der a e⟩

def periodMatrix (b : B.U.Mark) : Matrix (G.Index n) (G.Index n) ℂ :=
  LinearMap.toMatrix' ((h.fiberPeriod b).comp (pack 0))

lemma lamp_mul (b) (x) : h.periodMatrix b *ᵥ x = h.fiberPeriod b (pack 0 x) :=
  LinearMap.toMatrix'_mulVec _ _

lemma lamp_unit (b) : IsUnit (h.periodMatrix b) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y e; apply sub_eq_zero.mp
  have z : h.fiberPeriod b (pack 0 (x-y)) = 0 := by
    rw [← h.lamp_mul, mulVec_sub,e,sub_self]
  exact ((h.reg (place B b)).cl_pack (x-y)).symm.trans
    (h.cl_zero (h.lens b) (place_off b) ((h.reg _).cycle_pack (x-y))
      (h.exact_of_zero z _))

def light (b : B.U.Mark) : GL (G.Index n) ℂ := (h.lamp_unit b).unit

lemma light_mul (b) (x) :
    (h.light b).val *ᵥ x = h.fiberPeriod b (pack 0 x) :=
  h.lamp_mul ..

lemma light_step (e : B.U.loc b = B.U.loc c) :
    h.light c = GeneralLinearGroup.map (algebraMap ℚ ℂ) (L.X.shift b c e) * h.light b := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Units.val_mul, ← mulVec_mulVec,light_mul,light_mul]
  exact (h.fiberPeriod_step e _).symm

lemma light_cl (b) {a} (p : Plus a) :
    (h.light b).val *ᵥ (L.page (place B b)).cl a = h.fiberPeriod b a := by
  rw [light_mul,h.fiberPeriod_cl _ p]

omit h in
lemma step_star {u v} (e : G.U.loc u = G.U.loc v) (x) :
    stepMat L.L e *ᵥ star x = star (stepMat L.L e *ᵥ x) := by
  have r : (stepMat L.L e)ᴴ = (stepMat L.L e)ᵀ := by ext; simp [stepMat]
  rw [Matrix.star_mulVec, r,vecMul_transpose]

lemma conjugate {a a'} (z : h.fiberPeriod b a = star (h.fiberPeriod b a')) (f f') :
    (L.wave (h.lens b) a f).Conjugate (L.wave (h.lens b) a' f') := by
  refine ⟨_,h.agrees_of (fun u => h.normalizedPrimitive b u a - star (h.normalizedPrimitive b u a')) ?_ ?_, ?_⟩
  · intro u
    change baseV (h.normalizedPrimitive b u a) - star (baseV (h.normalizedPrimitive b u a')) = 0
    rw [spark_base,spark_base,z,sub_self]
  · intro u v e
    rw [mulVec_sub,step_star,h.spark_step,h.spark_step]
  · intro y t e
    let S : (n → ℂ) →L[ℝ] (n → ℂ) :=
      (starL' ℝ).toContinuousLinearMap
    have d := ((h.spark_top_der a e).hasFDerivAt.restrictScalars ℝ).sub
      (S.hasFDerivAt.comp t ((h.spark_top_der a' e).hasFDerivAt.restrictScalars ℝ))
    exact ⟨d.differentiableAt, fun v => DFunLike.congr_fun d.fderiv v⟩
