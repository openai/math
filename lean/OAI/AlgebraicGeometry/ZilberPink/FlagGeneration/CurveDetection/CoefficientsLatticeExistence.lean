module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsShrinking
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryPullback

/-!
# Constructing lattices from puncture conditions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Tangent Coefficients LogLattice

variable {S : Hall}
  {k n : Type} [DecidableEq k] [Fintype k] [DecidableEq n] [Fintype n]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

variable [Current] {V : Panel 2 S k} {D : MobiusBoundary P}
  {L : Coeff D.out.total.H n} {B : Bool → Coeff D.out.total.H (Fin 2)}

private lemma gauge (W : TensorFactors V D L B) (M : GL n D.full.total.A)
    (h : ShiftGE L.grade L.grade 0 M.val) :
    TensorFactors V D (L.basisChange (GeneralLinearGroup.map D.letIn.ψ M)) B where
  mon := W.mon
  sep := W.sep
  inhabited := W.inhabited
  good := W.good.basisChange (h.map' _ (map_zero D.letIn.ψ))
  goodB := W.goodB
  wt := W.wt
  wtB := W.wtB
  gradeB := W.gradeB
  span := W.span
  relay g hg := by
    obtain ⟨d,hd,r⟩ := W.relay g hg
    refine ⟨d,hd,fun S' f u => ?_⟩
    obtain ⟨j,w,⟨H⟩,t⟩ := r S' f u
    obtain ⟨G⟩ := gauge_pulse D.coast j L M h
    exact ⟨j,w,⟨H.pre G⟩,t⟩

variable [Kit]

private lemma finish (W : TensorFactorTest V D L B)
    (k : Equipped D.out D.full L) :
    ∃ (L' : Coeff D.out.total.H n), ∃ K R, LatticeFactors V D L' B K R := by
  choose R δ s t d using fun i =>
    Kit.side D.out (B i) size (W.goodB i) (D.out_mon W.mon) W.sep (fun p _ => W.testB i p)
  obtain ⟨_,M,K,h,k⟩ := k
  exact ⟨_,K,R, gauge W.toTensorFactors M h, k, d, δ, s, t⟩

lemma TensorFactorTest.ready (W : TensorFactorTest V D L B) :
    ∃ (Q : Plain E ι) (C : MobiusBoundary Q) (L' : Coeff C.out.total.H n),
      ∃ B' K R, LatticeFactors V C L' B' K R := by
  have dvd : D.full.poly ∣ D.out.poly := by rw [D.poly]; exact dvd_mul_left _ _
  obtain ⟨Q,a,k⟩ := Kit.central D.out D.full L 0 W.good (D.out_mon W.mon) W.sep
    W.mon dvd D.coeff_zero (fun p _ => W.test p)
  obtain ⟨L',K,R,h⟩ := finish (W.shrink a)
    (k Q (show Q.Shrinks Q from fun _ h => h) (D.shrinkArrow a).out rfl)
  exact ⟨Q,_,L',_,K,R,h⟩
