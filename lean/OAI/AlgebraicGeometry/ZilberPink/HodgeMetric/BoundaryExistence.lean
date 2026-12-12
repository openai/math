module

import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LimitFlag
import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# BoundaryVariation existence
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

namespace UntwistedFrame

variable (s : UntwistedFrame b V) (hv : V.Good)

include hv

private lemma step (x y e) :
    let A := ((b.funnel.pull V.toArithmeticSystem).shift x y e).val.map (algebraMap ℚ ℂ)
    Commute A s.nc ∧ (s.F y 0).val = A * (s.F x 0).val := by
  intro A
  have t : Commute A (tc b V) :=
    ((b.shift_commutes V.toArithmeticSystem e).map (Units.coeHom _)).map (algebraMap ℚ ℂ).mapMatrix
  have ne : s.nc = logarithm (tc b V) := by
    simpa using eq_smul_logarithm zero_lt_one s.nil_nc (T := tc b V) (by rw [pow_one]; exact s.expN)
  have n : Commute A s.nc := by
    rw [ne]
    obtain ⟨r,h⟩ := hv.vertical b x
    exact logarithm_intertwine h.quasiUnipotent h.quasiUnipotent t
  have p z : ‖(0:ℂ)‖ < 2*b.rad z := by rw [norm_zero]; have := b.pos z; positivity
  have c z : ContinuousAt (fun w => (s.F z w).val) 0 := (s.hol _ _ (p z)).continuousAt
  refine ⟨n,at_zero_q (show 0 < 2*b.rad x by simpa using p x) (c y) (continuousAt_const.mul (c x)) (fun τ h => ?_)⟩
  change (s.F y _).val = A * (s.F x _).val
  rw [s.minus (b.nearby_ok e h), s.minus h, hv.P_eq _ _ (b.nearby_eq e h), b.nearby_shift _ e h]
  open scoped Matrix.Norms.Operator in
    have a : Commute A (wave s.nc (-τ)) := (n.smul_right _).exp_right
  rw [← mul_assoc A,a.eq,mul_assoc]
  rfl

end UntwistedFrame

public theorem PeriodVariation.Good.exists_boundaryVariation (hv : V.Good) (b : NearbyMark B) : Nonempty (BoundaryVariation b V) := by
  obtain ⟨s⟩ := hv.spiral b
  choose M F W using fun y => (s.boundary hv y).2
  refine ⟨{
    N := s.N
    nil := s.nil
    exp := s.map.symm ▸ s.expN
    fiber := M
    P := fun y => s.F y 0
    untwist := s.F
    raw y τ h := by rw [s.map]; exact s.raw _ _ h
    zero _ := rfl
    cont := s.cont hv
    analytic := s.hol
    W y m := by rw [W,s.map]
    F := F
    lowers y := by rw [F,s.map]; exact (s.boundary hv y).1
    residue y := by rw [s.map]; exact s.res y
    fits := s.fits hv
    P_eq x y e := Units.ext (s.step hv x y e).2
    morph := ?_
  }⟩
  intro x y e
  refine ⟨(by intro σ h; ext; exact h _),fun j => ?_,fun j => ?_⟩
  · rw [W,W]
    rintro _ ⟨v,hv',rfl⟩
    exact mw_commute (s.step hv x y e).1 hv'
  · rw [F,F,UntwistedFrame.limitFlag,UntwistedFrame.limitFlag,(s.step hv x y e).2,FlagInterpolation.push_mul,← e]
    exact le_rfl

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
