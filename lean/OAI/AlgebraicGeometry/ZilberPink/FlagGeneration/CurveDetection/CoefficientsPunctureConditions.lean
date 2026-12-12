module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BettiLifting
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCentralPunctures
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCentralQuotient
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsBoundaryAgreement
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsAuxiliaryPunctures
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsVerticalSpan

/-!
# Puncture conditions from a degeneration
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Tangent Coefficients

variable [CocycleExtension] [Current] {S : Hall} {k : Type} [DecidableEq k] [Fintype k]
  {V : Panel 2 S k}

private lemma test
    {ι : Type} [Finite ι] {Y : BoundaryPair S.E ι}
    {P : Plain S.E (Option (J ι))} {b c : ℚ} {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}
    {A : EvaluationMaps D H} {n : Type} [DecidableEq n] [Fintype n] {N : ℕ}
    (C : CoefficientFactors A n N) (h : DegenerationData V Y C.home) :
    TensorFactorTest V D C.center C.side where
  mon := A.map.mon
  sep := A.map.sep
  inhabited := ⟨h.inhabited.some, ⟨0,Nat.zero_lt_of_lt C.large⟩⟩
  good := C.center_good
  goodB := C.side_good
  wt := C.center_wt
  wtB := C.side_wt
  gradeB := C.side_grade
  span := C.shining
  relay g hg := by
    obtain ⟨p,hp,s⟩ := section_open A.bay
      (fun _ _ h => Option.some.inj (Option.some.inj (Option.some.inj h))) A.bay_X hg
    obtain ⟨d,hd,r⟩ := h.link p hp
    refine ⟨d,hd,fun S' f u => ?_⟩
    obtain ⟨j,w,⟨L⟩⟩ := r S' f u
    obtain ⟨_,rfl,y⟩ := s S' j w
    exact ⟨_,y,C.center_link _ _ L,C.twins _⟩
  test := C.center_test
  testB := C.side_test

lemma tested (hc : CleanExistence) (ha : LegendreExistence) (v : Anchor V) :
    ∃ (ι : Type) (_ : Finite ι) (P : Plain S.E ι) (D : MobiusBoundary P)
      (n : Type) (_ : DecidableEq n) (_ : Fintype n) (L : Coeff D.out.total.H n), ∃ B,
      TensorFactorTest V D L B := by
  obtain ⟨ι,_,Y,n,_,_,T,h⟩ := v.exists_data
  let m := Fintype.card n + 3
  have w : m < 2^m := Nat.lt_two_pow_self
  obtain ⟨c,b,X,s⟩ := hc S.E (2^m) (by omega) (even_iff_two_dvd.mpr (dvd_pow_self _ (by omega)))
  obtain ⟨P,D,H,⟨A⟩⟩ := evaluationMaps_exists Y s.b_ne s.c_ne s.ne
  obtain ⟨U,u⟩ := ha S.E
  let C : CoefficientFactors A n (2^m) :=
    ⟨T,X,U,h.good,h.gentle,h.rich,h.wt,s,u,by omega,⟨_,rfl⟩⟩
  exact ⟨_,inferInstance,P,D,_,_,_,_,_,test C h⟩
