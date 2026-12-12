module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsWidth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientFamily
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsTensorQuotient
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogTensorBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.GrowthBounds

/-!
# Uniform bounds for coefficient families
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

variable {D : MobiusBoundary P} (L : Coeff D.out.total.H n) (B : Bool → Coeff D.out.total.H (Fin 2))
  (K : SplitBundle P.A ι n) (R : Bool → SplitBundle P.A ι (Fin 2))

open Groups (FI)
open GrowthBounds

variable (a : ℕ)

def ix (n : Type) [DecidableEq n] [Fintype n] (a m : ℕ) : FI :=
  .of (TensorIndex n (m+a))

private lemma step (a : ℕ) : BoundExists fun t => ∀ m b,
    WithinBound ⟨m,b⟩ (m+a) t := by
  start_ticket
  intro m b
  exact (WithinBound.m (r := ⟨m,b⟩)).add .fixed

lemma dry : LatticeBounds (ix n a) (fun m => (wide L B K R (m+a)).K) := by
  unfold LatticeBounds
  start_ticket
  intro m
  have h := (step a).pay m .two
  change WithinBound _ (K.tensor (((R false).sym _).tensor ((R true).sym _).dual)) _
  exact WithinBound.fixed.logTensor ((h.logSym .fixed).logTensor (h.logSym .fixed).logDual)

namespace LatticeFactors
variable {L B K R} [Current] {V : Panel 2 S k} (w : LatticeFactors V D L B K R)
include w

lemma coefficientBounds : CoefficientBounds (ix n a) (fun m => (wide L B K R (m+a)).V) where
  card := by
    start_ticket
    intro m
    change WithinBound _ (Fintype.card (TensorIndex n (m+a))) _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    have h := ((step a).pay m .two).add (WithinBound.fixed (x := 1))
    exact WithinBound.fixed.mul (h.mul h)
  grade := by
    start_ticket
    intro m
    rw [w.wt_wide]
    apply WithinBound.pair .fixed
    apply WithinBound.pi
    intro y
    exact (WithinBound.fixed (x := L.grade)).ap y.1 |>.add
      ((((step a).pay m .two).binaryGrade (WithinBound.fixed (x := (B false).grade))).ap y.2.1 |>.add
        ((((step a).pay m .two).binaryGrade (WithinBound.fixed (x := (B true).grade))).ap y.2.2).neg)
  tariff x y e := by
    start_ticket
    intro m
    have h := (step a).pay m .two
    have h₀ := h.binaryGL (WithinBound.fixed (x := (B false).shift x y e))
    have h₁ := h.binaryGL (WithinBound.fixed (x := (B true).shift x y e))
    exact ((WithinBound.fixed (x := L.shift x y e)).glTens (h₀.glTens h₁.glDual)).val
  upper p g hg := by
    have h := pair_paid (w.good.moderate _ p.cont p.sa _ hg)
    have k (i) := pair_paid ((w.goodB i).moderate _ p.cont p.sa _ hg)
    start_ticket
    intro m x
    have c := (step a).pay m (budget g m x).scale
    have h₀ := c.binaryGL ((k false).pay m x)
    have h₁ := c.binaryGL ((k true).pay m x)
    exact (h.pay m x).glTens (h₀.glTens h₁.glDual)

lemma limitQuotients {S' : Hall} {V' : Panel 2 S' k} {j : Hom S' P.H}
    (H : Link D.edge L j V') (T : MatchedFactors D.edge (B false) (B true) j) :
    LimitQuotients D.edge (ix n a) (fun m => warp L B (m+a)) j V' := by
  have g := (w.gradeB false).trans (w.gradeB true).symm
  refine ⟨fun m => tensorVariationLink H T g (m+a), ?_, fun s t => ?_⟩
  · start_ticket
    intro m
    apply WithinBound.mat
    intro i y
    erw [tensorVariation_dR]
    exact (WithinBound.fixed.entry _ _).mul (WithinBound.ite _ .fixed .fixed)
  · start_ticket
    intro m
    apply WithinBound.mat
    intro i y
    erw [tensorVariation_beta]
    exact (WithinBound.fixed.entry _ _).mul ((((step a).pay m .two).binaryMat .fixed).entry _ _)

lemma coefficientData (floor : ∃ b, ∀ s, (V.fiber s).F b = ⊤) :
    ∃ u T, CoefficientData V D u T := by
  obtain ⟨b,hb⟩ := floor
  obtain ⟨a,ha,h⟩ := w.wide_extremeForm b hb
  refine ⟨ix n a, fun m => wide L B K R (m+a), ?_⟩
  refine {
    monic := w.mon
    sep := w.sep
    big m := w.card_wide (m+a) (by omega)
    good m := w.good_wide _
    wt m := w.wt_wide _
    done_ m := w.done_wide _
    shines m := w.span _
    worth := h
    afloat := ⟨w.coefficientBounds a, dry L B K R a⟩
    relay := ?_
  }
  intro r hr
  obtain ⟨d,hd,u⟩ := w.relay r hr
  refine ⟨d,hd,fun S' f i => ?_⟩
  obtain ⟨j,h,⟨H⟩,⟨T⟩⟩ := u S' f i
  exact ⟨j,h,w.limitQuotients a H T⟩
