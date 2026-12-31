module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Target
public import OAI.NumberTheory.Langlands.LocalWeil.ArchKernelMap
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
# An archimedean local model
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}

open Langlands.LocalWeil

variable (P) in
structure Chart where
  ρ : LocalWeil v.Comp →ₜ* P.D
  bij : Bijective ρ
  gal (x) : P.toGal (ρ x) = toGalois _ x
  time (x) : P.time (ρ x) = ntime _ x
  picard (x) : target P (ρ x) = classArith _ x

variable (X : Chart P)

def Chart.Formula [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] :=
  (archLaw v.Comp).map X.ρ = symmWave P

/-- Full compatibility, used for complex upper field. -/
def Along {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {w : InfinitePlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) (X : Chart P) (Y : Chart Q) : Prop :=
  ∀ x, b.map (Y.ρ x) = X.ρ (LocalWeil.map b.g b.continuous x)

/-- Calibration using all complex extensions. -/
def Chart.Calibrated : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {w : InfinitePlace E} {Q : Prolong K ι' w} (b : LocalArc P Q) (_ : absDegree w.Comp = 2) (Y : Chart Q),
      Along b X Y

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
