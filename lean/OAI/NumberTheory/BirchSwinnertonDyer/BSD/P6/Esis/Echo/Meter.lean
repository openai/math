module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod

/-!
## Period on rational QP diagrams via smooth forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic


namespace Echo

variable (C : Dia (QP ℚ))

/-- Period on a rational diagram at the archimedean place. -/
@[instance_reducible]
def meter : (C.ev music).Hom ((C.pt here).B ℂ) :=
  (C.map venue).globPer

lemma meter_bijective : Function.Bijective (meter C) :=
  (C.map venue).globPer_bijective

lemma meter_linear : (meter C).Linear ℂ :=
  (C.map venue).globPer_linear

lemma meter_bar (x) :
    meter C (hush.ev C x) =
      (C.pt here).extB (starRingEnd ℂ) (meter C x) :=
  (C.map venue).globPer_bar x

lemma meter_of (X : QP ℚ) :
    meter (.of X) = (hall X).per := rfl

variable {C} {E : Dia (QP ℚ)} {k : ℤ}

lemma meter_natural (f : C.Hom E k) (x) :
    meter C (f.ev music x) = (f.pt here).B ℂ (meter E x) :=
  Dia.globPer_natural (f.map venue) x

lemma per_natural {X Y : QP ℚ} (f : (Dia.of X).Hom (.of Y) k)
    (x : (tones Y).H) :
    (hall X).per (f.ev music x) = (f.pt here).B ℂ ((hall Y).per x) :=
  meter_natural f x

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
