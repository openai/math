module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Glyph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair

/-! # Coefficients on paired sections -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Basin
open Rec Shore

variable (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

lemma laneCoeff_pays (n t a) : (B.laneCoeff f n).Pays t a t a :=
  (B.fits_hubCoeff D₀ f n).pays_zero ..

def axialLane (n t a) :
    (fog B.R).obj ((B.lane Y n).Γ t a) ⟶ (fog B.R).obj ((B.lane Z n).Γ t a) :=
  (fog B.R).map (B.laneCoeff_pays f n t a).sectionMap

def axialDia (t p i) :
    (waves (B.lane Y) t p).term i ⟶ (waves (B.lane Z) t p).term i :=
  (waves (B.lane Y) t p).dia (waves (B.lane Z) t p)
    (fun n => B.axialLane f n t (p n)) i

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
