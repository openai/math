module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob

/-!
## Short names for smooth forms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ}

namespace Echo

abbrev venue := QP.toScene here ⋙ SceneCat.forget
abbrev music : Theory (QP ℚ) := Glob.pre venue
abbrev hush : music.Hom music := Glob.bar.pre venue

abbrev hall (Y : QP ℚ) := (Y.scene here).toStage
abbrev tones (Y : QP ℚ) := (hall Y).dR

abbrev row {Y : QP ℚ} (f : X ⟶ Y) : (tones Y).Hom (tones X) :=
  (hall X).dRPull (hall Y) (f.hol_pt here).smooth

abbrev ear {Y : QP ℚ} (f : X ⟶ Y) :=
  (hall X).pull (hall Y) (f.pt here)

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
