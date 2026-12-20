module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Pattern
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Glass
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Typed

/-!
# Assembly task

Construct symbolic carpet on grades using exact models.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G C02

variable {We : Type} {ν : We → ℝ}

/-- Setup on a stage: grading, exact window models, robust and trimmed. -/
structure Material (S : Stage ν) where
  grading : Grading S.F
  gen (A d) : Glass S.X A d
  loc (v A d) : Glass (S.Y v) A d
  robust : Robust S
  trimmed : S.Trimmed

lemma materialExists [Cell.ExactTheory] (S : Stage ν) (h : S.Refined) :
    Nonempty (Material S) :=
  ⟨(Grading.exists_grading _).some,
   fun A d => (has_glass h.windows.gen h.corner A d).some,
   fun v A d => (has_glass (h.windows.loc v) (h.corner_loc v) A d).some,
   h.robust, h.trimmed⟩

class Assembly : Prop where
  produce [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]
    {We : Type} {ν : We → ℝ}
    {S : Stage ν} (m : Material S) :
    ∃ (U : Studio) (P : Carpet U) (D : Drawing P ν), Pattern S D

theorem patternTheory [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]
    [Stage.GridTheory] [Assembly] : PatternTheory where
  produce S h := Assembly.produce (materialExists S h).some

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
