module
public import OAI.NumberTheory.BSD.C12.Change.Mono.RaySlope

/-! # A cogenerator -/

public section
namespace OAI.NumberTheory.BSD.C12.Change.Triple

open RankCircuits.EC (Geo)
open AG
open scoped ComplexOrder

variable [stage.GradeAPI] [stage.PDDAPI]

theorem cogen [stage.SetupAPI] (E : Geo) (P : Triple) :
    LexMod.Cogen (fun n => widthTag E P.scope (P.ladder n)) :=
  LexMod.cogen_cofinal E _ _ P.ladder_valid (fun _ => P.ladder_cofinal)

variable [LexSiteAPI] [LexPSD]
variable {E : Geo} {A : AC} {P : Triple}
variable {T : BLex (widthChart E P.scope) A} {σ : ℝ}

theorem Split.ladder_good (h : P.Split T σ) (n : ℕ) :
    T.Good (P.ladder n) := by
  refine h.good ?_ (P.ladder_valid n) le_rfl
  positivity

theorem Split.ladder_add_good (h : P.Split T σ) (n : ℕ) :
    T.Good (P.ladder n + P.delta) := by
  rw [ladder, ray_step]
  refine h.good ?_ (P.ray_valid ..) le_rfl
  positivity

end OAI.NumberTheory.BSD.C12.Change.Triple
