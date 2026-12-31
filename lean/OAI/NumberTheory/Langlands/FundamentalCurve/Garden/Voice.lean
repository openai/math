module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Choir
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Unison
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Song
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ED.Concentration

/-! # Closing recognition and concentration -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped ED.Standard

public theorem slope_concentration (d : Type) [Fintype d] : Unison d := by
  let := pencilExtension.{0}
  let := DeviationAPI.proof
  let := Concentration.proof
  exact in_unison

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {F : Parade P L G d}

variable {I : Type} {U : UFrame I}
variable {R₀ : Arith} {P₀ : PrimePlaces R₀} {m₀ : PrimeMotion P₀ G}
variable [R₀.NeutralTensor]
variable {p : Passage U (fun _ => R₀) R}
variable {X : Raise I m₀ false d}

public theorem recognize (b : Terrain l m s) (r : Spring p l m s X F) :
    Recognition l m s p X := by
  let := pencilExtension.{0}
  let := heightAPI
  exact choir b r

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
