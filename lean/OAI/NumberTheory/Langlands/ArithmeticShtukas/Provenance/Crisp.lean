module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Clarity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SafetyKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Routes

/-!
Motion clarity.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

public theorem crisp [Theme.GrowLaw] [StreetSafetyKit] (sun : w.Sunny) (p : Premiere w) :
    Crisp (rankVenue p) w.D (engine p) := by
  have lo := sun.law.toBasicLaw
  have hi := (sun.gen p.hS (loose g)).gUp
  have safe := StreetSafetyKit.safe sun p.hS
  exact {
    enters a b := (a.eq_inc lo hi).trans (b.eq_inc lo hi).symm
    return_path a b := safe.road (a.byRoad lo hi sun.plus) (b.byRoad lo hi sun.plus)
    travels a b := Travels.unique_of_traffic lo hi sun.plus
      (fun _ _ _ => safe.motion (g.fixes_start _)) a b
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
