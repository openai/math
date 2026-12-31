module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Issue

/-! Unveiling the triple -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

namespace Estate

open SatakeEq

variable {w : Street g K L} {x : Estate w}
variable {V : Type} {e : PlacementData (ZF K g.ι) V} {r : V → Multiset ℂ}

theorem Plays.unveil [HasDonors g K] (h : x.Plays) (ok : x.Audible)
    (lifts : ∀ S, HasLifts e (fun v => g.Marked S x.galaxy.roots (r v))) :
    ∃ p : Premiere w, (p.triple x).Experiments motionWeight e r := by
  obtain ⟨S,hS,d,hd,loud⟩ := ok
  exact x.premiere_of_detect h.trials S hS (h.agrees hS _) (h.covered hS)
    (h.supplies hS) d hd loud (lifts S)

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
