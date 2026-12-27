module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Exit
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Pilot

/-!
# Betti column lifted

For an extension from a marking, record the singleton column
as an archimedean lift. The cycle condition on it is immediate
from the Ink test via the pilot Guide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P4.Basin
open Shore Soundings Strict Reflex

variable (B : Basin) {S : Finset Nat.Primes} (x : Guarded S)
  {p : Nat.Primes} (hp : p ∈ S)
  {Y : Primary} (y : Entry S Y)
  (m : Marking Y) (e : Entry S m.E)

include x hp e in
lemma whorl_d : B.whorl p m ≫ (B.bettiCX m.E p).d 0 1 = 0 := by
  exact (B.pilot_ink x hp m e).cycle

abbrev archLift :
    ArchLift (zone (B.enter x y) p).plumb (Torch B.toContext p) where
  extd := (zone (B.enter x e) p).plumb
  inc := (lantern B.R p S).scene.map
    ((B.enters x).map (X := ⟨Y,y⟩) (Y := ⟨m.E,e⟩) ⟨m.ι⟩)
  betti := B.whorl p m
  cycle := B.whorl_d x hp m e

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
