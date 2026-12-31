module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Socket

/-!
# Calendar plug of an airborne shift

Given annual license (“air”), the projector comparison sails test
is defined.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Emission Supply Cuisine.Tide

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
  {k : Shift x b y} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {f : Face} {m : S.Records} {n : T.Records} {r : ℝ}

lemma air_match (h : k.Air p q s f m n r) :
    k.calendar.Match m n := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  exact h.ignited.stable.accepts h.links a.sound b.sound

lemma air_plug (h : k.Air p q s f m n r) :
    (k.calendar.harbor f m n).Plugged := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  exact Projector.plugged_of_even _ (air_match h).accepts
    (fun i => (a.lamp i).scale) (fun j => (b.lamp j).scale)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
