module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Award
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim

/-!
# Marked class at a sash

Low header shared by salary syntax (which also needs rating theory)
and the creator expression (which instead needs cyclic theory).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Config

open LatticeModifications Wall AG

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)

/-- Cycle class carried to the salary office: the marked group with
label weights for the one-slot roster. -/
abbrev HolderClass [BM (Space (l.roster Unit).k)] :=
  MarkCH (l.setting Unit).wtRep ((g.arcForm l).profile ()).word

lemma sash_word :
    (g.d.low ++ g.d.high).map (fun a => a.toStep g.n) =
      ((g.arcForm l).profile ()).word := by
  change _ = ((g.slot l).order false).map (g.slot l).step
  rw [slot_order, ← g.d.order_map_letter, List.map_map]
  exact List.map_congr_left fun i _ => (g.slot_step l i).symm

/-- No auxiliary powers at the arc stage. -/
lemma holder_no_aux : IsEmpty ((g.arcForm l).profile ()).Aux := by
  exact inferInstanceAs (IsEmpty (Fin 0))

lemma holder_dim :
    wordDim ((g.arcForm l).profile ()).word = g.clock.totalDim := by
  calc
    _ = ((g.arcForm l).profile ()).totalDim := by
      have := g.holder_no_aux l
      simp [wordDim_eq_sum, Profile.totalDim, Fintype.sum_sum_type]
    _ = (g.arcForm l).dim := by simp [Shape.dim]
    _ = g.clock.totalDim := by
      simpa using (g.arcRise l).dim (g.arcRise l).base

end Config

end OAI.NumberTheory.Langlands.ArithmeticShtukas
