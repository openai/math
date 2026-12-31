module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SliceActor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridPlays

/-!
# Actor formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]
  {g : Grid C P}

lemma Actor.Plays.image {a : g.Actor} {p q} {f : Mor (g.obj p) (g.obj q)}
    (h : a.Plays f) (s : Sb (g.obj p)) :
    a.image (g.send s) = g.send (f.push s) := by
  rw [h.sends.image_send, h.mor]

lemma Actor.inj_rank [Measured C] {a : g.Actor}
    (h : ∀ p, (a.image (g.piece p)).rank = (g.piece p).rank) :
    Function.Injective a := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨p, hp⟩ := g.exists_incl x
  exact (a.rank_image_eq_iff _).mp (h p) hp hx

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
