module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Diadem.Wear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Border

/-! # Crossing the sample border under synchronized decks -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Clearance Stereo Supply Latitude Mountain Cuisine Emission VHS

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {G : GGov g K} {I J : Type} {U : UFrame I} {V : UFrame J}


namespace Dress

variable {N : J → Type} {Z : ∀ j, UFrame (N j)}
  (D : Dress G U)
  (π : (V.bind Z).Reindex U)

abbrev Polls := ∀ j, Poll G (Z j) (Tide.rowYears π D.x.years j)

abbrev row (Q : D.Polls π) (j : J) : Dress G (Z j) :=
  ⟨D.x.pull (π.piece j), Q j⟩

end Dress

namespace Diadem
variable {c : Diadem g} {D : Dress G U}
  {d : Deck U} {m : (G.script.theme I).Records}


variable {N : J → Type} {Z : ∀ j, UFrame (N j)}
  {π : (V.bind Z).Reindex U} {Q : D.Polls π}

theorem Wear.brow (w : c.Wear D)
    (s : D.poll.Splits c.b c.t π Q) (rows : ∀ j, c.Wear (D.row π Q j))
    (here : Here c.b G d m)
    (parts : ∀ j, ∃ e : Deck (Z j),
      d.Sync (π.piece j) e ∧ Here c.b G e (fun k => m (π.piece j k)))
    (ci : V.CI) (bij : Function.Bijective π) :
    Cache.Reef.Border π (c.shell D m).h D.p (sequence g) c.sigma (c.recipe D m)
      (fun j => c.recipe (D.row π Q j) (fun k => m (π.piece j k))) c.Ω := by
  refine ⟨ci, bij, (w.placed here).listed, .of_forall fun j => ?_, ?_,
    _, fun _ => VHS.fee c.b c.i c.a, w.price here, .of_forall fun j => ?_,
    fun _ _ h => fee_lim c.b c.i c.a h.2.2 c.Ω⟩
  · obtain ⟨_, _, h⟩ := parts j
    exact ((rows j).placed h).listed
  · intro _ _ _ _ _ _ h
    exact s here ci bij parts _ w.cut.aperture ⟨h.1, h.2.1⟩
  · obtain ⟨_, _, h⟩ := parts j
    exact (rows j).price h

end Diadem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
