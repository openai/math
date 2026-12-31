module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hoist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Helix.Trans
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail

/-!
# Hoisting sails

Composition criterion for a trajectory with passport, including
the step supplied by an air shift.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J} {R : Theme L}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}

variable {x : Deck E S U} {y : Deck E T V} {z : Deck E R W}
variable {b : U.Branch V} {b' : V.Branch W}
variable {F : Supply.Face} {σ : Seal.Mode}

abbrev Cruise.reload (c : Cruise x b y) (m : S.Records) (n : T.Records) :
    Cruise (x.reload m) b (y.reload n) :=
  ⟨c.tour⟩

variable [Serre.Available.{0}]

namespace Helix

theorem Hoist.trans {k : Helix x b y} {k' : Helix y b' z}
    {G : (x.venue σ F).C ⟶ (y.venue σ F).C} {G' : (y.venue σ F).C ⟶ (z.venue σ F).C}
    (h : k.Hoist σ F G) (h' : k'.Catch σ F G') :
    (k.trans k').Hoist σ F (G ≫ G') where
  floats := h.floats.trans h'.pulls
  passport := by
    have hh := h.passport.comp h'.passport
    rw [one_mul] at hh
    exact hh

end Helix

namespace Cruise

abbrev ferry (c : Cruise x b y) (σ : Seal.Mode) (F : Supply.Face) :
    (x.venue σ F).C ⟶ (y.venue σ F).C :=
  (bareDepot K σ).emit c.shift F x.recs y.recs

variable [BareLaw] [TicketKit]
variable {c : Cruise x b y}
variable {p : x.years.Buttons} {q : y.years.Buttons} {s : ℕ → ℕ}

theorem hoist (ho : c.Open) (h : c.shift.Air p q s F x.recs y.recs 1) :
    c.helix.Hoist σ F (c.ferry σ F) where
  floats := floats ho h.matches_calendar ((BareLaw.valid K σ).emits h)
  passport := (bareLaw K σ).air.passport h

theorem catching (ho : c.Open) (h : c.shift.Air p q s F x.recs y.recs 1) :
    c.helix.Catch σ F (c.ferry σ F) where
  pulls := pulls ho h.matches_calendar ((BareLaw.valid K σ).emits h) h.tailwind.shares
  passport := (bareLaw K σ).air.passport h

end Cruise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
