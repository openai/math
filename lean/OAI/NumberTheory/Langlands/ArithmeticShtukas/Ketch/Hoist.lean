module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Load

/-!
# Certificates with a rate-one passport along a helix
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J}
variable {U : UFrame I} {V : UFrame J}

variable {x : Deck E S U} {y : Deck E T V}
variable {b : U.Branch V}

abbrev Deck.reload (x : Deck E S U) (m : S.Records) : Deck E S U :=
  ⟨x.actor, x.view, m⟩

abbrev Helix.reload (k : Helix x b y) (m : S.Records) (n : T.Records) :
    Helix (x.reload m) b (y.reload n) :=
  ⟨k.twist⟩

variable [Serre.Available.{0}]

namespace Helix

structure Hoist (k : Helix x b y) (σ : Seal.Mode) (F : Supply.Face)
    (G : (x.venue σ F).C ⟶ (y.venue σ F).C) : Prop where
  floats : k.Floats σ F G
  passport : (x.venue σ F).Passport (y.venue σ F) (.id _) 1 G

structure Catch (k : Helix x b y) (σ : Seal.Mode) (F : Supply.Face)
    (G : (x.venue σ F).C ⟶ (y.venue σ F).C) : Prop where
  pulls : k.Pulls σ F G
  passport : (x.venue σ F).Passport (y.venue σ F) (.id _) 1 G

end Helix

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
