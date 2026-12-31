module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Ramp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Visit
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-! # Unit sparse crops are dense -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {P : Playbill M D ι} {L : Lab ι} {n : ℕ}
    [CanvasLaw] [CastLaw]

lemma Cut.Seats.dense {c : Cut P.grove} (s : c.Seats)
    (h : P.Production L n) (b : P.grove.hedge.Basic)
    (m : Seal.Mode) : (P.scene L).Dense m (c.widen P) :=
  Scene.dense_of_pad h.valid.ready (h.valid.tiny m)
    (padded s b h.grown (h.quiet m) (h.plants m))

namespace Lobby

abbrev cut (X : Lobby M D ι) : Cut X.full.grove :=
  ⟨Sparse X.hedge, (useSparse X.hedge).obj⟩

variable {X : Lobby M D ι}

omit [AddCommGroup D] [CanvasLaw] [CastLaw] in
lemma seats (X : Lobby M D ι) : X.cut.Seats :=
  fun x => ⟨⟨x.val.ag,x.property.ready.root⟩,rfl⟩

lemma dense (h : X.full.Production L n) (b : X.hedge.Basic) :
    X.SparseDense L :=
  X.seats.dense h b .direct

end Lobby
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
