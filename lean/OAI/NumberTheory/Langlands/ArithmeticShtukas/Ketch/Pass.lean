module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Peace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Dock.Balance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Entering

/-!
# Horizontal agreement of long trips in peace; thin trips give shares
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

namespace Ketch
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {E : Costumer L} {σ : Seal.Mode}
variable {G H : Hull g E}

def Cruise.Pass {x : G.Front U} {y : G.Front V} {b : U.Branch V}
    (c : Cruise x b y) : Prop :=
  ∀ ⦃p : Spark g⦄, p.Short → c.Cleared p

namespace Dock
variable [BareLaw] [TicketKit] [CableKit]
variable {B : Buoy G} {v : Voyage U V}
variable {f f' : B.Fee σ}

theorem read_eq
    {c : Dock (G.deck U) B v}
    {t t' : G.Lucre σ} {a : I → Multiplier}
    (hf : f.Pays) (hf' : f'.Pays)
    {s : Stage g.d.N} (w : G.bureau.GCharter s)
    (peace : f.Peace f')
    (h : c.Follows a t f) (h' : c.Follows a t' f')
    (hc : c.Pass)
    {p : Spark g} (hp : p.Short) {i : G.gov.Pad U} (hi : G.Active p i) :
    t.read a p i = t'.read a p i :=
  horizontal h h' hp
    (fun _ hj => peace.unary hf hf' w hp hj)
    hi (c.enters σ (hc hp) hi)

variable {x : G.Front U} (c : Dock x B v)
variable {J' : Type} {V' : UFrame J'} {b : U.Branch V'} {y : G.Front V'}
variable {t t' : H.Lucre σ} {a : J' → Multiplier}

theorem shares
    (d : Cruise x b y) (k : WestPath H y (.id V'))
    (h : c.Shadows (b := b) (d.helix.trans k) a t f)
    (h' : c.Shadows (b := b) (d.helix.trans k) a t' f')
    (hc : c.Pass) (hd : d.Pass)
    (hk : ∀ ⦃p : Spark g⦄, p.Short → Loops k σ p)
    (agree : t.Same t') :
    f.Shares f' (d := v.d) v.ν c.shift := by
  intro p hp i hi
  exact vertical h h' agree hp hi
    (c.enters σ (hc hp) hi)
    (d.reaches k (hd hp) (hk hp) hi)

end Dock
end Ketch

end OAI.NumberTheory.Langlands.ArithmeticShtukas
