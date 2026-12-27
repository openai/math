module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiExit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat
namespace Tray

variable {C : Context} {W : WX C} {x y z : W.Tray} {p : Nat.Primes}

abbrev Tip (x y : W.Tray) (p : Nat.Primes) :=
  ∀ i n, x.probeSlot (probe% W p i n) ⟶ y.probeSlot (probe% W p i n)


namespace Solid
variable (hx : x.Solid) (hy : y.Solid)

def Consistent (g : Tip x y p) : Prop :=
  ∀ (i) {m n} (h : m ≤ n),
    (hx.redSlot (probe% W p i n) h).NatRel (hy.redSlot _ h) (g i n) (g i m)

def TraceFi (f : x.slotFi p ⟶ y.slotFi p) (g : Tip x y p) : Prop :=
  ∀ i n, (hx.testFi p i n).NatRel (hy.testFi p i n) f (g i n)

def TraceF (f : x.slotF p ⟶ y.slotF p) (g : Tip x y p) : Prop :=
  ∃ a, (x.exitFi p).NatRel (y.exitFi p) a f ∧ hx.TraceFi hy a g

end Solid
end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
