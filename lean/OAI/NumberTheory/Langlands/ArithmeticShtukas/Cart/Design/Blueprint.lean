module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Anvil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Form

/-!
# Anvil blueprint syntax
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
open _root_.CategoryTheory LatticeModifications PIT Supply Probe
open scoped Ac

def coins (t : Print) : Set Tokens :=
  {A | A ⊆ t.tray.kit.tokens ∧ A.Plain}

variable (d : Design)

def Fits (t : Print) : Prop :=
  ∀ a j, (d.mold t a).word (d.shape a) j ∈ coins t

structure Almanac where
  diag (t : Print) : d.line → Diagram
  arrow (t) : {a b : d.line} → (a ⟶ b) → Sketch (coins t) (diag t a) (diag t b)

variable {d}

structure Almanac.Sound (s : d.Almanac) : Prop where
  obj {I : Type} {M : Machine I} (t) (x : ∀ i, Smith (M.R i)) (i) (a) :
    (s.diag (t i) a).obj (x i) = ((d.anvil t x).ruler.sheet a).box i
  map {I : Type} {M : Machine I} (t) (x : ∀ i, Smith (M.R i)) (i j) {a b} (f : a ⟶ b) :
    d.Fits (t i) →
    (x i).Paints (s.arrow (t i) f) (((d.anvil t x).ruler.reel.map f).val i j)

class AnvilLaw : Prop where
  sound (d : Design) : ∃ s : d.Almanac, s.Sound

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
