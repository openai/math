module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Receiver
public import OAI.NumberTheory.Langlands.Stock.Tandem

/-!
# Invoices

An abstract invoice has one product row for each y-evaluation label,
with a shared left wire x. Real invoices certify earnings facts not
visible here. Additionally the invoice records a set of claims about
the readings of a second ("right") family A in coordinates on the
same right wire. Different y-evaluation labels do not have to be
coherent on the page.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}


/-- Page at left wire x. -/
structure Page (W : Stock K S) (x : K) (M : Type) where
  y : K
  z : K
  cash : M → W.arr (x ⊗ₒ y) z

/-- Abstract invoice. -/
structure Invoice (G : Sweep.Grid) (W : Stock K S) (x : K) (M A : Type) where
  page : Pixel G → Page W x M
  tag (u : Pixel G) (a : A) {Z : K} (r : W.arr (page u).y Z) : Prop
