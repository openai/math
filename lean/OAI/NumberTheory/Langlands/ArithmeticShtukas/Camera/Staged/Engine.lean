module

public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Driven
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Issuance

/-!
# Last camera input, structural part

Camera requires no pricing data along a whole route. The last unit
is considered with its own edge and formation data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


/-- Technical price conditions. The conditions about `E.S` follow from
`Runs` with any δ. The conditions about colors are the obvious ones
from Finale (which wants enough indices for vertices anyway). -/
structure Staged (R : Receiver Y) (F : Film E P h) : Prop where
  lo : -(3/4) ≤ f
  hi : f ≤ -(7/32)
  exact_lens : TriCat.Exact (lens G X 0)
  bounded_lens : (X.P I).MapBounded X.Q (lens G X 0)
  exact_s : TriCat.Exact E.S
  bounded_s : (X.P I).MapBounded (Y.P I) E.S
  nonempty : Nonempty h.Index
  colors (σ) : (Y.P I).Display (Y.P I) (h.act σ)
  film_local : F.Local
  driven : Driven G R
