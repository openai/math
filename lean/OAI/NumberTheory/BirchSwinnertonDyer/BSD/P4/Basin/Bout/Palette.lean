module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Inscribe


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout
open _root_.CategoryTheory CategoryTheory

variable {B : Basin} {Y : Primary} {s : Soundings} {S : Finset Nat.Primes}
  (h : B.Bout Y s S) {m : Marking Y}
  (e : Entry S m.E) (u : Entry S .unit)

include e u

theorem canonical : h.Canonical m := by
  exact Rec.Scribe.canonical_paint h e u

/-- Any contact meeting the thresholds gives the same paint. -/
theorem paint_eq {t : B.Touch m} (hf : B.Flush s S t) :
    h.paint m = B.fleck t ≫ h.vert.qB 1 :=
  (h.canonical e u).eq t hf

theorem paint_d :
    h.paint m ≫ h.vert.d 1 = 0 :=
  (h.canonical e u).closed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout
