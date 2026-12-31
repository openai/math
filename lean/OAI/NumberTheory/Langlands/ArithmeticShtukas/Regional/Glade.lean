module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass

/-!
# Generic-room campaign at a straight exposure

We use campaigns with no pre-motion here. They commission a
donor in the same way as regular rooms, but now settled only on
the exposure branch (later campaign years). We're interested
here in frozen colors carried to the exposure literally by pullback
from the seat. It is important
that yearwise the hubs in the commissioned pair have coincident hue.
Convergence of the palette does **not** by itself
imply yearwise equality, so we ask for this explicitly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

section
variable (g K)

structure Glade where
  d : Donor K
  D : Domain g.clock
  card : TariffCard
  hi : ℝ

end

namespace Glade

variable (a : Glade g K)

def Primary : Prop := a.hi = a.card.g

structure Hot (Pr : Price g K) (S : Finset Nat.Primes) (r : Stage g.d.N)
    (U : UFrame I)
    (x : Ramp g.clock I) (s : Sign) (fc : Col → g.clock.Color) : Prop where
  eligible : (Excursion.straight g r I a.d).Eligible S U x
  paints : ∀ z ∈ x.shape, Tendsto (x.col z) U.f (𝓝 (fc z))
  hubs : ∀ᶠ j in U.f, x.colors j s.left = x.colors j s.right
  rational : g.clock.RatLen (fc s.left)
  pair : s.pair.Good
  subset : s.pair.face ⊆ x.shape
  strict : a.D.Strict a.d.p g.d.order
  mild : Mild a.D s.pair.face fc
  ordered : Ordered a.D a.card
  cost : Pr a.d a.D ≤ a.hi
  lo : (a.card.g : ℝ) ≤ a.hi

structure Red (U : UFrame I) (x : Ramp g.clock I) (s : Sign) (fc : Col → g.clock.Color)
    (X : s.pair.fx → ℚ) (Y : s.pair.fy → ℚ) : Prop where
  copies : ∃ e : s.pair.fx ≃ s.pair.fy, (∀ z, X z = Y (e z)) ∧
    ∀ᶠ j in U.f, ∀ z : s.pair.fx, x.colors j z = x.colors j (e z)
  left : Lush a.D s.pair.fx fc X
  right : Lush a.D s.pair.fy fc Y

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
