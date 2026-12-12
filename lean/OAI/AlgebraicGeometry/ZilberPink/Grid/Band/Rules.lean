module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Exchange
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Stack

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Band ValuedLattice


class BandRules (M : World) [Arith M] : Prop where
  band : ExternalKit M
  meter : RegisterKit M
  ribbon : ExchangeKit M

attribute [instance] BandRules.band BandRules.meter BandRules.ribbon

variable [M : World] [Arith M] [BandRules M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {i j : Ix} {J K : Band}

namespace RegisterModel.Rep
variable {b : RegisterModel ρ a t}

theorem stitch {x : ((K.wire i).prod (K.wire j)).Register a} {X} (h : b.Rep x X) :
    b.Rep (Band.stitch x) (push (K.merge i j) X) := by
  obtain ⟨e,m,p⟩ := stitch_eq x
  rw [p]
  exact h.play m

theorem pair {x : (K.wire i).Register a} {y : (K.wire j).Register a} {X Y}
    (h : b.Rep x X) (g : b.Rep y Y) : b.Rep (Band.stitch (x.pack y)) (ValuedLattice.pair X Y) :=
  (h.pack g).stitch

theorem crop {x : (J.wire i).Register a} {X} (h : b.Rep x X) (le : K ≤ J) :
    b.Rep (Band.crop K x) (restrict K X) := by
  obtain ⟨e,d,g,f,p⟩ := crop_eq le x
  rw [p]
  exact (h.right g).left f

end RegisterModel.Rep

end OAI.AlgebraicGeometry.ZilberPink.Grid
