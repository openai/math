module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Graft.Point

/-!
# Commissioning the press

Inputs for positive lease width compatibility. At every width,
age and activation; between widths, shrinking carries the
positive joint kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle

variable (d : Spindle K S M)

abbrev xy := d.v.width + d.p.tag.width

abbrev pairX (h k : Win) : PairYears K S := ⟨(d.perch h).ex,fun i => d.x.lamp i k⟩

abbrev pairY (h k : Win) : PairYears K S := ⟨(d.perch h).ey,fun i => d.x.lamp i k⟩

abbrev widenX (h k : Win) : d.X h ⟶ d.X k :=
  (d.pairX h k).widen d.U .direct d.F d.m

abbrev widenY (h k : Win) : d.Y h ⟶ d.Y k :=
  (d.pairY h k).widen d.U .direct d.G d.m

abbrev Low (w : Win) := (d.price w).Icc (-1/4) (1/4)

variable [GeneralizedBooleanAlgebra M]

structure Seam (l : d.Stock) (bt : (d.x.years W₁).Buttons) (s : ℕ → ℕ) (j : Face)
    (wide : Qty → Prop) (fee : Qty → M → ℝ) : Prop where
  valid (w) : (d.perch w).ValidAt bt s
  graft : d.F.Graft d.G j
  white : d.F.White d.xy
  threshold (w : Win) :
    ∃ b : ℚ, ∀ y : Qty, d.G.White y → (∀ i ∈ d.G, b ≤ y i) →
      (l w).ly y ∧ wide (d.xy + y)
  good (w) : (d.recipe w).Good (d.m.station d.U j) wide fee
  cross {h k : Win} (e : h ≤ k) :
    Cross (d.x.regular d.U e) d.m j wide (d.recipe k) (d.recipe h)

structure Press (l : d.Stock) : Prop where
  ready : ∃ bt s j wide fee, d.Seam l bt s j wide fee
  axis : d.center ∈ d.G.cone.tube
  slim (w a) : d.Low w (d.sk w a)
  slender (w) : d.Low w (l w).target
  charge (w) : IsCharge (C := (d.Y w).triCat) (l w).yy
  transfer {h k : Win} (e : h ≤ k) (V : (d.Y h).Obj) :
    (l k).yy ((d.widenY h k).h.obj V) = ((h : ℝ) / k) * (l h).yy V

end Spindle

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
