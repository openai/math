module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Views
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar

/-!
# Clock on board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

variable (t : Timbral m) (v : t.Valid) (a : Band (chart p))
variable (c : Cabin) (z : a.Ends c.J)
variable (w : Height) (b : ℝ) (X : (t.actor a c).op.N)

/-- Scalar matrix is ok at every point. This matrix is exactly `tick`
as an active arrow. -/
lemma tick_in_dye (r : ℝ) :
    (t.medium v a c r).ok ((t.actor a c).op.W.scalar b X) :=
  fun z => ((t.epProbe v a c z).scalar r b X).print

abbrev epClock : Mor (((epLens m c).A.W.aperture w).obj X)
    (((epLens m c).A.W.aperture w).obj X) :=
  letI := (epLens m c).qLinear
  ((epLens m c).A.scalar w b).app _

lemma seesD_tick :
    (t.boat v a c z).SeesD w (X := X) (Y := X)
      ((t.actor a c).op.W.scalar b X)
      (t.epClock a c w b X) :=
  ⟨t.tick_in_dye v a c b X _, spot_eq _ ((t.epProbe v a c z).scalar w b X)⟩

lemma seesA_tick :
    (t.boat v a c z).SeesA w (X := X) (Y := X)
      (fun i => m.A.op.W.scalar b ((t.boat v a c z).each X i))
      (t.epClock a c w b X) :=
  ⟨rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
open scoped Ac
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]

lemma load_scalar (s : Hold) [QLinear s.A.op.C] [QLinear s.B.op.C]
    (b : ℝ) (X : s.N) :
    s.load X X (fun i => (s.A.op.scalar s.w b).app (s.G (s.peek i X))) =
      (s.B.op.scalar s.w b).app (s.F X) := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold
