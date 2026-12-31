module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares.Load

/-! Minimal access to assembly for the literal-kernel comparison.
Supplied by the cabin/cargo Word-facing kit at activation. -/

@[expose] public section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
noncomputable section
open scoped Ac
open LatticeModifications Place Display Yard Cloud Dust

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}

open Filter
open scoped _root_.Topology

structure Tug (m : Actual B p) : Prop where
  packs (c w) : Packs m c w
  pull (c : Cabin) (w : Height) {X Y : B.N.op} (f : Mor X Y) (q) :
    (((loftArmor m c).socket w).eye.eval.map ((loftWire m c).map f)).pull (load m c w (spool m c Y) q) =
        load m c w (spool m c X)
          (fun j => ((m.armor.socket w).eye.eval.map (m.wire.map f)).pull (q j))
  gaps (c : Cabin) (w : Height) (X : static m c) (q r : ∀ j, Sb (localSpot m c w X j)) :
    Tendsto (fun j => gap (q j) (r j)) c.V.f
      (𝓝 (gap (load m c w X q) (load m c w X r)))

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flares
