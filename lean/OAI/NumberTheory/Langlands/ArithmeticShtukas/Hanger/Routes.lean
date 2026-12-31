module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Hook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Upgrade
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus

/-!
# Horizontal year traffic

Putting the route syntax to use. No assumptions on enabled levels
or angles are needed to *define* coil and hitch data. The width
routes land in a donor service and are determined by the very same
flight that occurs in the horizontal traffic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

/-- Weaving and flight. -/
def traffic : Traffic W.Rgov (W.G S s) s where
  weaveCoil V h := W.hall.coil (W.gdress S s) V (fun _ => W.glook S s)
    (fun j => Hall.wspec (W.lock S) (h j))
  flyCoil V h := W.hall.coil (W.gdress S s) V (fun _ => W.rlook)
    (fun j => (W.τ s).fspec (W.lock S) (h j))

variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

/-- Regular visit. -/
def rHitch : (W.Q d hd).RHitch W.Rgov :=
  W.hall.visit W.rdress (W.visa d) (W.visitEmb d hd)

/-- Generic probe. -/
def gHitch : (W.Q d hd).GHitch W.T.K (W.G S s) s :=
  W.hall.hitch (W.gdress S s) (W.visa d)
    (W.pspec S s (W.τ s) d hd)

/-- Enlarging the subtotal. -/
def upgrade (S S' : Finset Nat.Primes) (s : Stage g.d.N) (h : S ⊆ S') :
    Telemetry.Upgrade (W.G S s) (W.G S' s) where
  inc U := W.hall.shift (W.gdress S s) (.id U) (fun _ => W.glook S' s)
    (fun _ _ => (Hall.expand W.T s.Axis h).spec)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
