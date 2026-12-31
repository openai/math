module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution

/-!
# External cuts for closing the loop

Cut inputs and replies, and conditions on them. `OK x p` is basic
regularity (cap index x, price p); `Paid x p` includes a stronger
high-frequency score.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Fifth

@[expose] section
variable [Epoch]

/-- Tapes for all memory/drive sockets in *external units* WBus,
indexed by usage epoch. For convenience, we have entries also for
nonexistent drives (spouts outside the reserve). -/
abbrev Cuts := Bus.Out → Fifth.Tape

namespace Cuts
open scoped Est

@[estimate c] def OK (x p : ℝ) (c : ℋ Cuts) : Prop :=
  ∀ o : ℋ Bus.Out, TapeOK x p (c o)

@[estimate c] def Paid (x p : ℝ) (c : ℋ Cuts) : Prop :=
  ∀ (o : ℋ Bus.Out) (i : ℋ ℤ), Score x p (c o i)

def Sync (τ : RefTime) (c d : ℋ Cuts) : Prop :=
  ∀ o : ℋ Bus.Out, τ.TSync (c o) (d o)

def Plots (f : ℋ (ℝ → Cuts)) : Prop :=
  ∀ o : ℋ Bus.Out, K.TPlots .arc (fun t => f t o)

def range (x p : ℝ) : Range Cuts :=
  ⟨OK x p, Sync, Plots⟩

def Similar (c d : ℋ Cuts) : Prop :=
  ∀ o : ℋ Bus.Out, K.TSimilar (c o) (d o)

def lowDrive [Cur] (c : Cuts) : LowDrive :=
  fun j i => dLow (c (.inr j) i)

end Cuts

abbrev Samples := ℤ → Probe → Bool → ℂ

/-- Control inputs from memory and given (arrival-indexed) sensor readings. -/
def controlIn [Cur] (c : Cuts) (Y : Samples) (i : ℤ) : Bus.In → ℂ
  | .inl j => busRead j (c (.inl j) i)
  | .inr (j, b) => Y i j b

/-- Idealized returns on a given set of readings. -/
def returnTpl [Cur] (R : Bus.Reply) (c : Cuts) (Y : Samples) : Cuts :=
  fun o i => busPack o (R (controlIn c Y) i o)

/-- Additional reply criterion (ignore nonexistent drives). -/
def Reserved (R : ℋ Bus.Reply) : Prop :=
  Ev (∀ f i j, j ∉ drives → R f i (.inr j) = 0)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
