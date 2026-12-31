module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitWiring
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthDrives
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Circuit interface

The memory and drive connections are designated in the layout in advance.
All the circuit equipment comes packaged within the bus or the senders;
the drive sockets are the only links between packages.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Price
open Fifth

def busRoot : Addr := Addr.child [] false
def senderRoot : Addr := Addr.child [] true

variable [Epoch]

/-- Memory socket (one per index; external price WBus but derated here
to wBus). A non-oscillator cut. -/
def memSock (i : FIndex) : Socket where
  id := Addr.slot [] (.inl i : FIndex ⊕ Spout)
  zone := .bus
  strong := false
  price := wBus
  thick := false
  cut := true

/-- Actuator drive socket (one per drive). Not marked as cut for the
depth/filter discipline, but treated as open in plant equations. -/
def driveSock (i : Spout) : Socket where
  id := Addr.slot [] (.inr i : FIndex ⊕ Spout)
  zone := .bus
  strong := false
  price := wBus
  thick := false
  cut := false

def memList : Multiset Socket := Finset.univ.val.map memSock
def driveList : ℋ (Multiset Socket) := drives.val.map driveSock

@[price_unfold] def packageDepth := Epoch.num 17000000 ^ 80

/-- Bus package: takes memory, gives memory and drives. -/
def BusPass (l : ℋ Layout) : Prop :=
  Build .bus busRoot memList (memList + driveList) packageDepth l ∧
    ∀ i : ℋ FIndex, Guard l (memSock i)

/-- Sender package (both senders): takes drives. -/
def SenderPass (l : ℋ Layout) : Prop :=
  Build (.send true) senderRoot driveList 0 packageDepth l

theorem memSock_injective : Function.Injective memSock :=
  fun _ _ h => Sum.inl.inj <| Addr.slot_injective [] <| congrArg Socket.id h

theorem driveSock_injective : Function.Injective driveSock :=
  fun _ _ h => Sum.inr.inj <| Addr.slot_injective [] <| congrArg Socket.id h

theorem memSock_ne_driveSock (i : FIndex) (j : Spout) : memSock i ≠ driveSock j :=
  fun h => Bool.noConfusion (congrArg Socket.cut h)

variable {s : Socket}

theorem mem_memList : s ∈ memList ↔ ∃ i, memSock i = s := by
  simp only [memList, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

theorem memList_mem (i : FIndex) : memSock i ∈ memList := mem_memList.mpr ⟨i, rfl⟩

variable [Cur]

theorem mem_driveList : s ∈ driveList ↔ ∃ i ∈ drives, driveSock i = s :=
  Multiset.mem_map

theorem driveList_mem {i : Spout} (hi : i ∈ drives) : driveSock i ∈ driveList :=
  mem_driveList.mpr ⟨i, hi, rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
