module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Piece
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Weft

/-!
# All eligible bites as test objects

Ready access to any law proved simultaneously on all test objects.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
open Studio
variable {R T : Type} [Ring R] [PartialOrder T]
  {G : Fabric R T}

/-- All eligible bites are usable as test objects. -/
structure Boarded (a : Dust G) (Use : Fabric R T → Prop) : Prop extends a.OK where
  raw : Use G
  bites {p q} : a.elig p → a.elig q → p ≤ q → Use (G.bite p q)

namespace Boarded
variable {a : Dust G} {Use} (b : a.Boarded Use)
include b

theorem good [AddCommGroup T] [IsOrderedAddMonoid T] {S : Set T} (h : ∀ G, Use G → G.Reg S) : a.Good S :=
  { b with reg := fun hp hq e => h _ (b.bites hp hq e) }

theorem piece_van [AddCommGroup T] {S : Set T} {d i} (h : ∀ G, Use G → (G.slot S d).Van i)
    {p} (hp : a.elig p) :
    ((G.piece p).slot S d).Van i :=
  (piece_slot_van ..).mpr (h _ (b.bites b.bot hp bot_le))

theorem bridge_use : Use a.bridge :=
  b.bites b.toOK.elig_axle (b.cloud _) (b.toOK.axle_le.trans b.toOK.nested)

theorem X_use : Use a.X :=
  b.bites (b.cloud _) (b.cloud _) b.toOK.nested

theorem rx_use : Use a.rx :=
  b.bites b.toOK.elig_axle (b.cloud _) b.toOK.axle_le

theorem noise_use (p) : Use (a.noise p) :=
  let h := b.toCollectiveOK.sup (b.cloud topCut) (b.toOK.elig_zone p)
  b.bites h b.root (b.le h)

theorem fog_use (r) : Use (a.fog r) :=
  b.bites (b.cloud r) b.root (b.toOK.b_le r)

theorem residue_use (p) : Use (a.residue p) :=
  b.bites (b.toOK.elig_zone p) b.root (b.le (b.toOK.elig_zone p))

end Boarded
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust
