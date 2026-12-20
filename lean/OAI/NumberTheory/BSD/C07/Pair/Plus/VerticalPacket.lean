module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Slot
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Shows
public import OAI.NumberTheory.BSD.Central.Point.Good

/-!
# Vertical packets as cuts

For each axis, each label and depth, define the generic packet cut
(primal, i.e. vanishing). `VerticalPacketAPI`:

* evaluates to the original packet at all fitted diagonals;
* is good and specializes cleanly when depth does not exceed width;
* same for the rectangle on two different axes (primal join), assuming
  both widths large enough.

As for coupled cuts, the strategy uses pencil reflection, then
separate affinity of lengths on the relevant diagonal region.
-/

public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Marks

variable {pkt : PacketSys S G κ}
variable (M : Marks pkt E cv) (B : Box) (w : ℝ) (v : View κ Y)

@[expose] def ReadsPacket (i : κ) (g : Dyad) (d : ℝ) (X : (M.slot B w v).gen.Cut) : Prop :=
  ∀ a, v.Fit a →
    (M.slotMap B w v a).fiber.dmap (pkt.Y (Herm.diag a) B w (.axis i) g d) =
      toDual (X.eval (v.wt a))

def packet (i : κ) (g : Dyad) (d : ℝ) : (M.slot B w v).gen.Cut :=
  letI : Nonempty (M.slot B w v).gen.Cut := ⟨⊤⟩
  Classical.epsilon (M.ReadsPacket B w v i g d)

theorem packet_spec {i g d} (h : ∃ X, M.ReadsPacket B w v i g d X) :
    M.ReadsPacket B w v i g d (M.packet B w v i g d) :=
  Classical.epsilon_spec h

abbrev SlotDisplay (a : κ → ℚ) :=
  (M.slot B w v).Shows (fun P => P.Good (S.goodEnv G).place) (M.slotMap B w v a)

structure PacketLaw : Prop where
  reads (i g d) :
    M.ReadsPacket B w v i g d (M.packet B w v i g d)
  single {a} (ha : v.Fit a) (i g) {d} (hd : d ≤ (a i : ℝ)) :
    M.SlotDisplay B w v a (M.packet B w v i g d)
      (pkt.Y (Herm.diag a) B w (.axis i) g d)
  double {a} (ha : v.Fit a) {i j : κ} (hne : i ≠ j) (g g') {d d'}
    (hd : d ≤ (a i : ℝ)) (hd' : d' ≤ (a j : ℝ)) :
    M.SlotDisplay B w v a (M.packet B w v i g d ⊔ M.packet B w v j g' d')
      (pkt.Y (Herm.diag a) B w (.axis i) g d ⊓ pkt.Y (Herm.diag a) B w (.axis j) g' d')

end Marks

class VerticalPacketAPI : Prop where
  packetLaw {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ] {Y : Scope}
    {pkt : PacketSys S G κ} {M : Marks pkt E cv} (h : M.Valid)
    {m d} (hp : pkt.Base m d) {v : View κ Y} (hv : v.Valid cv)
    (B : Box) (w : ℝ) :
    M.PacketLaw B w v

alias Marks.Valid.packetLaw := VerticalPacketAPI.packetLaw

namespace Coupled

abbrev yPacket (i : κ) (g : Dyad) (d : ℝ) : C.V.gen.Cut :=
  C.marks.packet C.B C.w C.view i g d

variable [VerticalPacketAPI] {C}

theorem Valid.yPacketLaw (h : C.Valid) :
    C.marks.PacketLaw C.B C.w C.view := by
  obtain ⟨_,_,_,hp⟩ := h.packet
  exact h.marker.packetLaw hp.toBase h.view ..

end Coupled
end OAI.NumberTheory.BSD.C07
