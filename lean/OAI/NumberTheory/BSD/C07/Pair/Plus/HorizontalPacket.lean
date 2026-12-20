module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Shows
public import OAI.NumberTheory.BSD.Central.Point.Good

/-!
# Horizontal packets as cuts

`HorizontalPacketAPI`, needed in a coupled configuration. Same
strategy as `VerticalPacketAPI`, now with literal horizontal packets.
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

namespace Coupled

@[expose] def ReadsZPacket (j : η) (g : Dyad) (d : ℝ) (X : C.H.gen.Cut) : Prop :=
  ∀ c, (∀ j, 0 < c j) →
    (C.zMap c).fiber.dmap (horizPkt S.coord G c j g d) =
      toDual (X.eval (C.zwidth c))

def zPacket (j : η) (g : Dyad) (d : ℝ) : C.H.gen.Cut :=
  letI : Nonempty C.H.gen.Cut := ⟨⊤⟩
  Classical.epsilon (C.ReadsZPacket j g d)

theorem zPacket_spec {j g d} (h : ∃ X, C.ReadsZPacket j g d X) :
    C.ReadsZPacket j g d (C.zPacket j g d) :=
  Classical.epsilon_spec h

abbrev ZDisplay (c : η → ℚ) :=
  C.H.Shows (fun P => P.Good (S.goodEnv G).place) (C.zMap c)

structure ZPacketLaw : Prop where
  reads (j g d) :
    C.ReadsZPacket j g d (C.zPacket j g d)
  single {c : η → ℚ} (hc : ∀ j, 0 < c j) (j g) {d} (hd : d ≤ (c j : ℝ)) :
    C.ZDisplay c (C.zPacket j g d)
      (horizPkt S.coord G c j g d)
  double {c : η → ℚ} (hc : ∀ j, 0 < c j) {i j : η} (hne : i ≠ j) (g g') {d d'}
    (hd : d ≤ (c i : ℝ)) (hd' : d' ≤ (c j : ℝ)) :
    C.ZDisplay c (C.zPacket i g d ⊔ C.zPacket j g' d')
      (horizPkt S.coord G c i g d ⊓ horizPkt S.coord G c j g' d')

end Coupled

class HorizontalPacketAPI : Prop where
  zPacketLaw {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) :
    C.ZPacketLaw

alias Coupled.Valid.zPacketLaw := HorizontalPacketAPI.zPacketLaw

end OAI.NumberTheory.BSD.C07
