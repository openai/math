module
public import OAI.NumberTheory.BSD.C04.Packet.ULink
public import OAI.NumberTheory.BSD.Central.Arith.Transport

/-!
# Ultralimit closure of packet systems, before trimming

Assumes a transport inducing one on RF. Allows varying arithmetic
systems if these hypotheses are known. Both multiplier and bound fixed.
-/

public section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC Filter

namespace OAI.NumberTheory.BSD.PacketSys

class ULAPI : Prop where
  valid [RFClosed] {ι : Type} [Finite ι] {J : Type} {u : Ultrafilter J}
    {S : J → ArithSys} {T : ArithSys} {E : Geo}
    {P : AC.Transport u (fun j => (S j).A) T.A}
    {h : P.RFProps (fun j => (S j).goodEnv E) (T.goodEnv E)}
    {X : ∀ j, PacketSys (S j) E ι} {x : PacketSys T E ι}
    {m : PktMode} {c K : ℝ}
    (l : ULink h X x) (e : ArithSys.TransportData S T P)
    (hx : ∀ᶠ j in u, (X j).Valid m c K) :
    x.Valid m c K

namespace ULink
export ULAPI (valid)
end ULink

end OAI.NumberTheory.BSD.PacketSys
