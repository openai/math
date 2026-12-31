module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
public import OAI.NumberTheory.Langlands.Resizes
public import OAI.NumberTheory.Langlands.Base.RelayPaths
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Scale

/-!
# Persistence of the physical systems

Transfer/resize of the whole physical
payload and compatibility of its Jensen tests, through a relay or
scale change. In each component assume installed physical data; the
tower embeddings need only agree eventually through each fixed
finite list of fields (`Base.Relay.Paths`).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith

class Theory : Prop where
  relay [HaveSun] {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [∀ i, (A i).Regular] [Full B.R] [B.Regular]
    {T : I → PlaceTower} {T' : PlaceTower}
    (r : Base.Relay U A B) (hr : r.Paths T T')
    (P : ∀ i, Portable (A i) (T i)) (hp : ∀ i, (P i).Correct) :
    ∃ Q : Portable B T', Q.Correct ∧ Nonempty (Portable.Transfer r P Q) ∧
      Marking.Lifts r (fun i => (P i).marking) Q.marking
  scale [HaveSun] {B : Base} [Full B.R] [B.Regular]
    (c : PosReal) [Full (B.scale c).R] {T : PlaceTower}
    (P : Portable B T) (hp : P.Correct) :
    ∃ Q : Portable (B.scale c) T, Q.Correct ∧ Nonempty (Portable.Resizes c P Q) ∧
      Marking.Resizes B c P.marking Q.marking

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
