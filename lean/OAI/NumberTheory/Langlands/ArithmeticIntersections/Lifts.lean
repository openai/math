module

public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Reaches
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Jensen.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Lifting marked generators along a relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Filter

section

variable [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I}

namespace Arith.PlaceBridge.Sample

variable {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w} {e : w.Eval}

/-- The flue used to lift marked generators along the sample. -/
@[instance_reducible] def flue (s : br.Sample e) :
    Jensen.Flue s.V.f Sigma.fst (D := fun i => (R i).B)
      (fun j => j.2.system) e.system where
  Link A B := Bridge p (fun i => (A i).bdl) B.bdl
  Rel q x y := s.Reaches q x y

end Arith.PlaceBridge.Sample

namespace Marking

variable {A : I → Base} {B : Base}

local notation "K(" p ")" => Tilt p (Cp p)

/-- Along a place bridge, each target generator at this prime lifts to
source generators for every sample. -/
def LiftsPlace {d : Passage U (fun i => (A i).R) B.R} {p : Nat.Primes}
    (br : PlaceBridge d (fun i => (A i).prime p) (B.prime p))
    (a : ∀ i, Marking (A i)) (b : Marking B) : Prop :=
  ∀ ⦃e : (B.prime p).Eval⦄ (s : br.Sample e) ⦃S : Study K(p)⦄ ⦃V⦄, S.Domain V →
    s.flue.Lifts V (fun j => a j.1 p j.2 S V) (b p e S V)

abbrev LiftsAt (r : Base.Relay U A B)
    (a : ∀ i, Marking (A i)) (b : Marking B) (p : Nat.Primes) :=
  LiftsPlace (r.prime p) a b

/-- Lifting all marked generators. -/
def Lifts (r : Base.Relay U A B) (a : ∀ i, Marking (A i)) (b : Marking B) : Prop :=
  ∀ p, LiftsAt r a b p

variable {a a' : ∀ i, Marking (A i)} {b b' : Marking B}

namespace LiftsPlace

variable {d : Passage U (fun i => (A i).R) B.R} {p : Nat.Primes}
  {br : PlaceBridge d (fun i => (A i).prime p) (B.prime p)}

theorem sup (h : LiftsPlace br a b) (h' : LiftsPlace br a' b') :
    LiftsPlace br (a ⊔ a') (b ⊔ b') := by
  intro e s S V hv
  exact (h s hv).sup (h' s hv)

theorem mono (h : LiftsPlace br a b)
    (ha : ∀ᶠ i in U.f, a i p ≤ a' i p) (hb : b' p ≤ b p) :
    LiftsPlace br a' b' := by
  intro e s S V hv
  apply Jensen.Flue.Lifts.right _ (hb e S V)
  exact (h s hv).left ((s.proj.eventually ha).mono (fun j hj => hj j.2 S V))

end LiftsPlace

variable {r : Base.Relay U A B}

theorem Lifts.sup (h : Lifts r a b) (h' : Lifts r a' b') :
    Lifts r (a ⊔ a') (b ⊔ b') :=
  fun p => (h p).sup (h' p)

theorem Lifts.mono (h : Lifts r a b) (ha : ∀ᶠ i in U.f, a i ≤ a' i) (hb : b' ≤ b) :
    Lifts r a' b' :=
  fun p => (h p).mono (ha.mono fun _ hi => hi p) (hb p)

end Marking
end

namespace Marking

class TransportAPI : Prop where
  lift [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] {d : Passage U (fun i => (A i).R) B.R}
    {p : Nat.Primes} {br : PlaceBridge d (fun i => (A i).prime p) (B.prime p)}
    {a : ∀ i, Marking (A i)} {b : Marking B} :
    LiftsPlace br a b → (∀ᶠ i in U.f, (a i).JointAt p) → b.JointAt p

variable [LMS.RevalueAPI.{0}] [TransportAPI] {I : Type} {U : UFrame I}
  {A : I → Base} {B : Base} [∀ i, Full (A i).R] [Full B.R]
  {a : ∀ i, Marking (A i)} {b : Marking B}

theorem LiftsPlace.jointAt {d : Passage U (fun i => (A i).R) B.R} {p : Nat.Primes}
    {br : PlaceBridge d (fun i => (A i).prime p) (B.prime p)} (h : LiftsPlace br a b) :
    (∀ᶠ i in U.f, (a i).JointAt p) → b.JointAt p :=
  TransportAPI.lift h

theorem Lifts.joint {r : Base.Relay U A B} (h : Lifts r a b)
    (ha : ∀ᶠ i in U.f, (a i).Joint) : b.Joint :=
  fun p => (h p).jointAt (ha.mono fun _ hi => hi p)

end Marking

end OAI.NumberTheory.Langlands.ArithmeticIntersections
