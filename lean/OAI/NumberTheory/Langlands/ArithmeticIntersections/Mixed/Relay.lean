module

public import OAI.NumberTheory.Langlands.Base.RelayPaths
public import OAI.NumberTheory.Langlands.Base.Regular

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI

/-!
# Persistence along a relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

section

variable {I : Type} {U : UFrame I}

namespace Stream

variable {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}
  {X : ∀ i, (R i).Bundle} {Z : S.Bundle} {q : Nat.Primes}

/-- Pointwise passage in each window. -/
def along (br : PlaceBridge p v w) (b : Bridge p X Z)
    (Y : ∀ i, Stream q (v i) (X i)) :
    Stream q w Z where
  win y t := br.win b 0 t (fun i => (Y i).win y t)

end Stream

variable {A : I → Base} {B : Base}

namespace Flow

variable {s : ∀ i, Spindle (A i).R} {t : Spindle B.R}

/-- Persistence of data along a relay, using a thread to identify the
limiting spindle bundles. -/
def along (r : Base.Relay U A B) (k : Spindle.Thread r.p s t Set.univ)
    (d : ∀ i, Flow (A i) (s i)) : Flow B t where
  stream w q _ ι c :=
    if hw : 0 ≤ w then
      Stream.along (r.prime q) (k.bridge w hw) (fun i => (d i).stream w q ι c)
    else default

end Flow

namespace Palettes

variable [HaveCanSpec]

theorem ready (B : Base) [Full B.R] : Palettes.Ready B.pal Set.univ :=
  ⟨trivial, fun _ _ => HaveCanSpec.good _⟩

theorem reaches [∀ i, Full (A i).R] [Full B.R] (r : Base.Relay U A B) :
    Reaches r.p (fun i => (A i).pal) (fun _ => Set.univ) B.pal Set.univ where
  src _ := ready _
  also _ := ready _
  tgt := ready _
  fields _ := .of_forall fun _ => trivial
  place {F} _ v := ⟨r.place F (.finite v)⟩

end Palettes

namespace Spindle

variable [HaveCanSpec] [HubTransferAPI] [SpindleTransferAPI]
  [∀ i, Full (A i).R] [Full B.R] (r : Base.Relay U A B)
  {s : ∀ i, Spindle (A i).R}

omit [HubTransferAPI] in
theorem Valid.thread (hs : ∀ᶠ i in U.f, (s i).Valid (A i).pal Set.univ 1)
    {t} (k : Spindle.Thread r.p s t Set.univ) :
    t.Valid B.pal Set.univ 1 :=
  SpindleTransferAPI.persists (Palettes.reaches r) hs k

def relayThread (hs : ∀ᶠ i in U.f, (s i).Valid (A i).pal Set.univ 1) :
    Spindle.Thread r.p s (Spindle.lim r.p s) Set.univ :=
  (HubTransferAPI.transfer (Palettes.reaches r)).thread hs

end Spindle
end

namespace Flow

/-- Persistence of an all-fields flow under relay of arithmetic bases.

This transports contact and lifts markings. Joint legality may then be
transported together with any auxiliary markings by Marking.TransportAPI.
Spindle validity and thread construction APIs are separate above; in
particular this statement applies with the limiting spindle.
-/
class RelayAPI : Prop where
  persists [LMS.RevalueAPI.{0}]
    {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] [∀ i, (A i).Regular] [B.Regular]
    {s : ∀ i, Spindle (A i).R} {t : Spindle B.R}
    (r : Base.Relay U A B) (k : Spindle.Thread r.p s t Set.univ)
    {d : ∀ i, Flow (A i) (s i)} {T T'} : r.Paths T T' →
    (∀ i, (s i).Valid (A i).pal Set.univ 1) → (∀ i, (d i).Good (T i)) →
    (along r k d).Good T' ∧
    Marking.Lifts r (fun i => (d i).marking (T i)) ((along r k d).marking T')

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
