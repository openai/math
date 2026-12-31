module

public import OAI.NumberTheory.Langlands.BlochKato.ShellCaps
public import OAI.NumberTheory.Langlands.BlochKato.Ink
public import OAI.NumberTheory.Langlands.BlochKato.Script.Product
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs

/-!
# Pulse assembly laws

Descent-to-endgame interface for Surface Engines. Slot convention
horizontal moment `Age.H`, vertical `Age.V`; orientation false horizontal.
Prices ("pay") equal replica Euler characteristics of the twisted acts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {L : Type} [Fintype L]

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)
  {A : Lab finiteKit}

/-- Drop all references on the other axis. -/
def slice (i : Bool) (q : R.Refs A) : R.Refs A :=
  fun j => if j = i then q j else 0

/-- Weighted thermal longitude. -/
def bill (i : Bool) (q : R.Refs A) : ℝ :=
  ∑ᶠ p : B.Bad, logPrime p.val * lon (q i p)

/-- Positive (remote) rig. -/
def Positive (Y : ALab finiteKit) (q : R.Refs Y.lab) : Prop :=
  ∀ i p, EmitsPos Y (q i p)

end Remote

namespace Engine

open Analysis.Langlands

variable (E : Engine B)

/-- The independent-slot cost, including the rate. -/
def face (f : Age G) (A : Lab finiteKit) : ℝ :=
  B.score.I f f / 2 * rate E.X A
variable {Y Z : ALab finiteKit}

/-- Price a single masked reading, using passive extension on its fresh mask. -/
def priceMask (S : Stencil G L) (p : Pulse G L Y Z) (q : E.remote.Refs Y.lab) : ℝ :=
  E.pay ⟨S.ink B p.mask, E.remote.tens q (A' := Z.lab) 0⟩

/-- Laws not involving the stencil. -/
structure PayLaw : Prop where
  pay_zero (A : Lab finiteKit) :
    E.pay (0 : Act E.remote A) = 0
  push {A A' : Lab finiteKit} (e : Gate A A') {m : Act E.remote A} (h : m.Valid) :
    E.pay ⟨Script.pull e.symm m.s, E.remote.push e m.rig⟩ = E.pay m
  pad {A : Lab finiteKit} {m : Act E.remote A} (h : m.Valid) (C : Lab finiteKit) :
    E.pay (A := A.prod C) ⟨m.s.product 0, E.remote.tens m.rig 0⟩ = E.pay m
  rig {Y : ALab finiteKit} {s : Script B.D Y.lab} {q : E.remote.Refs Y.lab}
    (hs : s.Valid) (ps : s.Positive Y) (hr : s.relOnly = s)
    (hq : E.remote.Positive Y q) :
    E.pay ⟨s,0⟩ ≤ E.pay ⟨s,q⟩
  axes {Y : ALab finiteKit} {s : Script B.D Y.lab} {q : E.remote.Refs Y.lab}
    (hs : s.Valid) (ps : s.Positive Y)
    (hq : E.remote.Positive Y q) :
    E.pay ⟨s.relOnly,q⟩ ≤ E.pay ⟨s,q⟩
  fresh {A : Lab finiteKit} {m : Act E.remote A} (h : m.Valid) (C : Lab finiteKit)
    {f : Age G} (hp : 0 ≤ f) (hf : Surface.Short f)
    (apart : ∀ z, f z ≠ 0 → m.s.rel z = 0) (t : ℝ) :
    E.pay ⟨m.s.product (Script.single (B.rel f) (Tone.full C t)), E.remote.tens m.rig 0⟩ =
      E.pay m + t ^ 2 * E.face f C
  kernel {Y C : ALab finiteKit} {s : Script B.D (Y.prod C).lab} (h : s.Valid)
    (ps : s.Positive (Y.prod C)) (hr : s.relOnly = s)
    (clean : ∀ z (c : C), ∃ y : Y, s.rel z (0 : Y.prod C) (y,c) = 0) (q : E.remote.Refs Y.lab) :
    E.pay ⟨s,E.remote.tens (A' := C.lab) q 0⟩ ≤
      E.pay ⟨Script.pull (fun y : Y => ((y,0) : Y.prod C)) s,q⟩

/-- Descent laws except for the arithmetic source of catalysts. -/
structure YieldLaw (S : Stencil G L) : Prop extends PayLaw E where
  assemble {ι : Type} [Fintype ι] {Y C : ALab finiteKit} {Z : ι → ALab finiteKit}
    {p : (j : ι) → Pulse G L Y (Z j)} (hp : S.Chord p) (o : ι → Bool)
    {ν : (j : ι) → C →+ Z j} (hν : Function.Surjective (fun c j => ν j c))
    {q : E.remote.Refs Y.lab} (hq : E.remote.Positive Y q) :
    ∑ j, E.priceMask S (p j) (E.remote.slice (o j) q) ≤ E.pay
      ⟨S.chord B (fun j => (p j).maskWith (ν j)), E.remote.tens (A' := C.lab) q 0⟩
  fee {Y Z : ALab finiteKit} {p : Pulse G L Y Z} (hp : S.Slot p.age)
    (i : Bool) {q : E.remote.Refs Y.lab} (hq : E.remote.Positive Y q) :
    E.priceMask S p (E.remote.slice i q) ≤
      E.priceMask S p 0 + Surface.moment p.age (!i) * E.remote.bill i q
  diminish {Y Z : ALab finiteKit} {p : Pulse G L Y Z} (hp : S.Slot p.age)
    (onto : ∀ l, Function.Surjective (p.read l))
    {f : Age G} (hf : 0 ≤ f) (hl : f ≤ p.age) :
    E.pay ⟨S.ink B p,0⟩ - E.face p.age Z.lab ≤
      E.pay ⟨S.ink B { p with age := f },0⟩ - E.face f Z.lab

end Engine

end OAI.NumberTheory.Langlands.BlochKato
