module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotSpec

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

/-- Move in isolation specified by a link. -/
def Link.move {d : ℕ} (a : Link d) (fwd : Bool) (n : ℕ) : Move d :=
  ⟨a.act fwd n, fwd, a.dom fwd n⟩

/-- Move in isolation for a lab slot, restricted to supported domain. -/
def move {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}
    (l : Lab E) (fwd : Bool) (t : Tag E) (n : ℕ) : Move d :=
  ⟨(l.track fwd n).act t, fwd, (l.track fwd n).dom t⟩

/-- Section embedding and realized motions for each slot. -/
structure Physical (D : Dim) {A : CB.Alphabet D.d} {E : CB.Engine A} (l : Lab E) where
  emb : ℕ → D.Args → D.State
  dom : ℕ → Set D.Args
  realize : Bool → Tag E → ℕ → Realization D

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E}

/-- Working crossing with level primitive and section embedding. -/
def Physical.W (p : Physical D l) (n : ℕ) : Crossing D :=
  ⟨l.g n, p.emb n, p.dom n⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

end

/-!
## Working laboratory with physical realization

This is the part of the installation used for programming, steering,
and executing through and raw operations (in particular compact
ones). All slot realizations share the same physical embedding.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E}

/-- Certification, including physical slots. The arbitrary finite
harmonic request is denoted by M. -/
structure Physical.Good (p : Physical D l) (S : Setup D) (k : Knobs) (M : ℕ) : Prop where
  lab : l.Good k
  mass : l.ref.2 = S.w.1
  valid (n) : (p.W n).Valid S.idx
  slot (fwd t) : SlotSpec k (cost k t) S.idx p.W p.W (l.move fwd t) (p.realize fwd t)
  amplified : Slot.Amplified k M l.longDom (p.realize true (special E))

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
