module

public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.BlochKato.Surface
public import OAI.NumberTheory.Langlands.BlochKato.Test

/-!
# Remote sites

In SR/SW energy models on P9 section systems, certain axis primes are used
for catalytic purposes; no exceptional-ray or thermal readings are taken there.
These are the **remote** sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit}

/-- Primes used for remote sites. -/
abbrev Surface.Bad (B : Surface G) := { p // p ∉ B.good }

/-- Interaction data for remote sites (one in each direction per bad prime). -/
structure Remote (B : Surface G) (X : Geo finiteKit) where
  finite : Finite B.Bad
  H : Bool → B.Bad → Geo finiteKit
  J : ∀ i p, Interaction X (H i p)

namespace Remote

/-- References at all remote sites. -/
abbrev Refs (R : Remote B X) (A : Lab finiteKit) :=
  ∀ i p, State (R.H i p) A

variable (R : Remote B X)

/-- Weighted test list for one axis. -/
@[instance_reducible]
def test (i : Bool) : Test X where
  ι := B.Bad
  inst := letI := R.finite; Fintype.ofFinite _
  H := R.H i
  J := R.J i
  w p := logPrime p.val

/-- Contribution to axis degree. -/
def value (i : Bool) (z : R.Refs A) (x : State X A) : ℝ :=
  (R.test i).value (z i) x

def push (e : Gate A A') (z : R.Refs A) : R.Refs A' :=
  fun i p => EN.push e (z i p)

def tens (z : R.Refs A) (z' : R.Refs A') : R.Refs (A.prod A') :=
  fun i p => z i p ⊗ₑ z' i p

@[instance_reducible] def flip : Remote B X where
  finite := R.finite
  H i := R.H (!i)
  J i := R.J (!i)

def flipRefs (z : R.Refs A) : R.flip.Refs A := fun i => z (!i)

@[simp] lemma flip_test (i : Bool) : R.flip.test i = R.test (!i) := rfl

@[simp] lemma value_flip (i : Bool) (z : R.Refs A) (x) :
    R.flip.value i (R.flipRefs z) x = R.value (!i) z x := rfl

end Remote
end OAI.NumberTheory.Langlands.BlochKato
