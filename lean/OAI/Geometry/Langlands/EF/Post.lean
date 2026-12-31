module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Packing sparse posts

A relation used in the tag splitting argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF

/-- Topic, with address and slot. -/
abbrev Topic (u c : ℕ) := BitVec u × BitVec c

/-- Sparse collection of messages, copied to other addresses and slots. -/
abbrev Post (u c v : ℕ) :=
  (Topic u c → Bool × BitVec v) × (Topic u c → Bool × Topic u c × BitVec v)

/-- Each active topic has been copied exactly once. Inactive slots arbitrary. -/
def Post.Matches {u c v : ℕ} (x : Post u c v) : Prop :=
  ∃ e : {i // (x.2 i).1 = true} ≃ {i // (x.1 i).1 = true},
    ∀ i, (x.2 i.1).2 = ((e i).1, (x.1 (e i).1).2)

/-- Number of active topics. -/
def Post.load {u c v : ℕ} (x : Post u c v) : ℕ :=
  Nat.card {i // (x.1 i).1 = true}

end OAI.Geometry.Langlands.EF
