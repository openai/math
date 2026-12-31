module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica

/-!
# Flip gates in a replica

Whole-register flips, and partial flips on the first register of a pair.
We index by the doubling step k toggled (from k to k+1). At stage n ≤ k
we return the identity as default. For Paper 9 SW-R1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {K : LabelKit} {G : Geo K} {A B : Lab K}
variable {d : PosReal}

/-- Whole-register flip gate. -/
def repFlipGate (k : ℕ) (A : Lab K) (n : ℕ) : Gate (rep n A) (rep n A) :=
  atStages (S := fun j => Gate (rep j A) (rep j A)) (n := k+1)
    (fun _ => .refl _) (fun e => e.prod e) (Gate.swap (rep k A) (rep k A)) n

/-- Partial flip gate. -/
def repFlipLeftGate (k : ℕ) (A B : Lab K) (n : ℕ) :
    Gate (rep n (A.prod B)) (rep n (A.prod B)) :=
  ((rep n).mul A B).symm.trans
    (((repFlipGate k A n).prod (.refl _)).trans ((rep n).mul A B))

def repFlip (k : ℕ) (x : State (replica d G) A) : State (replica d G) A :=
  repLimit d (fun n => push (repFlipGate k A n) (repRealizer x n))

def repFlipLeft (k : ℕ) (x : State (replica d G) (A.prod B)) : State (replica d G) (A.prod B) :=
  repLimit d (fun n => push (repFlipLeftGate k A B n) (repRealizer x n))

end OAI.NumberTheory.Langlands.BlochKato
