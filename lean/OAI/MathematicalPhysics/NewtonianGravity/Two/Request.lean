module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-- Compact domain and prescribed word. -/
structure SyncBranch (d : ℕ) where
  dom : Set (PC d)
  word : Word d

/-- Synchronized request (see module docstring for conventions). -/
structure SyncReq (d : ℕ) where
  thru : Set (SyncBranch d)
  send : Set (SyncBranch d)
  recv : Set (SyncBranch d)
  radius : ℝ

variable {d : ℕ}

def SyncBranch.image (b : SyncBranch d) : Set (PC d) := b.word.act '' b.dom

structure SyncBranch.Valid (b : SyncBranch d) : Prop where
  compact : IsCompact b.dom
  convex : Convex ℝ b.dom
  nonempty : b.dom.Nonempty
  dyadic : b.word.Dyadic

/-- Valid family at one kind of branch (through, send or receive). -/
structure SyncReq.Family (s : Set (SyncBranch d)) : Prop where
  finite : s.Finite
  valid : ∀ b ∈ s, b.Valid
  dom : s.PairwiseDisjoint SyncBranch.dom
  image : s.PairwiseDisjoint SyncBranch.image

def SyncReq.band (q : SyncReq d) : Set (PC d) :=
  {z | ‖z‖ < q.radius ∧ z.1 ≠ 0}

/-- Hypotheses of the synchronized compiler. -/
structure SyncReq.Valid (q : SyncReq d) : Prop where
  pos : 0 < q.radius
  thru : Family q.thru
  send : Family q.send
  recv : Family q.recv
  send_sep : ∀ b ∈ q.send, ∀ t ∈ q.thru, Disjoint b.image t.dom
  recv_sep : ∀ b ∈ q.recv, ∀ t ∈ q.thru, Disjoint b.image t.image
  send_band : ∀ b ∈ q.send, b.dom ⊆ q.band
  recv_band : ∀ b ∈ q.recv, b.dom ⊆ q.band

end OAI.MathematicalPhysics.NewtonianGravity.Two
