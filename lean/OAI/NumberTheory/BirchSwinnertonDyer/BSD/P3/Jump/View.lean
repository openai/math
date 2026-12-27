module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Performance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric

/-! # Unary window jump law: interface between local proof and global use

This is the interface by which we use the local jump law on global slots.
The `View` constructor only requires:
* An ordinary local window with reduction.
* Global marker operations (p-integral centers), with the restriction convention.
* Clopen place masks.
* The global marker acts as the local one on each clopen where the center
  reads constantly.

On the family of **all** views we find `WindowActions` satisfying the jump law;
the new operations can be simultaneously approximated in rank by expressions
in the global marker operations. The approximation statement uses the product
topology: thus it applies on any finite list of windows with unspecified error.
It will let us extend the operations to other windows by a closure argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace Set

namespace BSD.P3
open SharedCat Common.Hodge Marker P2
open scoped RankMetric

universe v u

namespace Jump

structure View (p : Nat.Primes) (C : Type u) [Category.{v} C] [Abelian C]
    [Length C] [Length.Complete C] where
  n : ℕ
  W : Window p C
  has_companion : Nonempty (W.Companion n)
  marker : Ops Qbar (End W.V)
  laws : marker.Laws (PUnitAt p)
  guard : marker.PGuarded p
  place : Clopens (PhasePlace p) → End W.V
  place_top : place ⊤ = 1
  place_compl (s) : place sᶜ = 1 - place s
  place_inf (s t) : place (s ⊓ t) = place s * place t
  place_ops (s u c I) : Commute (place s) (W.ops.repl u c I)

  repl {u a I} (ha : PRepl p u a I) (s : Clopens (PhasePlace p)) (c : Cp p)
    (h : ∀ w ∈ s, w.read a = c) :
    place s * marker.repl u a I = place s * W.ops.repl u c I

end Jump



namespace Jump.View

variable {p : Nat.Primes} {C : Type u} [Category.{v} C] [Abelian C]
    [Length C] [Length.Complete C]

structure Served (X : View p C) (H : WindowHub p)
    (A : WindowActions p (End X.W.V)) : Prop where
  rep : H.Rep A
  marker : A.marker = X.marker
  place : A.place = X.place
  stamp : A.Stamp X.n X.W.D
  /-- Restricting to time events and Witt scalars gives the precise local action. -/
  actor : ∃ a : Actor p X.W.V, a.time = A.time ∧ a.scalar = A.t ∧ X.W.Performs X.n a

lemma Served.rebound {X : View p C} {H A} (h : X.Served H A)
    (hn : X.n = 1) : A.Rebound X.W.D X.W.tail := by
  obtain ⟨a,ht,hs,ha⟩ := h.actor
  intro b B d _ _ hv
  change dead _ ⊓ reach _ ≤ _
  rw [inf_comm, ← ht, ← hs]
  simpa only [X.W.tail_D, Subobject.pull_bot] using! ha.return_depth hn b B d le_rfl hv

variable (C)

def Serves (H : WindowHub p) : Prop :=
  ∀ X : View p C, ∃ A, X.Served H A

/-- Existence proposition, fixing the universe bound. -/
def Thesis (p : Nat.Primes) (C : Type u) [Category.{v} C] [Abelian C]
    [Length C] [Length.Complete C] : Prop :=
  ∃ H : WindowHub.{max u v 1} p, Serves C H

end Jump.View
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
