module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Request
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Machine
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Perm

/-!
# Synchronized compilation: interface

We compile a high-level `SyncReq` for a single working section W into a
`Renewal.Request`. In **any** enlarged machine we supply a W phase and
route each branch by a finite list of edges; the prescribed phase-space map
and action integral are implemented by that list. Furthermore all through
routes have *exactly the same multiplicity of each edge*.

The interface concerns nominal maps only. When the machine is run,
an edge means the actual through version at the depth in question,
not its nominal prescription. The synchronization permits a **common**
additive bias when lifting through routes.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sync

open Renewal

variable {d : ℕ} {m : Machine d}

/-- Nominal edge maps. -/
def nom (e : m.Edge) : PC d ≃ PC d := e.G

def script (l : List m.Edge) : Word d := l.flatMap fun e => e.word

theorem script_equiv (l : List m.Edge) : (script l).equiv = run nom l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [show script (e :: l) = e.word ++ script l from rfl,
      Word.equiv_append, ih, run_cons]
    rfl

/-- All reads strictly within the edge domains. -/
def Strict (f : m.Edge → PC d ≃ PC d) (l : List m.Edge) (z : PC d) : Prop :=
  ∀ a e b, l = a ++ e :: b → run f a z ∈ interior e.K

structure Realizes (p q : m.Phase) (l : List m.Edge) (s : Set (PC d)) (w : Word d) : Prop where
  trail : m.Trail p l q
  nonempty : l ≠ []
  strict : ∀ z ∈ s, Strict nom l z
  equiv : run nom l = w.equiv
  K : (script l).K = w.K

structure Routes (m : Machine d) (r : SyncReq d) where
  W : m.Phase
  send_ne : W ≠ m.gate
  recv_ne : W ≠ m.next m.gate
  gate_ne : m.gate ≠ m.next m.gate
  thru : r.thru → List m.Edge
  send : r.send → List m.Edge
  recv : r.recv → List m.Edge
  thru_ok (t) : Realizes W W (thru t) t.val.dom t.val.word
  send_ok (b) : Realizes W m.gate (send b) b.val.image b.val.word.rev
  recv_ok (b) : Realizes (m.next m.gate) W (recv b) b.val.dom b.val.word
  perm (t t') : (thru t).Perm (thru t')
  length (t) : (thru t).length = 2 * Nat.card m.Phase

/-- Synchronized compilation. `B` permits asking for a large machine disk
in addition to the paths themselves. -/
def Spec : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ r : SyncReq d, r.Valid → ∀ B : ℝ,
    ∃ q : Request d, q.Valid ∧ q.radius = r.radius ∧
      ∀ m : Machine d, m.Enlarges q → B < m.radius ∧ Nonempty (Routes m r)

/-! ## Some consequences -/

open Metric Set

namespace Realizes

variable {p q : m.Phase} {l : List m.Edge} {s : Set (PC d)} {w : Word d}

theorem start (h : Realizes p q l s w) (hm : m.Regular) : s ⊆ ball 0 m.radius := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons e l =>
    exact fun z hz => hm.input e (interior_subset (h.strict z hz [] e l rfl))

theorem finish (h : Realizes p q l s w) (hm : m.Regular) :
    w.act '' s ⊆ ball 0 m.radius := by
  induction l using List.reverseRecOn with
  | nil => exact (h.nonempty rfl).elim
  | append_singleton a e _ =>
    rintro _ ⟨z, hz, rfl⟩
    have hz' := h.strict z hz a e [] rfl
    change w.equiv z ∈ _
    rw [← h.equiv, run_append, run_cons]
    exact hm.output e ⟨_, interior_subset hz', rfl⟩

end Realizes

end OAI.MathematicalPhysics.NewtonianGravity.Two.Sync
