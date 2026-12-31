module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks

/-!
# Criterion for reading paid trains

The layer claim is local: only incident edges must pass.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

structure Called (e : Edict M D ι) (p : Passage M D)
    (X : Board M D n) (k : ℕ) : Prop where
  comm : X.Comm e.st.U
  live (v) : k ≤ level v + 1 → level v ≤ k + 1 → Lit e.st e.head (X.obj v)
  pass {v w} (g : Edge v w) : level v = k ∨ level w = k →
    p.pass false (X.obj v) (X.obj w) (X.map g.le) ∧ e.guard.OK e.st.U (X.map g.le)

/-- Layer criterion on paid trains. -/
def Dock (e : Edict M D ι) (p : Passage M D) (a : Dose M D) (r : Reader M D) :=
  ∀ {n} (t : Train M D n) k, Called e p t.board k → Paid a e.st.U t k → r.Clear t.board k


variable [AddCommGroup D]

structure Dose.Orders (a : Dose M D) (e : Edict M D ι) : Prop where
  accepts {n : ℕ} {fee} {q : Motion M n} : e.motion fee q → a.Earns e.st e.head fee q
  relief {n : ℕ} {d : Fin n → D} : e.apart d → a.Relief e.st e.head d


def Dose.Cures (a : Dose M D) (e : Edict M D ι)
    (d : D) (z : ι → ℚ) (l : Launch M D) :=
  ∀ x b, e.st.F.supports x → e.head.label x b = z →
    a.After e.st e.head l.fee l.q d x b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
