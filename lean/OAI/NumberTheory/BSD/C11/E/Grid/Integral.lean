module

public import OAI.NumberTheory.BSD.C11.E.Grid.Amplifies
public import OAI.NumberTheory.BSD.C11.Script.Defs

/-!
# Integral grids

Couple compatible grids to a script. Grouping operation.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11
open D

variable {C : Stage} {V : C.Obj} {α P S : Type}

/-- All actions are integral in all probes. -/
abbrev D.Display.Integral [C.Full] [Fintype α] (g : Display V P S) (d : QColumn α V) : Prop :=
  g.Lands d.Integral

namespace PowGrid
variable [C.Tensor]

/-- Use an old word as the new letter. -/
def group (g : PowGrid V α P S) (w : Word V α) :
    PowGrid w.obj w.axis (w.idx × P) (w.idx → S) where
  one := g.word w
  word v := (g.word (w.bind v)).flatten

variable [C.Full] [Fintype α] [DecidableEq α]

/-- Coupling to a script. -/
structure Integral (g : PowGrid V α P S) (s : Script V α) : Prop where
  one : g.one.Integral s.base
  word (w : Word V α) : (g.word w).Integral (s.col w)

variable {g : PowGrid V α P S} {s : Script V α}

theorem Integral.group [Word.Coherence] (h : g.Integral s) (hs : s.Covariant) (w : Word V α) :
    (g.group w).Integral (s.group w) where
  one := by rw [hs.group_base]; exact h.word w
  word v := (h.word (w.bind v)).reshape _ _

end PowGrid
end OAI.NumberTheory.BSD.C11
