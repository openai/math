module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Shop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Install
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Kit installations preserve cash comparisons

A counter describes testing an actual kit bill with extra probe
background. We can passively insert an independent purchase by
extending the counter. Hence cash apertures are shops already for
testing with Printed stock and without general probe backgrounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N X : Type}

structure Counter (c : LocalScene p N) (X : Type) where
  L : Type
  [fin : Finite L]
  key : L → X
  bg : Probe c.D.data L
  H : Kit c.s p N L
  T : Stamp c.s p N L

attribute [instance] Counter.fin

variable {c : LocalScene p N}

namespace Counter

variable (s : Counter c X)

def Legal : Prop := s.H.Good ∧ s.T.Legal s.H.osc

abbrev socket : Socket c.D.data X :=
  ⟨s.L, s.key, total c s.bg s.H s.T⟩

variable (K : Kit c.s p N X)

abbrev pile (e : Equiv.Perm Var) := (K.rename e).pull s.key

abbrev add (e) := { s with H := s.H.union (s.pile K e) }

def Fresh (e) := Disjoint s.H.osc.dom (s.pile K e).osc.dom

lemma extends_kit (e) : s.H.Sub (s.add K e).H := Kit.sub_union_left

lemma exists_fresh : ∃ e, s.Fresh K e := by
  obtain ⟨e,_,h⟩ := Kit.empty.exists_apart (K.pull s.key) s.H
  use e
  rw [Fresh, pile, Kit.pull_rename]
  exact (Kit.empty_apart.mp h).symm

variable {s K} {e : Equiv.Perm Var}

lemma Fresh.compat (f : s.Fresh K e) : s.H.Compat (s.pile K e) :=
  (Kit.empty_apart.mpr f).compat Kit.empty_sub Kit.empty_sub

variable (h : s.Legal) (k : K.Good) (f : s.Fresh K e)
include h k f

lemma Legal.add : (s.add K e).Legal :=
  let g := h.1.union ((k.rename e).pull _) f.compat
  ⟨g,(s.extends_kit K e).legal_stamp h.1 g h.2⟩

lemma printed (p : Printed c s.H) (q : Printed c K) : Printed c (s.add K e).H :=
  p.union ((q.rename k e).pull _) f.compat h.1 ((k.rename e).pull _)

theorem installed : Installed c K (s.add K e).socket :=
  ⟨e,(s.add K e).H,s.T,s.bg,(h.add k f).1, f.compat.sub_union_right, (h.add k f).2, by
    simp only [total,one_mul]⟩

variable [Finite X] [Process] [Literal.Helpers]

/-- Passive exact price rule. -/
theorem price :
    (s.add K e).socket.load = s.socket.load * (bill c K .one).pull s.key := by
  change total c s.bg (s.H.union (s.pile K e)) s.T = _
  rw [total_union_one h.1 ((k.rename e).pull _) f h.2]
  congr 1
  have eq : output c ((K.rename e).pull s.key) 0 = (output c K 0).pull s.key := by
    rw [output_pull (k.rename e), output_rename k]
  simpa [output] using eq

theorem purchase :
    (s.add K e).socket = {s.socket with load := s.socket.load * (bill c K .one).pull s.key} :=
  congrArg (fun x => ({s.socket with load := x} : Socket c.D.data X)) (price h k f)

end Counter

/-- Test with the indicated counters. -/
def outlet (R : Counter c X → Prop) : Scope c.D.data X :=
  Counter.socket '' {s | s.Legal ∧ R s}

variable [Finite X] [Process] [Literal.Helpers]

theorem outlet_shop (R : Counter c X → Prop)
    (h : ∀ s K e, s.Legal → R s → K.Good → Printed c K → s.Fresh K e → R (s.add K e)) :
    Shop c (outlet R) := by
  refine Shop.of_kit fun K k p => Scope.openTo_of_further _ ?_
  rintro _ ⟨s,⟨l,r⟩,rfl⟩
  obtain ⟨e,f⟩ := s.exists_fresh K
  exact ⟨_,⟨l.add k f,h _ _ _ l r k p f⟩, Counter.purchase l k f⟩

/-- Example: test on world extensions by Printed kits only, no
extra background. -/
theorem printed_shop (J : Kit c.s p N X) :
    Shop c (outlet fun s => (J.pull s.key).Sub s.H ∧ Printed c s.H ∧ s.bg = 1) :=
  outlet_shop _ fun s _ _ l r k p f =>
    ⟨r.1.trans (s.extends_kit ..), Counter.printed l k f r.2.1 p, r.2.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
