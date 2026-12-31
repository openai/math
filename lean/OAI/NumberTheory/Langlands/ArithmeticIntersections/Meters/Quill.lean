module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume.Usable.PlumePrint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sustain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.Resonates

/-!
# Literal scored ports presenting the specialized lattice
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Decks
open scoped Ac

variable {R : Arith} {v : R.Place} [v.Central] {A : R.Bundle}

/-- A vertical port pair presenting the old point. -/
structure Quill (x : v.Lat A) (r : Reed (v.atL A.inB)) : Prop where
  feed : Feeds r.inlet (Crate.canonical x)
  read : Reads r.outlet (Crate.canonical x)

variable {x : v.Lat A}

theorem Quill.resonates [LocalSingAPI R] {r} (h : Quill x r) :
    (Crate.canonical x).Resonates r := by
  refine ⟨⟨h.feed.good, ?_⟩, ⟨h.read.good, ?_⟩⟩
  · obtain ⟨i, hi, a⟩ := h.feed.epic
    intro e P f
    rw [a, Mor.seq_assoc]
    exact Sustain.pre _ i e hi _
  · obtain ⟨i, hi, a⟩ := h.read.sat
    intro e P f
    rw [a, ← Mor.seq_assoc]
    exact Sustain.post _ i e hi _

variable [Full R] [R.BsClosed]

theorem Quill.of_print {d : Inks A} {e : Dyes A} (i : d.Print 1 x) (j : e.Print 1 x) :
    ∃ r, Quill x r ∧ d.Crew 1 r.inlet ∧ e.Crew 1 r.outlet := by
  obtain ⟨u, a, b⟩ := i.crew.1
  obtain ⟨w, c, d⟩ := j.crew.1
  exact ⟨⟨u,w⟩, ⟨b,d⟩, a, c⟩

variable [LMS.CompletionTheory.{0}]

/-- The specified scored ports for a finite flag. -/
theorem Plume.quill (A : Row R.B) (f : Plume A.bdl.Cut) (h : f.Usable A.bdl)
    (σ : Specialization v) [σ.Good] :
    ∃ x : v.Lat A.bdl, ∃ r, Quill x r ∧
      h.inks.Crew 1 r.inlet ∧ h.dyes.Crew 1 r.outlet ∧ x.pt = σ.app (f.old A) := by
  obtain ⟨a,b⟩ := f.lattice σ A
  obtain ⟨r,q,i,j⟩ := Quill.of_print (h.print_in σ) (b ▸ h.print_out σ)
  exact ⟨_, r, q, i, j, a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
