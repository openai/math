module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source

/-!
# Radices through the slot

The slots in these files are evaluated quotient bundles (at positive widths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

variable (l)

/-- Slot radix. -/
def ruby (p : Nat.Primes) (u v : ℝ) (f : Profile G) :
    Mor (l.source.slot u f).obj (l.source.slot v f).obj :=
  open Classical in
  if h : ∃ g, l.source.slotProj u f ≫ₐ g = t.radT p u v ≫ₐ l.source.slotProj v f then
    h.choose
  else 0

structure Red (p : Nat.Primes) (u v : ℝ) (f : Profile G) : Prop where
  eval : l.source.slotProj u f ≫ₐ l.ruby p u v f =
    t.radT p u v ≫ₐ l.source.slotProj v f
  sharp : (P.place p).Sharp (l.ruby p u v f)

/-- Input sufficient for descending sharpness and vanishing to ruby,
using a small box to cover the focus. -/
structure Engaged : Prop where
  tape : t.Valid
  label : l.Valid
  epic {B : Box L} {u : ℝ} : B.mass < u → (t.ev B u).Epic


structure RubyLaws (F : Filter (Profile G)) (r : ℝ) : Prop where
  tape : t.Valid
  red {p : Nat.Primes} {u v : ℝ} : p ∈ t.uses → 0 < u → u ≤ v →
    ∀ᶠ f in F, l.Red p u v f
  vanishes {p : Nat.Primes} {u v : ℝ} : p ∈ t.uses → 0 < u → u ≤ v → ∀ ε > (0:ℝ),
    ∀ᶠ f in F, (P.place p).VanishesTo (l.ruby p u v f) (max ((v-u)*r - ε) 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
