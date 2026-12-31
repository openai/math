module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Shot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Grip
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
One annulus year, with a ladder of bands for pressure estimates.
The auxiliary field `base` fixes clocks and reference venue. Actual venue
tags in a fiber are allowed to differ from motif-tags by associates.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure Vesper (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  a : Display.Band (chart p)
  b : Display.Band (chart p)
  nest_lo : b.c < a.c
  nest_hi : a.C ≤ b.C
  base : Terrain l y
  motif : ℕ → S.clock.Panel → Cyc.Motif p

namespace Vesper
variable (v : Vesper l y) (z : Cyc.Pt p)

def point : Venue l y where
  tag s i := (v.motif s i).tag z

def atVenue (t : Venue l y) : Terrain l y := { v.base with venue := t }

def Like (s : ℕ) (u : S.clock.Panel → StringTag p) : Prop :=
  ∀ i, Associated (((v.point z).tag s i).α) (u i).α

def Guest (Z : Finset ℕ) (t : Venue l y) : Prop := ∀ s ∈ Z, v.Like z s (t.tag s)

lemma point_guest (Z : Finset ℕ) : v.Guest z Z (v.point z) :=
  fun _ _ _ => Associated.refl _

def inc (w : v.a.End) : v.b.End :=
  ⟨w.val, v.nest_lo.trans w.prop.1, w.prop.2.trans v.nest_hi⟩

structure Tunes (s : ℕ) : Prop where
  supports (i) : (v.motif s i).Supports (1 / v.b.c)
  frozen : ∃ E : Set S.Leg, (y s).Concord E ∧
    ∀ z z' : v.b.End, ∀ i ∈ E, (v.point z.val).tag s (.inl i) =
      (v.point z'.val).tag s (.inl i)

end Vesper
end OAI.NumberTheory.Langlands.ArithmeticShtukas
