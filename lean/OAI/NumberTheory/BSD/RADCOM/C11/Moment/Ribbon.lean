module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs

/-!
# A category-level incidence diagram

A *ribbon* presents the middle frame in two positive directions (two
epimorphisms from subobjects) and two negative directions (two
monomorphisms to quotients). Every composite through the middle is also
via the ambient objects, by an incidence matrix `c`. All presentations
are tight; the incidence matrices just need to be filtration-preserving
in the later comparison.

The ambient frames are `P` (positive) and `N` (negative). Shape:

* P ← S → Y → Q ← N
  (arrows a, f, g, b respectively)
* P → N (arrow c); bca = gf
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet

structure Ribbon (C : Sheet) (F : Type 1) where
  Y : F
  P : Bool → F
  N : Bool → F
  S : Bool → F
  Q : Bool → F
  a : Bool → C.Arr
  f : Bool → C.Arr
  g : Bool → C.Arr
  b : Bool → C.Arr
  c : Bool → Bool → C.Arr

namespace Ribbon

variable {C : Sheet} {W : Shell C}

/-- Presentations in a scalar chart. -/
structure Exact (R : Ribbon C W.F) (d : Chart W ℝ) : Prop where
  mono_a (p) : (R.a p).Mono
  epi_f (p) : (R.f p).Epi
  mono_g (n) : (R.g n).Mono
  epi_b (n) : (R.b n).Epi
  tight_a (p) : d.Tight (R.S p) (R.P p) (R.a p)
  tight_f (p) : d.Tight (R.S p) R.Y (R.f p)
  tight_g (n) : d.Tight R.Y (R.Q n) (R.g n)
  tight_b (n) : d.Tight (R.N n) (R.Q n) (R.b n)
  on_c (p n) : R.c p n :ₒ W.η (R.P p) ⟶ W.η (R.N n)
  eq (p n) : R.g n ⊚ R.f p = R.b n ⊚ R.c p n ⊚ R.a p

end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
