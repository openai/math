module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Gates
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Programmed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Gains
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Anchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Timing

/-!
The itinerary can be read with any split donor outside the same exclusions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

variable (p : Premiere w) {x : Estate w}

abbrev retake (d : Donor K) (hd : d.p ∉ p.S) (split : g.SplitAt d) : Premiere w :=
  { p with d, hd, split }

def Retakes {p : Premiere w} (b : Program p x) : Prop :=
  ∀ d hd split, let q := retake p d hd split
    Itinerary (rankVenue q) w.D (venue q) q.m.p q.c b.j b.i
      b.board (engine q) (exposure q) (fee q x) b.move b.salary

section

variable [Theme.GrowLaw] [CableKit] [Lab.BookLaw]

private abbrev salaryHere (p : Premiere w) (x : Estate w) (i : Pad p) :=
  (x.tips p.S (loose g) p.d p.good).read (fun _ => p.c) p.m.p i

private lemma readsHere (h : x.Public) (i : Pad p)
    (hi : OpenPad (rankVenue p) (fullSpark p.m.p) i) :
    Reads (venue p).film w.D ((rankVenue p).coupon _) (venue p).dials g.dimensions p.m.p.face
      (terrain (venue p) p.m.p) (width p.c) (exposure p) i (fee p x) (salaryHere p x i) := by
  have e : salaryHere p x i =
      wage p.d (venue p) (w.h p.S (loose g) p.d p.good) (x.a p.d p.good) p.m.p p.c i :=
    h.trials _ p.hS _ p.d p.hd _ p.m.short hi.apt (fresh_turns g)
  rw [e]
  exact paysOff h.sunny.law p.hd ((h.sunny.gen p.hS _).gOvation p.d p.hd) (h.comfort p.d _)
    _ _ _ p.m.short hi.apt hi.time.2

theorem retakes (h : x.Public) (b : Program p x) : Retakes b := by
  intro d hd split q
  have hi := b.itinerary.enter.dst
  have e : b.salary = salaryHere q x b.i := calc
    _ = salaryHere p x b.i := b.itinerary.reads.unique
      (clearShot p h.sunny h.comfort _ p.m.short _ hi) (readsHere p h _ hi)
    _ = _ := h.plays.agrees p.hS _ p.d p.hd d hd _ p.m.short hi.apt
  exact {
    safe := b.itinerary.safe
    enter := b.itinerary.enter
    short := b.itinerary.short
    moves := b.itinerary.moves
    reads := by rw [e]; exact readsHere q h _ hi
  }

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
