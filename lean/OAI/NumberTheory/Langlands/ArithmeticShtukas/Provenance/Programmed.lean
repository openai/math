module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Clear

/-!
Any première at appropriate parameters comes with a program.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

open DG SatakeEq


variable (p : Premiere w) {x : Estate w}

variable [Theme.GrowLaw] [CableKit]

theorem programmed [Lab.BookLaw] (sun : w.Sunny) (c : x.Comfort) :
    ∃ b : Program p x, p.triple x = b.original := by
  obtain ⟨j,i,board,move,salary,h,e⟩ :=
    filmed_sunny w p.hS p.d p.hd sun (c p.d _) p.legit p.c
  exact ⟨⟨j,i,board,move,salary,h⟩,e⟩

theorem clearShot (sun : w.Sunny) (c : x.Comfort) :
    ClearShot (rankVenue p) w.D (venue p) p.c (exposure p) :=
  clear sun.law p.hd ((sun.gen p.hS _).gOvation p.d p.hd) (c p.d _) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
