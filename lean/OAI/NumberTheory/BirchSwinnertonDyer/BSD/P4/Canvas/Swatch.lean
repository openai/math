module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Ink

/-!
# Marked list and site input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas

open Rect

/-- One coefficient and its list of markings, at a fixed valid site. -/
structure Swatch (p : Site) (M : Type) where
  Y : Primary
  mark : M → Marking Y
  main : p.Admits Y
  unit : p.Admits .unit
  extra (m) : p.Admits (mark m).E

namespace Swatch

variable {p : Site} {M : Type} (Y : Primary) (ms : M → Marking Y)

abbrev label : Color M → Primary
  | .main => Y
  | .unit => .unit
  | .extension m => (ms m).E

variable (W : Swatch p M)

abbrev letter := label W.Y W.mark

lemma admits (c : Color M) : p.Admits (W.letter c) := by
  cases c
  · exact W.main
  · exact W.unit
  · exact W.extra _

variable [Finite M]

instance : Finite (Color M) := by
  let f : Option (Option M) → Color M := fun
    | none => .main
    | some none => .unit
    | some (some m) => .extension m
  exact Finite.of_surjective f fun
    | .main => ⟨none, rfl⟩
    | .unit => ⟨some none, rfl⟩
    | .extension m => ⟨some (some m), rfl⟩

def list : Finset Primary :=
  (Set.finite_range (label Y ms)).toFinset

lemma mem_list (c : Color M) : label Y ms c ∈ list Y ms :=
  (Set.Finite.mem_toFinset _).mpr ⟨_, rfl⟩

variable (S : Finset Nat.Primes) (g : Guarded S)

abbrev site : Site := ⟨S, g, list Y ms⟩

def create (y : Entry S Y) (m : ∀ i, Entry S (ms i).E) :
    Swatch (site Y ms S g) M where
  Y := Y
  mark := ms
  main := ⟨mem_list Y ms .main, y⟩
  unit := ⟨mem_list Y ms .unit, Entry.unit _⟩
  extra i := ⟨mem_list Y ms (.extension i), m i⟩

end Swatch

end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
