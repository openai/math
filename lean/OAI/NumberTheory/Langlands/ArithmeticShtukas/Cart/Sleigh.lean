module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Fleece
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lobby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-!
# Bare sleigh: sample raw data and criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Lab _root_.CategoryTheory DG Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

/-- Sample platform. Flat heading also applied in rows. -/
structure Sleigh (U : UFrame I) (M : Machine J) (p : ∀ i, S i → J) (D ι : Type) where
  flat : Lobby M D ι
  seat : ∀ i, Lobby (M.retake (p i)) D ι

namespace Sleigh

variable (s : Sleigh U M p D ι)

abbrev head := s.flat.edict.head
abbrev eff := s.head.eff

abbrev row (i : I) := { s.seat i with edict := { (s.seat i).edict with head := s.head } }

abbrev clip : Clippings U M p := ⟨s.flat.hedge, fun i => (s.row i).hedge⟩
abbrev forget := s.clip.forget s.eff
abbrev lift := s.clip.lift s.eff

variable (L : Lab ι)

abbrev front := s.flat.full.scene L
abbrev rear (i) := (s.row i).full.scene L
abbrev family := Catalog.family U (fun i => center (s.rear L i))

abbrev fill (i) := (s.lift i).fill (gens (s.rear L i))

def scan : (center (s.front L)).C ⟶ (s.family L).book.C :=
  (s.family L).echo _ ((gens (s.front L)).pre s.forget) (s.fill L)

structure Sings : Prop where
  valid : s.clip.Valid
  trim : Trim (s.front L)
  dense : (s.front L).Dense .direct s.forget
  bounded : ∃ n, ∀ᶠ i in U.f, (center (s.rear L i)).P.Bench n
  echo : (s.family L).Echoes (center (s.front L))
    ((gens (s.front L)).pre s.forget) (s.fill L) (s.scan L)

abbrev Pinned := (s.front L).Dense .direct (s.clip.seed s.eff)

end Sleigh
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
