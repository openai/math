module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Colors

/-!
# Glittering active arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

abbrev fileMove (n : ℕ ↪ ℕ) : (warehouse p).Move :=
  U.cls fun _ => (.serial n, 1)

abbrev file (n : ℕ ↪ ℕ) ⦃X Y⦄
    (f : (rainbow p).arr X Y) : (rainbow p).arr X Y :=
  (rainbow p).stored.move (fileMove p n) f

abbrev sheen (s : DyeIndex) ⦃X Y⦄
    (f : (rainbow p).arr X Y) : (rainbow p).arr X Y :=
  (p.perm s).map f

abbrev glitter (n : ℕ ↪ ℕ) (s : DyeIndex) ⦃X Y⦄
    (f : (rainbow p).arr X Y) : (rainbow p).arr X Y :=
  file p n (sheen p s f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
