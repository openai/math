module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pace

/-!
# Guild displays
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
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
open Vat

theorem guildHorizontal : (silver x).Display (silver y) (guild p).η.h :=
  Pace.one.mp (Pace.of_shows ((loadFit g).shows one_pos
    (fun X => (g.fuse.rank X).symm.trans (one_mul _).symm)))

theorem guildColor : (silver x).Display (gold p) (guild p).j.h :=
  letI := p.sound
  Pace.one.mp (Pace.of_shows ((addFit p).shows one_pos
    (fun X => (p.add.rank X).symm.trans (one_mul _).symm)))

theorem guildPin (i) : (gold p).Display (silver y) ((guild p).u i).h :=
  letI := p.sound
  Pace.one.mp (Pace.of_shows ((pinFit p i).shows one_pos
    (fun X => (p.pin.rank X).symm.trans (one_mul _).symm)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
