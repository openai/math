module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Prize

/-!
# Palette wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Bow x} {w : Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

abbrev warehouse : Store := SSP.Depot U ((Slots.store p.κ).tandem S)

/-- Color stock on the spool. -/
@[instance_reducible]
def rainbow : Stock x.Spool (warehouse p) := p.Z.pull x.t

theorem rainbow_rank (X : x.Spool) :
    (rainbow p).rank X = x.Ws.rank X :=
  (p.add.rank (x.t X)).symm

instance : (rainbow p).Sound := by
  let := p.sound
  exact p.Z.sound_pull x.t fun t ht => by
    obtain ⟨X, e⟩ := Stock.Sound.avail (W := x.Ws) t ht
    exact ⟨X, (rainbow_rank p X).trans e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
