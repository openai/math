module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Currency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pace

/-!
# Re-expanding on the palette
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

abbrev stretch (m : S.Move) : (warehouse p).Move :=
  U.cls (fun _ => (1,m))

abbrev expand (m : S.Move) : Press.Recipe (rainbow p) (rainbow p) where
  obj X := X
  map := (rainbow p).stored.move (stretch p m)

omit [Db.Law] in
lemma lawfulExpand (m : S.Move) : (expand p m).Lawful :=
  let W := rainbow p
  ⟨fun _ => W.stored.move_aid ..,fun _ _ => W.stored.move_seq ..,fun _ _ => W.stored.move_add ..⟩

abbrev expandFit (m : S.Move) := (expand p m).dye (lawfulExpand p m)

lemma expandDisplay (m : S.Move) :
    (gold p).Display (gold p) (expand p m).stir.h :=
  Pace.one.mp (Pace.of_shows ((expandFit p m).shows one_pos (fun _ => (one_mul _).symm)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
