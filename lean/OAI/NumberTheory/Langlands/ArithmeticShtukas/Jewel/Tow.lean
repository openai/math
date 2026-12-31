module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Lock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Tooth

/-! # Tow: detection properties of the pilot -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

variable {X Y Z : L.Wire}

def Lock.Line.after (f : L.Line X Y) (g : L.Line Y Z) : L.Line X Z :=
  ⟨fun i => f.1 i ≫ₐ g.1 i, (f.2.and g.2).mono fun _ h => h.1.seq h.2⟩

def Lock.ToothWins (a : L.Line X X) (g : L.Line Y Z) : Prop :=
  ∀ᶠ i in L.U.f, shortfall (N := s.D.N) s.D.W (X := X.1 i) (Y := X.1 i) (L.w i) (a.1 i) ≤
    shortfall (N := s.D.N) s.D.W (X := Y.1 i) (Y := Z.1 i) (L.w i) (g.1 i)

def Lock.Line.Entwined (f g : L.Line X Y) : Prop :=
  ∀ᶠ i in L.U.f, s.D.W.coeff (X := X.1 i) (Y := Y.1 i) (f.1 i) (L.w i) =
    s.D.W.coeff (X := X.1 i) (Y := Y.1 i) (g.1 i) (L.w i)

structure Tow (c : Pilot m) : Prop where
  bank : s.D.S.Bank y.region
  wind : (L.pier m).Wind
  entwine {X Y : L.Wire} (f g : L.Line X Y) :
    f.Entwined g → c.drive f = c.drive g
  wins {A X Y : L.Wire} (a : L.Line A A) (g : L.Line X Y) :
    Lock.ToothWins a g → IsIso (c.drive g) → IsIso (c.drive a)

theorem Tow.after {c : Pilot m} (h : Tow c) (f : L.Line X Y) (g : L.Line Y Z) :
    c.drive f ≫ c.drive g = c.drive (f.after g) :=
  c.live.ply_seq (by rfl) h.wind X Y Z _ _ _ f.2 g.2 (f.after g).2 (.of_forall fun _ => rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
