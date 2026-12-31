module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Lock
public import OAI.NumberTheory.Langlands.Wires.Lattice
public import OAI.NumberTheory.Langlands.Price.Scan

/-! # Storm on the wax -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

/-- Storm pressure. -/
structure Sirocco where
  α : ℝ
  small : α ≤ 1
  gap : ℝ
  lo : ℝ
  hi : ℝ

abbrev Sirocco.e (q : Sirocco) (w : ℝ) := w - q.α * w

def Stamp (q : Sirocco) (P : K) (n : L.Line (L.hilum P) (L.hilum P)) : Prop :=
  ∀ᶠ i in L.U.f, s.D.W.Period (X := s.root P) (Y := s.root P) (n.1 i) (q.e (L.w i))

variable (q : Sirocco) (P : K) (c : Pilot m) (u : (L.pier m).Rate)

/-- Either target itself sounds an alarm, or a short challenge does. -/
def Storm {B : L.Wire} {Z : (L.pier m).C.Obj}
    (t : c.seat B ⟶ Z) : Prop :=
  q.gap ≤ |u Z| ∨
    ∃ n : L.Line (L.hilum P) (L.hilum P), Stamp q P n ∧
      ∃ f : L.Line (L.hilum P) B, ∀ b ∈ Set.Ioo q.lo q.hi,
        (L.pier m).price.readIm u b (c.drive n ≫ c.drive f ≫ t) ≤ -q.gap

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
