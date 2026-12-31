module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Lock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pass

/-! # Comparing two carrier arrows with a common wire-source -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

def Pocket (L : Lock y) (r : Thread.Coast L.years.waters) : Prop :=
  ∀ᶠ i in L.U.f, s.D.S.Tiny (r i) ∧ r i ≤ y.region

abbrev Pocket.inlet {r} (h : Pocket L r) : L.years.Sounding L.U r :=
  h.mono fun _ h => h.2

abbrev Pilot.on (c : Pilot m) {r} (h : Pocket L r) :=
  c.live.littoral y.p.c h.inlet

variable {m' : L.Officers}
    (c : Pilot m) (d : Pilot m')
    (F : (L.pier m).C.Obj ⥤ (L.pier m').C.Obj)

/-- A joint on each tiny pocket (using a fresh vacancy if necessary).
This does not include changing the wire-source. -/
def Spans {B : L.Wire} {Z : (L.pier m).C.Obj} {Z' : (L.pier m').C.Obj}
    (t : c.seat B ⟶ Z) (t' : d.seat B ⟶ Z') : Prop :=
  ∀ r, ∀ h : Pocket L r, ∃ (e : (c.on h).post F ≅ d.on h)
    (z : F.obj Z ≅ Z'), F.map t ≫ z.hom = e.hom.app B ≫ t'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
