module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Alarm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Storm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Hitch

/-! # The thin crossing into a lock -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

abbrev squall {q : Budget} (v : q.Valid) : Sirocco :=
  ⟨q.α, v.res.2.1.le, q.δ * q.α, q.lo, q.hi⟩

variable {x : Plan s} (z : Chart x)

abbrev yard : Yard s := ⟨x.g, x.seed, x.V, z.p⟩

abbrev cove : Lock (yard z) :=
  ⟨x.tide.Slow, x.tide.slow, fun i => x.width i.2⟩

abbrev mast : (cove z).Officers := z.m.slow

variable {z} {h : x.Helm} {a : x.Flag}

abbrev cox (l : z.Live a) : Pilot (mast z) :=
  ⟨a.slow, l.slow⟩

/-- A carrier has come through the Thin gate, allowing a hitch on arrival. -/
def Captured (h : x.Helm) (l : z.Live a)
    {B : (cove z).Wire} {Z : z.slow.C.Obj}
    (t : (cox l).seat B ⟶ Z) : Prop :=
  ∃ (g : z.Gust h) (A : x.Cargo) (Y : z.base.C.Obj)
    (v : l.base.obj A.base ⟶ Y)
    (i : (cox l).seat A.slow ≅ (cox l).seat B)
    (j : (z.thin h).obj Y ≅ Z),
      Hitch (cox l).live.run A.slow B i ∧
      g.launch l A v ≫ j.hom = i.hom ≫ t

/-- Narrow charge chamber. -/
def Lit (z : Chart x) (Z : z.slow.C.Obj) : Prop :=
  ∃ b < 1 / 8, z.slow.price.Ioc (-(1 / 8)) b Z

/-- Safe entry. -/
def Shelter (h : x.Helm) (l : z.Live a) (u : z.slow.Rate)
    (q : Sirocco) (P : K) : Prop :=
  ∀ ⦃B : (cove z).Wire⦄ ⦃Z : z.slow.C.Obj⦄ (t : (cox l).seat B ⟶ Z),
    Lit z Z → Captured h l t → ¬ Storm q P (cox l) u t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
