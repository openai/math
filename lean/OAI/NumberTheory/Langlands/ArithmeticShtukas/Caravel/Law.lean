module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Fuel

/-! # The Caravel principle -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

/-- With the weather and equipment specified, a discrepancy of the
required size at a marked source is impossible.
-/
structure Law : Prop where
  hush [Serre.Available.{0}] [Wires.ExtensionKit.{0, 0}] [Brew]
    {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
    {s : Stage σ S} [QLinear s.D.C]
    {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
    {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}
    {x : Plan s} {q : Budget} {j : x.Battery}
    {z : Chart x} {a : x.Flag} {f : z.Fees} {h : x.Helm}
    (vq : q.Valid)
    (L : z.Licensed h f a)
    (F : Fuel q j r D b)
    (e : h.Engine r D b)
    (dock : Dock L.live f q.k)
    {g : z.Gust h} {P B : x.Cargo}
    (A : Chart.Alarm q g L.live f.slow P B) : False

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
