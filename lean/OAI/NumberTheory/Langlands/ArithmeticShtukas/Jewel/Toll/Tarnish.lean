module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Origin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rosette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Lasso
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish.Reset

/-! # The last stop: passage through the thin gate -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M}

namespace Toll

open Shell

variable {x : Plan s} (g)

abbrev isle (x : Plan s) : Isle s := ⟨x.g, x.seed, x.V⟩

abbrev crest (z : Chart x) := { z with p := g.course }

abbrev lock (z : Chart x) : Lock ((isle x).yard g) := cove (crest g z)

variable [TowLaw] [RosetteLaw] {g} {z : Chart x} {k : x.Helm}
  {h : Shell g x.base x.y z.m}
  {h' : Shell g (lock g z).years (lock g z).U (mast (crest g z))}

theorem through {p p' u} (w : h.Placed p) (w' : h'.Polish p' u)
    (r : Receives x) (small : g.r < 1 / 8)
    (b : Gear.Fly w.listed w'.listed k.thin)
    (det : Rod.Detects ((crest g z).thin k))
    {v v' a e} (d : h.Strung v a) (d' : h'.Strung v' (Rod.aft a))
    (o : h.Origin v e) (o' : h'.Origin v' (echoGrain x.tide.thin.base e))
    {q P} (lit : h'.Wick u q P) (live : (crest g z).Live (Rod.mastFlag a)) :
    Tow (cox live) ∧ ¬ Shelter k live u q P := by
  obtain ⟨l⟩ := w.carve d
  obtain ⟨l'⟩ := w'.toPlaced.carve d'
  obtain ⟨light, dark⟩ := (w'.reset d' l' q P).mp lit
  have c := (RosetteLaw.rosette w.listed g.Ω d.moon).fly b det l l' e o o' g.Ω
  have cap := Rod.captured (crest g z) k r live (carve l).view (carve l').view c
  exact ⟨w'.tow _, fun safe =>
    safe _ ⟨_, small, light.1 (neg_lt_neg small), light.2⟩ cap dark⟩

end Toll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
