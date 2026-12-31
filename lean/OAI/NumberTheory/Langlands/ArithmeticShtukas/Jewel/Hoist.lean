module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Gangway

/-! Rod grip guarantees a slide. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

abbrev seaYard (y : Yard s) := { y with p.c := .direct }

namespace Rod

variable {y : Yard s} {L : Lock (seaYard y)}
  {m m' : L.Officers}
  {a : Aglet L.I}

abbrev pilot (h : Live L.U L.years y.p.F m a) : Pilot m :=
  ⟨skiff a, h⟩

theorem slide (h : Live L.U L.years y.p.F m a) (k : Live L.U L.years y.p.F m' a)
    (θ : (L.pier m).C ⟶ (L.pier m').C)
    {X Y Z W} (t : Strum (seed h X) Z) (u : Strum (seed k Y) W)
    (g : Grip h k θ t u) :
    Slide (pilot h) (pilot k) θ.h (B := X) (B' := Y) t u := by
  obtain ⟨B, p, q, e, z, ph, qh, eq⟩ := g
  refine ⟨B, p, q, ph, qh, fun _ s => ?_⟩
  exact ⟨DG.Graph.Rep.isoPre e s.inlet.incl, z, eq⟩

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
