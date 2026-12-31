module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rosette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish.Reset
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Gilt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Catch
import OAI.NumberTheory.Langlands.Price.Display

/-! # Carrying a wick up an inclusion -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac


open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}

namespace Shell

variable [TowLaw] [RosetteLaw] {p : L.years.Buttons} {u : (L.pier m).Rate}


abbrev raise (h : Shell g L.years L.U m) {n : L.Officers} (r : Recipe L.U (L.years.lamp n) M) :
    Shell g L.years L.U n :=
  ⟨h.cfg, r⟩

variable {n : L.Officers} {r : Recipe L.U (L.years.lamp n) M}
    {u' : (L.pier n).Rate}

theorem wick_raise (w : h.Polish p u) (w' : (h.raise r).Polish p u')
    (b : Gear.Board w.listed w'.listed)
    (k : Pass (L.pier m).price u (L.pier n).price u' b.arr.Y.h)
    {v v' a} (d : h.Strung v a) (d' : (h.raise r).Strung v' a)
    (dv : v.grain = v'.grain) (q : Sirocco) (P : K) :
    h.Wick u q P ↔ (h.raise r).Wick u' q P := by
  obtain ⟨l⟩ := w.toPlaced.carve d
  obtain ⟨l'⟩ := w'.toPlaced.carve d'
  rw [w.reset d l, w'.reset d' l']
  have det : Rod.Detects b.arr.Y := by
    let := (display k).reflectsIsomorphisms
    exact fun _ _ f _ => isIso_of_reflects_iso f b.arr.Y.h
  have c := (RosetteLaw.rosette w.listed g.Ω d.moon).slide b det l l' dv g.Ω
  apply lacquer w w' _ _ k
  exact Rod.slide (y := o.yard g) (carve l).live (carve l').live b.arr.Y _ _
    (Rod.Chord.row _ _ c w'.wind)

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
