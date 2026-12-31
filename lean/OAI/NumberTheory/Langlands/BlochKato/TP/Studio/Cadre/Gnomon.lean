module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe

/-!
# Globe actions on a Cadre
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

structure Gnomon (D : Cadre K) (G : ℕ → Globe) where
  run (i : ℕ) (U : Coef) : (G i).S →+* Module.End D.E.R (D.M U)
  pays (i U s p) (h : (G i).pays s p) (d) :
    D.X U d ≤ (D.X U (d + Finsupp.single i (Pole.pin K p))).comap (run i U s)
  natural (i) {U V : Coef} (s) (f : U →+ V) :
    (D.map f).comp (run i U s) = (run i V s).comp (D.map f)
  comm (i j : ℕ) (hid : i ≠ j) (U s t) : Commute (run i U s) (run j U t)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
