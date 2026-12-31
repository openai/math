module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library.Punctual
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Brittle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Recovery

/-!
# Compact comparison API

Combines the cell, amplification, GC comparison and system
cohomology for albums.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

def Album.Library.CellReady {E : Point} {W : Nominal E.R} {B : Album W}
    (L : B.Library) (b : ℕ → ℝ) (p : ℕ) : Prop :=
  ∀ {S : Finset VPlace} {h} (c : Scene S h) {M : Coef} {a : Dye M} (g : a.Good S),
    a.Tate p 1 → ∃ s : Cello.Scope (L.compact c g).extend, Cello.Brittle s b h

class FilmAPI : Prop where
  checked {E : Point} {W : Nominal E.R} (B : Album W) (L : B.Library) (b : ℕ → ℝ) :
    W.Scale → B.Sky → (∀ i, 0 < b i) → L.Book → L.Cubes b →
    B.Checked b
  benchmark {E : Point} {W : Nominal E.R} (B : Album W) (L : B.Library)
    (b : ℕ → ℝ) (p : ℕ) :
    W.Scale → B.Sky → (∀ i, 0 < b i) → L.Book → L.Cubes b →
    Stock b → B.RecoversArcs → p.Prime → L.Punctual p → L.CellReady b p →
    B.Benchmark p

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
