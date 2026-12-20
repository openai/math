module

public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Cell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14

open Sheet

namespace Duo

abbrev Depth (d : ℕ) := Fin d → ℝ
abbrev Sites (d : ℕ) (Λ : Type) := Fin d → Λ

/-- Vertical rectangle family. -/
structure Vt (W : Coh) (d : ℕ) (Λ : Type) where
  D : Drum W
  rect : Sites d Λ → Depth d → Drum.Thread W

/-- Horizontal rectangle family. -/
structure Hz (W : Coh) (d : ℕ) (Λ : Type) where
  E : W.C.Ob
  rect : Sites d Λ → Depth d → W.G.Back.Cut

variable {W : Coh} {d : ℕ} {Λ : Type}

/-- Well-behaved vertical rectangles. -/
structure Vt.Good [W.Here] (V : Vt W d Λ) : Prop where
  drum : V.D.Good
  mono (r) : Monotone (V.rect r)
  stitched (r x) : ∃ z, V.D.Stitched (V.rect r x) z
  tight (r x) : V.D.Tight (V.rect r x)

/-- Horizontal rectangles lie in the host. -/
structure Hz.Good (H : Hz W d Λ) : Prop where
  reg : W.Register H.E
  le (r x) : H.rect r x ≤ (W.H H.E).full

/-- Vertical rectangle promoted to an outer box. No label constraint. -/
def Vt.raised (V : Vt W d Λ) (r : Sites d Λ) (x : Depth d) (A B : Box) (w : ℝ) :
    W.G.Back.Cut :=
  (V.D.up A B w).map (V.rect r x A w)

/-- Parameters for an allowed generator at threshold e and slope k. -/
structure Allows (e k : ℝ) (A : Box) (x y : Depth d) : Prop where
  vx : 0 ≤ x
  hy : 0 ≤ y
  le : ∀ t ∈ A.cell.closed,
    Real.exp t.1 * (∑ i, x i) + (∑ i, y i) ≤ e - k*t.2

variable [AddCommGroup Λ]

/-- The paired cone, with site matching by offset g. -/
def cone (V : Vt W d Λ) (H : Hz W d Λ) (g : Sites d Λ)
    (e k : ℝ) : Drum.Thread W :=
  fun B w => sSup { u | ∃ A r x y, A ≤ B ∧ Allows e k A x y ∧
    u = V.raised r x A B w * H.rect (r+g) y }

end Duo

namespace Drum

/-- Raw stability/splitting on all boxes; no regularity condition. -/
structure Sheetwise {W : Coh} (D : Drum W) (U : Thread W) : Prop where
  le (B w) : U B w ≤ (W.H (D.S B w)).full
  p (B) {u w : ℝ} : u ≤ w → (D.del D.p B w u).map (U B w) = U B u
  q (B) {u w : ℝ} : u ≤ w → (D.del D.q B w u).map (U B w) = U B u
  up {A B} : A ≤ B → ∀ w, (D.up A B w).map (U A w) ≤ U B w
  split {ι : Type} [Fintype ι] {B : Box} {A : ι → Box} (hA : B.Split A) (w : ℝ) :
    Finset.univ.sup (fun i => (D.up (A i) B w).map (U (A i) w)) = U B w

end Drum
end OAI.NumberTheory.BSD.RADCOM.C14
