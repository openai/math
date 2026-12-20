module

public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const

/-! # Identifying Duo rectangles with rectangles in a loom -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo
open Sheet Cones Finset

variable {W : Coh} {Λ : Type} {d : ℕ}

/-- Dual rectangles realize the finite product of given primal packets. -/
structure Represents (W : Coh) (E : W.C.Ob)
    (r : Sites d Λ → Depth d → W.G.Back.Cut)
    (p : Fin d → Λ → ℝ → W.G.Cut) : Prop where
  le (i g t) : p i g t ≤ (W.η.ob E).full
  rect (g y) : r g y =
    fmeet (W.H E).full univ (fun i => (W.η.ob E).perp (p i (g i) (y i)))

/-- A realization of loom rectangles; pair indices `i : Fin d` correspond
to vertical axes `y i` and horizontal axes `z i`. -/
structure Link (V : Vt W d Λ) (H : Hz W d Λ)
    (l : Loom W Λ) (y z : Fin d → ℕ) : Prop where
  rf : V.D.Y = l.R
  hz : H.E = l.Z
  y_inj : Function.Injective y
  z_inj : Function.Injective z
  horiz : Represents W H.E H.rect (fun i => l.packZ (z i))
  vert (B w) : Represents W (V.D.S B w) (fun g x => V.rect g x B w)
    (fun i => l.packY (y i) B w)

/-- The dictionary for C14 consumers. No cone theorems among
its prerequisites. -/
class API : Prop where
  rect {W : Coh} [W.Here] {Λ : Type} {d : ℕ}
    {V : Vt W d Λ} {H : Hz W d Λ} {l : Loom W Λ} {y z : Fin d → ℕ}
    (hv : V.Good) (hh : H.Good) (h : Link V H l y z)
    (B : Box) (w : ℝ) (p : Pairing Λ) (s : Finset ℕ)
    (hs : s = univ.image y) (hp : ∀ i, p.j (y i) = z i)
    (r : Grant Λ) (hr : r.b ≤ B) :
    (W.η.ob (l.obj B w)).perp ((l.net B w).rect p s r) =
      V.raised (r.g ∘ y) (r.y ∘ y) r.b B w *
      H.rect (fun i => p.tag (y i) (r.g (y i))) (r.z ∘ y)
  cone {W : Coh} [W.Here] {Λ : Type} [AddCommGroup Λ] {d : ℕ}
    {V : Vt W d Λ} {H : Hz W d Λ} {l : Loom W Λ} {y z : Fin d → ℕ}
    (hv : V.Good) (hh : H.Good) (h : Link V H l y z)
    (B : Box) (w : ℝ) (p : Pairing Λ) (s : Finset ℕ)
    (hs : s = univ.image y) (hp : ∀ i, p.j (y i) = z i)
    (g : Sites d Λ) (hg : ∀ i r, p.tag (y i) r = r + g i) (e k : ℝ) :
    (W.η.ob (l.obj B w)).perp ((l.net B w).cone B p (.const s e k)) =
      Duo.cone V H g e k B w
  sheetwise {W : Coh} [W.Here] {Λ : Type} [AddCommGroup Λ] {d : ℕ}
    {V : Vt W d Λ} {H : Hz W d Λ}
    (hv : V.Good) (hh : H.Good) (g : Sites d Λ) (e k : ℝ) :
    (V.D.extend H.E).Sheetwise (Duo.cone V H g e k)

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
