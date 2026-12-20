module

public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Link

/-! # Cone capabilities for active lifting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo

open Sheet Cones Real

variable {W : Coh} {Λ : Type} [AddCommGroup Λ] {d : ℕ}

/-- Two capabilities for a cone at fixed threshold and offset. `a` and `b`
are vertical and horizontal widths. -/
structure Advances (V : Vt W d Λ) (H : Hz W d Λ) (g : Sites d Λ)
    (a b e k : ℝ) (B : Box) (w : ℝ) : Prop where
  /-- Vertical lift with depth drop. -/
  drop (r : Sites d Λ) {x y : Depth d} {s : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s)
    (small : ∀ i, x i ≤ a/1000)
    (margin : ∀ t ∈ B.cell.closed, (∑ i, y i) + exp t.1 * s < e - k*t.2)
    (U : W.G.Back.Cut)
    (main : cone V H g e k B w ≤ U)
    (lower : ∀ z : Depth d, 0 ≤ z → z ≤ x → (∑ i, z i) + s ≤ ∑ i, x i →
      V.rect r z B w * (W.H H.E).full ≤ U) :
    V.rect r x B w * H.rect (r+g) y ≤ U
  /-- Generate using a fine vertical mesh of sites with slightly
  enlarged total width. -/
  cover (S : Finset Λ) (δ u : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ a)
    (full : ∀ t ∈ B.cc, exp t * a + b < exp t * (S.card * δ))
    (small : ∀ t ∈ B.cc, 10 * exp t * (d * δ) < u)
    (margin : ∀ t ∈ B.cc, u < cap a b t / 100)
    (U : W.G.Back.Cut) (h : ∀ (A : Box) (r : Sites d Λ) (y : Depth d),
      A ≤ B → (∀ i, r i ∈ S) → 0 ≤ y → (∑ i, y i) ≤ e - k*A.h + u →
      V.raised r (fun _ => δ) A B w * H.rect (r+g) y ≤ U) :
    cone V H g e k B w ≤ U

class Advance : Prop where
  show_advances {W : Coh} [W.Here] {Λ : Type} [AddCommGroup Λ] [Infinite Λ] {d : ℕ}
    {V : Vt W d Λ} {H : Hz W d Λ} {l : Loom W Λ} {y z : Fin d → ℕ}
    (hd : 0 < d) (hv : V.Good) (hh : H.Good) (h : Link V H l y z)
    {B : Box} {w : ℝ} {p : Pairing Λ} {sh : Shape} {m : ℝ}
    (law : (l.net B w).Law B sh OAI.NumberTheory.HeckeWeil.AR.len m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : p.s = Finset.univ.image y)
    (hj : ∀ i, p.j (y i) = z i)
    (hy : ∀ i, sh.a (y i) = a)
    (hz : ∀ i, sh.c (z i) = b)
    (g : Sites d Λ) (hg : ∀ i r, p.tag (y i) r = r + g i)
    {e k : ℝ} (he : 0 < e) (hk : B.nuHi ≤ k)
    (small : ∀ t ∈ B.cc, e < cap a b t / 100) :
    Advances V H g a b e k B w

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
