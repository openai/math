module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel.Bottle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Flight.Fly

/-!
# Simultaneous row and prefix estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

abbrev Title := Fin 2 × (ℕ ⊕ {k : ℕ // 0 < k})

variable {E : Point}

/-- Also exhibit y,z vertex *row* coordinates.
Each coordinate (row or regular-prefix) has an allotted mass
`m`, an iteration factor `t`, and a weight `w` at the solution level.
Here we choose `gust` on regular prefixes for convenience. We
require some slack: we can get all readings simultaneously at
smaller radii at bounded cost, and `m / t` summable.
-/
structure Exhibit (F : Flight E) where
  row : Fin 2 → ℕ → Reel E
  leg (z n) : F.S.Readout (row z n)
  K : ℕ
  M : ℝ
  m : Title → ℝ
  t : Title → ℝ
  wr : Fin 2 → ℕ → ℝ

namespace Exhibit
variable {F : Flight E} (G : Exhibit F)

def showAt (n : Title) : Reel E := n.2.elim (G.row n.1) (fun k => F.Y n.1 k.1)

def post : (n : Title) → F.S.Readout (G.showAt n)
  | (z, .inl n) => G.leg z n
  | (z, .inr k) => F.y z k.1

def w (n : Title) : ℝ := n.2.elim (G.wr n.1) (fun k => gust k.1)

def Portrait (v : Pin) (r : ℝ) (p : ℕ) : Set (F.S.T v).X :=
  {x | ∀ n, G.post n v x ∈ ((G.showAt n).T v).B (r * G.w n / G.t n ^ p)}

structure Opening : Prop where
  flies : F.Laws
  sol : F.S.Splits
  x_price : F.X.Price G.K G.M
  x_split : F.X.Splits
  bottle : F.X.Bottle G.K G.M
  price n : (G.showAt n).Price G.K (G.m n)
  splits n : (G.showAt n).Splits
  stamp n : (G.showAt n).Stamp G.K (G.m n)
  nat n : F.S.Natural (G.showAt n) (G.post n)
  mass n : 0 ≤ G.m n
  tax n : 2 ≤ G.t n
  summable : Summable fun n => G.m n / G.t n
  weight n : 0 < G.w n
  x_mass : 0 ≤ G.M
  bound (r : ℝ) : 0 < r → G.Portrait 0 r 0 ⊆ (F.S.T 0).B r
  separate (s : (F.S.T 0).X) : (∀ z k, 0 < k → F.y z k 0 s = 0) → s = 0
  fat (p : ℕ) : ∃ r, 1 ≤ r ∧ E.h ((F.S.T 0).B 1) (G.Portrait 0 r p) ≠ ⊤

end Exhibit
