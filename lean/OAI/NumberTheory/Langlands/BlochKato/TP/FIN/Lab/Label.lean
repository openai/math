module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Spot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Display

/-!
# Expressing movement on an atlas

Input compatibility condition for a family of tiles on one paid cap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
open Filter
variable {m : Mesh (Torch p) V} (d : Panel p)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kit p ι)

/-- Integral version of the cleared tile matrix. -/
abbrev Tile.cInt {R : Type} [CommRing R] (t : Tile p R) (F : Matrix ι ι R) :=
  (t.T.x (jump p t.u t.q) ^ K.n • (K.up t.q t.b).map t.T.x) * F

structure Sample.Locked (q : Sample p) : Prop where
  l : q.Fixes d.l
  u : q.Fixes d.u
  b : q.Fixes d.b

namespace Spot

variable (s : Spot p V)

def tile : Tile p s.R where
  T := s.T
  d := s.d
  l := d.l s.x.point
  u := d.u s.x.point
  b := d.b s.x.point
  r := d.l s.y.point
  v := d.u s.y.point

structure Lit : Prop where
  x : s.x.Locked d
  y : s.y.Locked d
  good : (s.tile d).Good

/-- `move v w`: v is a lifted source, w the result of movement. -/
def Shows (move : (ι → V) → (ι → V) → Prop) :=
  ∀ᶠ N in atTop, ∀ F, (s.tile d).Marked K N F →
    ∀ v w, move v w → ∀ i,
    s.act (s.T.Z ^ N) (w i) =
      ∑ j, s.act ((s.tile d).cInt K F i j) (v j)

end Spot

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
