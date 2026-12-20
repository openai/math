module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Play
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Focus
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

/-!
# The crossing contradiction

Abstract categorical core of the paired crossing estimate.

Two sides have:
* a vertical bundle pencil and a horizontal bundle;
* pairs of fans with selected rectangles (one per site) at final vertical width;
* a lexicographic cut (`LexCut`) in their reduced product,
  contained in each rectangle at final width.

We allow a crossing from the second to the first: epimorphic natural
transformation of reduced vertical pens respecting the selected
vertical rectangles up to relabeling, through a zone at the current
evaluation. Then it is impossible for the first cut to have very
low codimension *and* the second cut to have very low codimension
*growth*.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Sheet

/-- Pair of fans, with chosen site matches. -/
structure Gaze (C : Sheet) (J : Type) where
  x : J → ℝ → C.Cut
  y : J → ℝ → C.Cut
  mate : J → J
  scale : ℝ

namespace Gaze
variable {C : Sheet} {J : Type}

def rect (G : Gaze C J) (j : J) : C.Cut :=
  G.x j (G.scale / 4) ⊔ G.y (G.mate j) (G.scale / 4)

structure Valid (G : Gaze C J) (A : C.Ob) (w : ℝ) : Prop where
  pos : 0 < G.scale
  fans : CompatibleFans ⊥ A.full (G.scale * w) (G.scale * w) G.x G.y

end Gaze

structure Matchup (T : Tower) (W : Coh) [W.Zonal] [EvalTheory] (J : Type) where
  p : Nat.Primes
  d : ℝ
  ω : (W.place p).Ev
  mid : HMat ℕ
  finish : HMat ℕ

variable {T : Tower} {W : Coh} [W.Zonal] [EvalTheory] {J : Type}

structure Player (m : Matchup T W J) where
  vert : Pen T W.C
  horiz : W.C.Ob
  up : Gaze W.C J
  across : Gaze W.C J
  cut : HMat ℕ → W.C.Cut

namespace Player
variable {m : Matchup T W J} (L H : Player m)

def y : Pen T W.C := L.vert.red (W.place m.p) m.d

def endY : W.C.Ob := L.y.obj m.finish

def z : W.C.Ob := (W.place m.p).red m.d L.horiz

def arena : Pen T W.C := L.y.tensR L.z

def cost (u : HMat ℕ) : ℝ :=
  m.ω.len.gap (L.arena.obj u).full (L.cut u)

structure Plays : Prop where
  end_bundle : W.Bundle (L.vert.obj m.finish)
  horiz_bundle : W.Bundle L.horiz
  horiz_pos : 0 < W.r L.horiz
  up : L.up.Valid L.endY wide
  across : L.across.Valid L.z 100
  lex : L.arena.Lex
  mid : m.mid ∈ L.arena.dom
  finish : m.finish ∈ L.arena.dom
  cut : L.arena.LexCut L.cut
  seen (j) : L.cut m.finish ≤ L.endY.cross L.z (L.up.rect j) (L.across.rect j)

structure Link (f : HMat ℕ → W.C.Arr) : Prop where
  sub : H.y.dom ⊆ L.y.dom
  hom : H.y.HomOn L.y f H.y.dom
  epi {u} : u ∈ H.y.dom → (f u).Epi
  matchRect (j) : ∃ (i : J) (S : Zone m.p), m.ω.focus ∈ S ∧
    (f m.finish ⊚ W.project S H.endY).map (H.up.rect i) ≤ L.up.rect j

/-- Two cheap plays linked. We show this is impossible. -/
structure Clash (f : HMat ℕ → W.C.Arr) (s : ℝ) : Prop where
  duration : 0 < m.d
  gain : m.mid ≤ m.finish
  lo : L.Plays
  hi : H.Plays
  link : L.Link H f
  pos : 0 < s
  final : W.r (L.vert.obj m.finish) = s * (wide : ℝ)^2
  middle : L.cost m.mid ≤ 100000 * m.d * s * W.r L.horiz
  growth : H.cost m.finish - H.cost m.mid ≤ 100000 * m.d * s * W.r H.horiz

end Player
end OAI.NumberTheory.BSD.RADCOM.Paired
