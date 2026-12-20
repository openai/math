module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.MotionCompression
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassFrame

/-!
# Compare motions

A subframe between initial classes gives an h¹ comparison between
terminal classes (measured on the thickened curve). To see this:

* Replace the terminal class by its anchored version. Both are suitably
  bounded with matching Euler characteristics, to which we can apply
  degree shift.
* By definition of anchoring, the resulting h² is an h² of the original
  class tensored by a neutral bonus depending only on the motion type and
  the twists.
* Apply subframe comparison after this bonus.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Surf Scheme Scheme.TC

variable {k : Type} [Field k] {d q : ℕ} {B : Board k d q}
    [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {r : ℕ} {T : B.Tilt r}
    {J : Type} [Fintype J] {G : Warp J q}
    {b c d' : ℤ} {n : ℕ} {t : ℤ}
    (h : B.Sync T.hom) (o : T.Over) (sh : B.Shift b n t)
    (comp : B.Compress T c) (lim : d' + Fintype.card J*c ≤ b)
include h o sh comp lim

private lemma transfer {A D : B.X.TC}
    (m : B.Motion G T.hom A D) (bd : A.Bound B.F.H (r*d')) :
    B.hD n (D * tag B.F.H t) 1 =
      (A * B.bonus G T.hom * tag B.F.H (r*(t-n))).h B.π 2 := by
  have ma := motion_anchored T.tcFinite G bd.neutral
  have e := ((m.tag (t-n)).euler h o).trans ((ma.tag (t-n)).euler h o).symm
  rw [sh ((comp m bd).mono lim) ((comp ma bd).mono lim) e,
      anchored, ← T.tcFinite.proj, tcMap_tag_pow T.line_H]
  exact o.h_push ((bd.neutral.mul (neutral_bonus T.tcFinite G)).tag ..) _

public lemma hD_compare {A₁ A₂ D₁ D₂ : B.X.TC} {m : ℕ}
    (p : B.Motion G T.hom A₁ D₁) (q' : B.Motion G T.hom A₂ D₂)
    (b₁ : A₁.Bound B.F.H (r*d')) (b₂ : A₂.Bound B.F.H (r*d'))
    (s : A₁.Subframe A₂ m) :
    m * B.hD n (D₂ * tag B.F.H t) 1 ≤ B.hD n (D₁ * tag B.F.H t) 1 := by
  rw [transfer h o sh comp lim p b₁, transfer h o sh comp lim q' b₂]
  exact ((s.mul (neutral_bonus T.tcFinite G)).mul (neutral_tag ..)).h_top B.π
    (d := 2) (by simp [B.surface.dim]) (by decide)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
