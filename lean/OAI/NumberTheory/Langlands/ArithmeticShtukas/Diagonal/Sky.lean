module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Weather
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Day
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow

/-!
# The active vertical sky

A specification layer for vertical diagonal specialization, independent
of prime choices or angle filters. See `Stage` for the underlying angle
stage with its through environment. `Sky s G H` adds the comparison data:

* `w`: specialization in from G and embedding on H
* `floor`: horizontal rows from H
* `exp`: expansion, repeating the angle
* `Desc`: a description device compatible with expansion
  (further compatibilities are specified for readings over a sky).

All in V orientation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  (s : Stage σ S) (G H : Stock K S)

/-- Description of an active cut: at each angle, a `G`-cut on doubled
wires; specialize to a window, then project onto second summand. -/
abbrev Script (X : s.D.N) :=
  ∀ i : s.I, Sb (G.F (bip (s.atAngle i X) (s.atAngle i X)))

structure Sky where
  w : Weather G H s.D s.root
  floor : s.Floor H.F
  exp : s.Repeat
  Desc (d : ℝ) (X : s.D.N) (a : Sb (s.D.W.eval d X)) (code : Script s G X) : Prop

namespace Sky

variable {s G H} (g : Sky s G H)

/-- Repeat expanding the store. -/
def region {s : Stage σ S} (r : s.I → S.Region) :
    (s.U.brew fun _ => s.D).S.Region :=
  s.U.cls fun i => s.U.cls fun _ => r i

structure Laws (t : Tie G H) : Prop where
  weather : g.w.Laws t
  long : g.w.Long
  move (m) : g.w.Move m (s.U.cls fun _ => m)
  support (a) : g.w.Supports a (s.U.cls fun _ => a)
  floor : g.floor.Laws H.stored
  fixed {d} (hd : 0 < d) {X Y} (f : H.arr X Y) :
    (g.w.hor hd).map f = s.D.W.coeff (g.floor.fixed f) d
  carries (r : s.I → S.Region) :
    g.exp.ex.Carries (s.U.cls r) (region (s := s) r)
  respects : g.exp.Respects g.floor
  coverage (d : ℝ) (X : s.D.N) (a : Sb (s.D.W.eval d X)) :
    ∃ code, g.Desc d X a code
  expand_cut (d : ℝ) {X} (p : Sb (G.F X)) :
    g.exp.ex.sub (g.w.cut d p) =
      s.U.bsub (fun _ => s.D) d (s.spread (s.root X)) (fun _ => g.w.cut d p)
  expand {d X a code} (h : g.Desc d X a code) :
    g.exp.ex.sub a =
      s.U.bsub (fun _ => s.D) d (s.spread X) (fun i =>
        ((s.D.W.eval d).map (s.root.map bip.snd)).push (g.w.cut d (code i)))

/-- Angular slot and graded comparison (JP) available. -/
def Daylight : Prop :=
  ∀ d t : ℝ, 0 < d → d < t → ∃ j : s.Day t, j.Laws d ∧ j.Horizontal g.floor ∧ j.Extracts g.exp

end Sky

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
