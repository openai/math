module
public import OAI.NumberTheory.RankCircuits.HX.Obs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

/-- Timeline, change of scale, and monetary unit for Portal. -/
structure Tune (G L : Scale) where
  le : L ≤ G
  unit : G.R
  pos : 0 < unit
  total : G.R
  total_pos : 0 < total
  idx : NSA.Obj.{0}
  [small : G.Small idx]

attribute [instance] Tune.small
attribute [trop_trigger Tune.unit] Tune.pos

variable {G L : Scale}

namespace Tune

variable (t : Tune G L)

abbrev obs : Obs G := ⟨L, t.le, t.total, t.total_pos⟩

def Span (x : G.R) (y : L.R) : Prop :=
  (x / t.unit).val =ₐ[L.v] y.val

/-- No change of unit. -/
def Fix (_t : Tune G L) (x : G.R) (y : L.R) : Prop :=
  x.val =ₐ[L.v] y.val

theorem zero : t.Span 0 0 := by unfold Span; rtrop

variable {t} {x x' : G.R} {y y' : L.R}

theorem Span.add (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x+x') (y+y') := by
  unfold Span at *
  rw [add_div]
  have : G.Mod L.v := t.le
  rtrop

theorem Span.sub (h : t.Span x y) (k : t.Span x' y') :
    t.Span (x-x') (y-y') := by
  unfold Span at *
  rw [sub_div]
  have : G.Mod L.v := t.le
  rtrop

end Tune
