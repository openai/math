module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup
public import OAI.NumberTheory.Langlands.LatticeModifications.Temper

/-!
# Restriction of cups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ τ : Type} [Fintype σ] [Fintype τ]
  {d : σ → ℕ} {e : τ → ℕ}
  {s : Lab.Stencil (σ ⊕ τ) F} {l : Lab.Stencil σ F}

open AxisSum

namespace Cup

@[instance_reducible]
def left (a : Cup p m F s (Sum.elim d e)) (l : Lab.Stencil σ F) (y : τ → ℚ) :
    Cup p m F l d where
  ruler := {
    reel := {
      packet := a.ruler.reel.packet ∘ (lineL d e y).obj
      map f := a.ruler.reel.map ((lineL d e y).map f)
    }
    tag := a.ruler.tag ∘ (lineL d e y).obj
  }

namespace Good

variable {a : Cup p m F s (Sum.elim d e)}
  (g : a.Good L) (y : τ → ℚ)
local notation "P" => g.calibrated.pencil
include g

private theorem runs : (a.left l y).ruler.Runs ((p.bow m).edict F L) where
  accepts _ := g.calibrated.accepts _
  go f := g.calibrated.go ((lineL d e y).map f)
  id t := (lineL d e y ⋙ (P).f).map_id t
  comp f k := (lineL d e y ⋙ (P).f).map_comp f k

variable (c : s.EdgeL l y)
include c

/-- Restriction along the right level `y`. -/
theorem left : (a.left l y).Good L where
  calibrated := {
    toRuns := g.runs y
    add := ((P).left y c).add
    rank := ((P).left y c).rank
    label := ((P).left y c).label
    koszul := ((P).left y c).koszul
  }
  passive f := g.passive ((lineL d e y).map f)
  width t := (g.width ((lineL d e y).obj t)).trans (congrArg F.extend (c t.level))

theorem left_pencil :
    (g.left y c).calibrated.pencil = (P).left y c := rfl

end Good
end Cup

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
