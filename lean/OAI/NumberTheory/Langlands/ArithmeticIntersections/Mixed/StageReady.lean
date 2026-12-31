module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageRelease
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DuoMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord

/-!
# Ready-to-use stages in actual trimmed power
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Geometry.Langlands

open Arith First

structure Wide (D : Base) [D.Regular] [Full D.R] : Prop where
  ribbon : ∃ I : Ribbon D.R.B, I.Valid
  release : Release D
  duo {K : GField} {x : Hub D.R} {w : ℝ} {s : Spindle D.R} {I : Ribbon D.R.B} :
    0 < w → x.Works D.pal (.Iic K) 1 w → s.Valid D.pal Set.univ 1 → I.Valid →
    ∃ Y Z : D.R.Bundle, Bead Y ∧ Bead Z ∧
      DuoMatches x K w I ((s.zoom 0 Y).zoom 0 Z)

section

variable [HaveSun] [Fire] [RecognitionAPI.{0}]
  {B : Base} [B.Valid] {D : Base} [D.Regular] [Full D.R]

def Glow {o : OrdFrame} {T : PlaceTower} {C : GField → ℝ} {N : Sky o.kit B.R}
    [N.Good] (r : Base.Relay dockU (fun _ => B) D)
    (P : Plate N T C) (G : GLift N) (k : ℕ) (m : o.Axes) (W : o.Width) : Prop :=
  P.machine.Full ∧ ∃ A : Register P G r k m W,
    A.Valid (m.r (T.K k))⁻¹ ∧ Shines D P.machine k m W A.Y A.pair

def StageReady (r : Base.Relay dockU (fun _ => B) D) : Prop :=
  ∀ {o : OrdFrame} {T C} {N : Sky o.kit B.R}
    [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good] (k m W),
    0 < m.ρ → 0 < W.w → Glow r P G k m W

theorem StageReady.ordinary {r : Base.Relay dockU (fun _ => B) D} (h : StageReady r)
    {o : OrdFrame} {T C} {L : BX.Ordinary B T C o} (g : L.Correct) (k : ℕ) (w : ℝ)
    (hw : 0 < w) :
    ∃ (W : o.Width), W.w = w ∧
      ∃ _ : L.sky.Good, Glow r ⟨L.screen, g.screen⟩ L.lift k o.stdAxes W := by
  have := g.lift
  have := L.lift.blue
  have := g.mirror
  obtain ⟨W,rfl⟩ : ∃ W : o.Width, W.w = w := ⟨_, OrdFrame.width_w hw.le⟩
  exact ⟨W,rfl,inferInstance,h _ _ k _ W one_pos hw⟩

def ReadyStatement : Prop :=
  ∀ B : Base, ∀ [B.Valid],
    ∃ D : Base, ∃ _ : D.Regular, ∃ _ : Full D.R, ∃ r : Base.Relay dockU (fun _ => B) D,
      LiteralPower r ∧ D.R.Trimmed ∧ Wide D ∧ StageReady r

end

def Stagebook : Prop :=
  ∃ _ : HaveSun, ∃ _ : Fire, ∃ _ : RecognitionAPI.{0}, ReadyStatement

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
