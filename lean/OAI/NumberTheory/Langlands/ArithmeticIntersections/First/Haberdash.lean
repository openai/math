module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationMount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Tailor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.DryLower

/-!
# Mount with prescribed rank adjustments
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands
open Arith Search

@[expose]
def Register.Dry [HaveSun] [Fire] [RecognitionAPI.{0}]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    {P : Plate N T C} {G : GLift N}
    {D : Base} [Full D.R]
    {r : Base.Relay dockU (fun _ => B) D}
    {k : ℕ} {m : o.Axes} {W : o.Width} (A : Register P G r k m W) : Prop :=
  ∀ {f : Score2 (P.machine.Slab (T.K k) m W)} {g}, A.pair.rel f.toScore g →
    DryLower dockU A.c (fun i => (G.flag (A.t i) (face P f)).toScore) g

class HaberdashAPI : Prop where
  mount [HaveSun] [Fire] [RecognitionAPI.{0}] {B : Base} [B.Valid]
      {o : OrdFrame} {T C} {N : Sky o.kit B.R}
      [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good]
      (k : ℕ) {m : o.Axes} {W : o.Width} {ratio : ℝ} :
    0 < m.ρ → 0 < W.w → 0 < ratio →
      Mount P G k m W ratio ∧
      ∀ (D : Base) [D.R.Full] (r : Base.Relay dockU (fun _ => B) D) [r.p.T.IsDense],
        ∀ τ, Tailor τ → ∃ A : Register P G r k m W, A.Valid ratio ∧ A.Dry ∧
          ∀ i, Tagged (A.c i) τ (ratio * den (P.machine.Slab (T.K k) m W))

lemma HaberdashAPI.mountAPI [HaberdashAPI] : MountAPI where
  mount P G _ k _ _ _ hm hw hr := (mount P G k hm hw hr).1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
