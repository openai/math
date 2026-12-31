module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PowerCopy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationFixed

/-!
# Combined stage release for any simultaneous system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Geometry.Langlands

open Arith First

/-- Works on an actual normalized paired return. Keeping pair laws as well. -/
def Shines (D : Base) [D.Regular] [Full D.R] {o : OrdFrame} {T : PlaceTower}
    (M : Machine o T) (k : ℕ) (m : o.Axes) (W : o.Width)
    (X : D.R.Bundle) (P : ScorePair (M.Slab (T.K k) m W) X.Cut) : Prop :=
  M.Return D k m W (m.r (T.K k))⁻¹ X P ∧
  ∃ E : Reed (T.K k) X.Cut, E.Full 1 W.w ∧
    (M.reed (T.K k) m W).Sync E P ∧
    let x := Hub.ofReed X E
    DiagramOn D x (.Iic (T.K k)) W.w ∧
    ∀ {s : Spindle D.R}, s.Valid D.pal Set.univ 1 → PowerCopy D (T.K k) x W.w s

def Release (D : Base) [D.Regular] [Full D.R] : Prop :=
  ∀ {o : OrdFrame} {T : PlaceTower} {M : Machine o T}, M.Full →
    ∀ {k : ℕ} {m : o.Axes} {W : o.Width}, 0 < m.ρ → 0 < W.w →
      ∀ {X : D.R.Bundle} {P}, M.Return D k m W (m.r (T.K k))⁻¹ X P →
        Shines D M k m W X P

theorem Release.register [HaveSun] [Fire] [RecognitionAPI.{0}]
    {o : OrdFrame} {T : PlaceTower} {B D : Base} [B.Valid] [D.Regular] [Full D.R]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    {P : Plate N T C} {G : GLift N} {r : Base.Relay dockU (fun _ => B) D}
    {k : ℕ} {m : o.Axes} {W : o.Width} {A : Register P G r k m W}
    (t : Release D) (h : P.machine.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (a : A.Valid (m.r (T.K k))⁻¹) : Shines D P.machine k m W A.Y A.pair :=
  t h hm hw a.returns

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
