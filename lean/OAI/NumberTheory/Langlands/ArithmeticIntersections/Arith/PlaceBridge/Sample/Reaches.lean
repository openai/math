module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

/-!
# Transport of evaluated system points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample

open Filter

variable [LMS.RevalueAPI.{0}]
  {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {br : PlaceBridge p v w} {e : w.Eval} (s : br.Sample e)
  {A : ∀ i, Row (R i).B} {B : Row S.B}

local notation "J" => Σ i, Place.Eval (v i)

/-- Convergence via a bridge and a sample over component evaluations.
For every accuracy we can be simultaneously approximated in the
LMS metric by ordinary lattices passing through a fixed window. -/
def Reaches (q : Bridge p (fun i => (A i).bdl) B.bdl)
    (x : ∀ j : J, j.2.system (A j.1)) (y : e.system B) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (a b : ℝ) (X : ∀ i, Sb ((v i).reduce a b (A i).bdl.obj)),
      a ≤ b ∧
      (∀ᶠ j in s.V.f,
        dist (x j) (j.2.pt ((v j.1).grow a b (A j.1).bdl (X j.1))) < ε) ∧
      dist y (e.pt (w.grow a b B.bdl (br.win q a b X))) < ε

theorem reaches_grow (q : Bridge p (fun i => (A i).bdl) B.bdl)
    {a b} (h : a ≤ b)
    (X : ∀ i, Sb ((v i).reduce a b (A i).bdl.obj)) :
    s.Reaches (A := A) (B := B) q
      (fun j => j.2.pt ((v j.1).grow a b (A j.1).bdl (X j.1)))
      (e.pt (w.grow a b B.bdl (br.win q a b X))) := by
  intro ε hε
  exact ⟨a, b, X, h, .of_forall fun j => by simpa, by simpa⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample
