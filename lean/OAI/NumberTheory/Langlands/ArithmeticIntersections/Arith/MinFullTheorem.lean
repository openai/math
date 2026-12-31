module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Envelopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Survival
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun

/-!
# `realization:En:min` — standalone minimization

Supporting theorem. Statement for all ambient categories, and all the
ordinary full inputs (via tilted compatibility).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

structure EnMin : Prop where
  sun : HaveSun
  tilt : HaveTiltTrick

  minimizes [HaveSun] {R : Arith} [R.Ambient]
    {V : Type} (p : V → R.Place)
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good] :
    (∀ i, Sampled (p i)) ∧ (minSetup s).Optimal (ballot s)

  extends_to [HaveSun] {R : Arith} [R.Ambient]
    {V : Type} (p : V → R.Place)
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (s : ∀ i, Specialization (p i)) [∀ i, (s i).Good]
    (A : Row R.B) (ha : A.bdl.Neutral)
    {S : Arith} [S.Ambient] (m : Map R S) (hm : m.Strong)
    (u : ∀ i, Specialization (m.place (p i))) [∀ i, (u i).Good] :
    (Pairwise fun i j => (m.place (p i)).Coprime (m.place (p j))) ∧
    (m.bundleR.row A).bdl.Neutral ∧
    (minSetup s).Protects (minSetup u) (m.liftRef s u A)

theorem enMin_of (sun : HaveSun) (tilt : HaveTiltTrick) (eval : EvalRank) : EnMin where
  sun := sun
  tilt := tilt
  minimizes _ hp s := optimal s hp
  extends_to := by
    intro _ R _ V _ hp s _ A ha S _ m hm u _
    exact Map.survival m hm hp s u A ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
