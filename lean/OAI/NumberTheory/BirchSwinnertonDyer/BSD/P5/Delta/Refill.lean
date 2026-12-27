module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BSDDepthGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Control

/-!
# Input format at a good prime

For the kernel system on analytic depth sequences, we ask for
a literal lower bound on depth push as in the recurrence and
depth-preserving shrink splits.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open Depth P4 Rope CategoryTheory

variable {C O : Type*} [Category C] [Preadditive C]

/-- A literal lower bound for depth movement: output depth is bounded
below by `exp(d) * input depth - c` on nonzero entries. -/
def Push {X Y : DSeq C} (d c : ℝ) (A : Mat X Y) : Prop :=
  ∀ i j, A i j ≠ 0 → Real.exp d * X.d j ≤ Y.d i + c

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {P : Config}

def Chute (X : Sys P S.Cat) (W : Set P3.Stars.Window) (c : ℝ) : Prop :=
  ∀ {a b} (e : Step P a b), (a.center ≠ b.center → b.wind a.center ∈ W) →
    Push e.lo (c * e.changes) (X.step e).mat

/-- Depth movement of recurrence steps. -/
structure Pushes (X : Sys P S.Cat) : Prop where
  nonneg (a) : (X.obj a).seq.Nonneg
  chute (W) : Set.Finite W → ∃ c, 0 ≤ c ∧ Chute X W c

/-- Hypotheses for renewal. -/
structure Renewable (K : Sys P S.Cat) : Prop where
  laws : K.Laws
  pushes : Pushes K
  cut (a s) : (K.cut a s).mat.Nondec
  split {a b : Test P} (e : a.Shrink b) :
    ∃ f : K.obj b ⟶ K.obj a, f.mat.Nondec ∧ f ≫ K.arr e.le = 𝟙 _

def Respectful {K : Sys P S.Cat} (f : K ⟶ K) : Prop :=
  ∀ a, (f.app a).mat.Nondec

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
