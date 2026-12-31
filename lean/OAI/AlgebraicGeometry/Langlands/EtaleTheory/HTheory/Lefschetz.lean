module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KPower
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Output interface for Lefschetz trace and PD companion weights

For an endomorphism g factoring through absolute pⁿ-power with n positive,
the fixed point count will equal the alternating trace; if the map after
pⁿ-power is an isomorphism, each eigenvalue has a companion in complementary
degree. No restriction on connectedness.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R)

abbrev FixedPts {X : Over (spec K)} (g : X ⟶ X) :=
  {x : basePt K ⟶ X // x ≫ g = x}

def Covers (X : Over (spec K)) (s : Finset ℕ) : Prop :=
  ∀ i, i ∉ s → Subsingleton (T.H X i)

structure Formula {X : Over (spec K)} (g : X ⟶ X) : Prop where
  finite : Finite (FixedPts g)
  eq {s} (hs : T.Covers X s) :
    ∑ i ∈ s, (-1 : R)^i * LinearMap.trace R (T.H X i) (T.pull g i) = Nat.card (FixedPts g)

def Reciprocal {X : Over (spec K)} (g : X ⟶ X) (q : ℕ) : Prop :=
  ∀ ⦃L : Type⦄ [Field L] [Algebra R L] ⦃i : ℕ⦄ ⦃a : L⦄,
    Module.End.HasEigenvalue ((T.pull g i).baseChange L) a →
    ∃ d j b, i + j = 2*d ∧ Module.End.HasEigenvalue ((T.pull g j).baseChange L) b ∧
      a*b = (q : L)^d

structure Lefschetz (X : Over (spec K)) : Prop where
  finite (i) : Module.Finite R (T.H X i)
  bounded : ∃ s, T.Covers X s
  formula {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
    {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) (hg : g.left = hp.power n ≫ h) :
    T.Formula g
  reciprocal {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
    {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) [IsIso h] (hg : g.left = hp.power n ≫ h) :
    T.Reciprocal g (p^n)

class LefschetzAPI : Prop where
  lefschetz {K R : Type} [Field K] [IsAlgClosed K] [Field R] [CharZero R]
    {T : HTheory K R} (h : T.EtaleLaws) (res : HasResolutions K)
    {X} (hX : SP X) :
    T.Lefschetz X

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
