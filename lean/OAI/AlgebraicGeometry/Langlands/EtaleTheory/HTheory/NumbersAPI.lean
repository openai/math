module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Kernel
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.EtaleLaws

/-!
# API: comparison of characteristic numbers

Characteristic numbers. In fact we need on
products the *external* integral, as that matches the composition trace
directly.

Alongside is the separate construction/justification of Chern characters
via resolution for cycle inputs; this is orthogonal to
independence-of-ℓ.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R S : Type} [Field K] [Field R] [Field S] [CharZero R] [CharZero S]

def EqualNumbers (T : HTheory K R) (U : HTheory K S) : Prop :=
  ∀ {X Y Z : Over (spec K)} {d d' : ℕ},
    SPD X d → SPD Y d' → SPD Z (d+d') →
    ∀ {l : Z ⟶ X} {r : Z ⟶ Y}, IsPullback l.left r.left X.hom Y.hom →
    ∀ {V W : QC Z.left} {m n : ℕ}, V.HasRank m → W.HasRank n →
    ∀ {a b : ℕ}, a+b=d+d' →
      ∃ q : ℚ,
        T.external l r d d' _ ((T.H Z).cup rfl (T.ch Z V m a) (T.ch Z W n b)) = q ∧
        U.external l r d d' _ ((U.H Z).cup rfl (U.ch Z V m a) (U.ch Z W n b)) = q

class FrontAPI : Prop where
  closed (K : Type) [Field K] [IsAlgClosed K] : HasFronts K
  zero (K : Type) [Field K] [CharZero K] : HasFronts K



class NumbersAPI : Prop where
  numerical {K R : Type} [Field K] [Field R] [IsAlgClosed K] [CharZero R] :
    HasResolutions K → ∀ (T : HTheory K R), T.EtaleLaws → T.Numerical
  equal {K R S : Type} [Field K] [Field R] [Field S] [IsAlgClosed K]
    [CharZero R] [CharZero S] :
    HasResolutions K → ∀ (T : HTheory K R) (U : HTheory K S),
      T.EtaleLaws → U.EtaleLaws → T.EqualNumbers U

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
