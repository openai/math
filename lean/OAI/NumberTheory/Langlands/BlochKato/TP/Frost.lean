module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Euler

/-!
# Polished fabrics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open scoped ENNReal

variable {E : Point}

structure _root_.OAI.NumberTheory.Langlands.BlochKato.TP.DC.Polished (X : DC E.R) : Prop extends X.EulerFinite where
  stone (i : ℤ) : E.Stone (X.H i)

namespace Fabric

structure Polished {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    (F : Fabric E.R D) : Prop where
  w (d : D) : (F.w d).cx.Polished
  stone (d : D) : E.Stone (F.W d)
  finite (d : D) : E.length (F.W d) ≠ ∞
  slot {K : Set D} (hK : K.Finite) (hr : F.Reg K) (d : D) : (F.slot K d).Polished

/-- From finiteness only at wide twists, with no construction hypothesis. -/
def FrostTheorem : Prop :=
  ∀ {E : Point} {P S B : Type}
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric E.R (Twist P S)} {t : Bed P S B},
    F.Alit t →
    (∀ d, t.Wide d → E.Stone (F.W d) ∧ E.length (F.W d) ≠ ∞) →
    F.Polished

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
