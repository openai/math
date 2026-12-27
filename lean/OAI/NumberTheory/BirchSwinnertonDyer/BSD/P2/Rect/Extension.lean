module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cargo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Initial


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


open SharedCat

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]

variable {A R : Type*} [Ring R] {r : Pole}
  {L : Plot R} {M : Support A R}
  (W : Scalar (RectLayout A Seam r) L M)
  {F : SensorSystem R C} {rk : Rank R}

theorem extend_spare (h : RectLaw W.toScalarCore) (hr : 0 < mass r)
    (f : F.Sound L M rk) (s : ∀ d, SpareInputs W (F.eval d)) :
    ∃ V : Scalar (NullLayout A Seam r) L M,
    Nonempty ((V.restrict rect_le_null).Eqv W) ∧
    NullLaw V ∧ ∀ d, NullOutputs W V (F.eval d) := by
  exact tour W h hr f s (grow _ hr f) (grow _ hr (sound_op f))

theorem extend_pair [Infinite A] (h : RectLaw W.toScalarCore) (hr : 0 < mass r)
    (f : F.Sound L M rk) (s : ∀ d, PairInputs W (F.eval d)) :
    ∃ V : Scalar (NullLayout A Seam r) L M,
    Nonempty ((V.restrict rect_le_null).Eqv W) ∧
    NullLaw V ∧ ∀ d, NullOutputs W V (F.eval d) := by
  exact extend_spare W h hr f (fun d => spareInputs_of_pair h (s d))

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
