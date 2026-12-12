module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
public import OAI.AlgebraicGeometry.ZilberPink.Period.FilteredRank
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp

/-!
# Intertwiners
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open MumfordTate

section
variable {I : Type}

abbrev column (v : I → ℤ) : I → ℂ := Int.cast ∘ v

variable [Fintype I]

abbrev act (C : Matrix I I ℤ) : (I → ℂ) →L[ℂ] (I → ℂ) :=
  (C.map Int.cast).mulVecLin.toContinuousLinearMap

lemma act_eq (C : Matrix I I ℤ) (x : I → ℂ) : act C x = C.map Int.cast *ᵥ x := rfl

lemma act_cast (C : Matrix I I ℤ) (v : I → ℤ) :
    act C (column v) = column (C *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) C v i).symm

end

variable {n : Type} [DecidableEq n] [Fintype n] {e : TensorExpr}
  {C : Matrix (e.idx n) (e.idx n) ℤ} (h : Intertwines n e C)

include h

lemma act_eval (g : GL n ℂ) (x : e.idx n → ℂ) :
    act C ((e.eval g).val *ᵥ x) = (e.eval g).val *ᵥ act C x := by
  rw [act_eq, mulVec_mulVec, h, ← mulVec_mulVec, act_eq]

open NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

open scoped Matrix.Norms.Elementwise

lemma act_pulse (m : Matrix n n ℂ) (x : e.idx n → ℂ) :
    act C (lieAction e m *ᵥ x) = lieAction e m *ᵥ act C x := by
  let l (y : e.idx n → ℂ) : Matrix (e.idx n) (e.idx n) ℂ →L[ℂ] (e.idx n → ℂ) :=
    ((LinearMap.applyₗ y).comp Matrix.toLin'.toLinearMap).toContinuousLinearMap
  have a := MExp.deriv_zero ℂ (lieAction e m)
  apply HasDerivAt.unique
    (((act C).comp (l x)).hasFDerivAt.comp_hasDerivAt _ a)
  refine ((l (act C x)).hasFDerivAt.comp_hasDerivAt _ a).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  have c := act_eval h (cexp (z • m)) x
  rw [eval_cexp, lieAction_smul] at c
  exact c

lemma act_F {M : MHS n} {p x} (hx : x ∈ (M.eval e).F p) :
    act C x ∈ (M.eval e).F p := by
  have m : (M.eval e).IsHom (M.eval e) (C.map Int.cast) :=
    MHS.isHom_iff.mpr ⟨(fun σ _ => Matrix.ext fun _ _ => map_intCast σ _),
      fun t => by rw [MHS.eval_action]; exact h _⟩
  exact m.map_F _ ⟨_,hx,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
