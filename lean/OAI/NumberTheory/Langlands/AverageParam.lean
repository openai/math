module

public import OAI.NumberTheory.Langlands.Param.FixedDefs
public import OAI.NumberTheory.Langlands.FRep.Average
import OAI.NumberTheory.Langlands.FRep.FixedHom

/-!
# Compact trace formulas for parameters

Averaging also gives direct compatibility of compact fixed points with passage to
parameters (even for representations which are not semisimple).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Compact

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem FRep.integral_char_inv_mul_char {X Y : FRep ℂ G}
    (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    ∫ g, X.char g⁻¹ * Y.char g ∂haarProb G = X.homDim Y := by
  rw [FRep.homDim_eq_fixedDim_tensor]
  simpa only [FRep.char_tensor, Pi.mul_apply, FRep.char_dual] using
    FRep.integral_char _ (hx.dual.tensor hy)

theorem Param.integral_char_inv_mul_char (P Q : Param G) :
    ∫ g, P.char g⁻¹ * Q.char g ∂haarProb G = P.homDim Q := by
  rw [← P.char_rep, ← Q.char_rep]
  exact FRep.integral_char_inv_mul_char P.isContinuous_rep Q.isContinuous_rep

theorem Param.integral_char (P : Param G) :
    ∫ g, P.char g ∂haarProb G = (1 : Param G).homDim P := by
  simpa only [Param.char_one, Pi.one_apply, one_mul] using
    Param.integral_char_inv_mul_char 1 P

end Compact

theorem Param.fixedDim_eq_integral (P : Param G) (S : Subgroup G)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S] :
    (P.fixedDim S : ℂ) = ∫ x : S, P.char x ∂haarProb S := by
  rw [← P.char_rep]
  exact P.rep.fixedDim_eq_integral S P.isContinuous_rep

theorem Param.char_fixed_eq_integral (P : Param G) (S : Subgroup G)
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [S.Normal] (g : G) :
    (P.fixed S).char g = ∫ x : S, P.char (g * x) ∂haarProb S := by
  rw [← P.char_rep]
  exact P.rep.char_fixed_eq_integral S P.isContinuous_rep g

theorem FRep.fixedDim_toParam {X : FRep ℂ G} (hx : X.IsContinuous)
    (S : Subgroup G) [CompactSpace S] :
    (X.toParam hx).fixedDim S = X.fixedDim S := by
  borelize G
  apply Nat.cast_injective (R := ℂ)
  rw [Param.fixedDim_eq_integral, X.fixedDim_eq_integral S hx, FRep.char_toParam]

theorem FRep.fixed_toParam {X : FRep ℂ G} (hx : X.IsContinuous)
    (S : Subgroup G) [CompactSpace S] [S.Normal] :
    (X.toParam hx).fixed S =
      (X.fixed S).toParam (hx.sub (X.fixedSubrep S)) := by
  borelize G
  apply Param.ext
  funext g
  rw [Param.char_fixed_eq_integral, FRep.char_toParam, FRep.char_toParam,
    X.char_fixed_eq_integral S hx]

end OAI.NumberTheory.Langlands
