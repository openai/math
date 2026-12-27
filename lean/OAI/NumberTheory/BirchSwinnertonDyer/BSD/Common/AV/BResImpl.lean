module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Weil restriction compatibility: implementation

We compare heights via compatibility with trace of points. No base field degree
normalization, so `height_res` is exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Module

namespace AV

variable {K L E : Type} [Field K] [NumberField K]
  [Field L] [NumberField L] [Places L] [Algebra K L]
  [Field E] [NumberField E] [Places E] [Algebra K E]

omit [NumberField K] [NumberField L] [Places L] [NumberField E] [Places E] in
private theorem map_diag (G : GS K) (i : L →ₐ[K] E) (y : G.pts K) :
    G.map i.toRingHom i.comp_algebraMap (G.map (algebraMap K L) rfl y) =
      G.map (algebraMap K E) rfl y :=
  (G.map_map (f := algebraMap K K) (g := algebraMap K L) (k := algebraMap K E)
    (algebraMap K L) rfl i.toRingHom i.comp_algebraMap y).trans
    (G.map_congr i.comp_algebraMap _)

private theorem height_conjugate (A : AV K) (i : L →ₐ[K] E)
    (z : A.pts L) (y : A.dual.pts K) :
    finrank K L • A.height (algebraMap K E)
      (A.map i.toRingHom i.comp_algebraMap z)
      (A.dual.map (algebraMap K E) rfl y) =
    finrank K E • A.height (algebraMap K L) z
      (A.dual.map (algebraMap K L) rfl y) := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K L E := .of_algebraMap_eq' i.comp_algebraMap.symm
  rw [← map_diag A.dual.toGS i y,
    ← finrank_mul_finrank K L E, mul_smul]
  exact congrArg (finrank K L • ·) (A.height_map _ (M := E) i.comp_algebraMap z _)


variable [Places K]

/-- Projection formula for the (unnormalized) height. -/
theorem height_trace (A : AV K) [n : Normal K E] (j : L →ₐ[K] E)
    [Fintype (L →ₐ[K] E)] (x : A.pts K) (z : A.pts L)
    (h : ∑ i : L →ₐ[K] E, A.map i.toRingHom i.comp_algebraMap z =
      A.map (algebraMap K E) rfl x)
    (y : A.dual.pts K) :
    A.height (algebraMap K K) x y =
      A.height (algebraMap K L) z (A.dual.map (algebraMap K L) rfl y) := by
  have hd : Fintype.card (L →ₐ[K] E) = finrank K L := by
    rw [← Nat.card_eq_fintype_card]
    refine AlgHom.natCard_of_splits K L E fun t => ?_
    rw [← minpoly.algHom_eq j j.injective]
    exact n.splits (j t)
  rw [← smul_right_inj (show finrank K E ≠ 0 from finrank_pos.ne'),
    ← smul_right_inj (show finrank K L ≠ 0 from finrank_pos.ne'),
    ← A.height_map _ (M := E) rfl x y,
    ← h, A.height_sum_left, Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => A.height_conjugate i z y)) ?_
  rw [Finset.sum_const, Finset.card_univ, hd]

variable (K) (A : AV L)

open scoped WeilSep

theorem height_res (x : (A.res K).pts K) (y : (A.res K).dual.pts K) :
    (A.res K).height (algebraMap K K) x y =
      A.height (algebraMap L L) (A.resPts K x) (A.resDualPts K y) := by
  let z := (A.resIncl K).onPts L (A.resPts K x)
  let y' := (A.res K).dual.map (g := algebraMap K L) (algebraMap K L) rfl y
  rw [resDualPts_apply, resPts_resDual]
  refine Eq.trans ?_ (height_adj (algebraMap L L) (A.resIncl K) (A.resPts K x) _)
  refine Eq.trans ?_ ((A.res K).height_bc (algebraMap K L) (algebraMap L L) z y').symm
  let E' := IntermediateField.normalClosure K L (AlgebraicClosure L)
  have := NumberField.of_module_finite K E'
  let := Places.canonical E'
  let := Fintype.ofFinite (L →ₐ[K] E')
  let j := IsScalarTower.toAlgHom K L E'
  exact (A.res K).height_trace j x z
    (A.toGS.sum_map_resIncl (RingPushout.embeddings_normal j) x) y

namespace BResImpl

theorem height_iso :
    ∃ e : (A.res K).dual.pts K ≃+ A.dual.pts L, ∀ x y,
      (A.res K).height (algebraMap K K) x y =
        A.height (algebraMap L L) (A.resPts K x) (e y) :=
  ⟨A.resDualPts K, A.height_res K⟩


theorem other_rat (A : AV L) :
    (A.res ℚ).period = A.period ∧
      (∏ᶠ v, (A.res ℚ).tamagawa v) = (∏ᶠ w, A.tamagawa w)
      ∧ Nat.card (A.res ℚ).Sha = Nat.card A.Sha :=
  ⟨A.period_res, A.finprod_tamagawa_res,
    Nat.card_congr (A.toGS.resSha ℚ).toEquiv⟩

end BResImpl

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
