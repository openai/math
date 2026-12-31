module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
public import OAI.NumberTheory.Langlands.LMS.ClosedAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.Geometry.Langlands.DilationRecognition
import OAI.NumberTheory.Langlands.LMS.MixedMax.MixedMaxProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Forecast.Compatibility

/-!
# Arithmetic realization via maximal height and linearization
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Geometry.Langlands

open Arith LMS Linearize

attribute [local instance] Conductor.cone Conductor.pure

public theorem buildVoyage
    [RecognitionAPI.{0}] [HullTheory.{0}] [HaveClosed.{0,0}]
    [HaveMax.{0,0}] [JTheory.{0}] [LinearizeAPI] : VoyageAPI where
  voyage _ _ {C} _ _ _ _ {I} _ _ {T w} c hw := by
    obtain ⟨_⟩ := HullTheory.mixedData C
    obtain ⟨k⟩ := HullTheory.kit C
    let g := k.hull c.G
    let l (i) := k.hull (T i)
    let := g.cone c.cone
    let := g.pure c.pure
    obtain ⟨d⟩ := MixedMax.general k hw c.budget
    obtain ⟨E, _, ht, f, hp⟩ :=
      LinearizeAPI.positive hw d.H d.exact d.regular (d.dense c.gen)
        d.K (d.bounded c.bounded) d.upper d.top_eq
    refine ⟨E, inferInstance, ht, f.v, ⟨{
      F := f.F.unmix
      weight := f.weight
      gen := g.emb.trans f.generic.unmixPull
      loc := fun i => (l i).emb.trans (f.loc i).unmixPull
      sun := ?_
      deg := ?_
      profit := ?_
      cost := ?_
    }⟩⟩
    · intro i A x
      refine Eq.trans ?_ (f.compatibility i _ (g.emb x))
      rw [d.solar]; rfl
    · intro A
      rw [RowFun.unmix_row, f.deg, d.top_eq, d.ext, Row.dim_mix]
      exact congrArg (A.dim * ·) (g.emb.rk_map _)
    · intro A t
      refine (hp A.mix t).trans_eq ?_
      rw [d.ext, Row.dim_mix]
      congr 1
      have h := g.emb.gap_map (c.k A) (shift 0 t)
      rwa [g.emb.map_shift, g.emb.map_zero] at h
    · intro A hk x a hx
      let B := f.F.row A.mix
      have hb : B.dim = A.mix.dim := f.F.dim _
      have h := d.lower hx
      rw [hk, show pairing x 0 = 0 by simp [pairing], zero_sub] at h
      rw [rowCost, Degree.cost]
      have h' := (mul_le_mul_of_nonneg_left h
        (EReal.coe_nonneg.mpr A.mix.dim_pos.le)).trans (f.lower (g.emb x))
      refine (mul_le_mul_of_nonneg_left (EReal.neg_le_neg_iff.mpr h')
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr B.dim_pos.le))).trans ?_
      rw [hb, ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_mul]
      rw [mul_neg, inv_mul_cancel_left₀ A.mix.dim_pos.ne', neg_neg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
