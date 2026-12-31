module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.SectorAPI

import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict

/-! The weight law gives the Artin law. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette

open Arith.Place

variable {R : Arith} {F : GField} (A : Palette R F) (P : PrimePlaces R)

/-- Conditions for a good Artin motion (on the places, not the specializations). -/
structure ArtinColors : Prop where
  weight (v : FinPlace F) : (A.place v).weight = v.toPlace.weight
  coprime : Pairwise fun v w => (A.place v).Coprime (A.place w)
  groups (p) : (P.place p).Groups (fun v : AbovePrime F p => A.place v)

namespace ArtinColors

variable {A P} (h : A.ArtinColors P)

include h

lemma weight_prime (p) : (P.place p).weight = 1 := by
  simp only [← (h.groups p).sum_weight, h.weight, FinPlace.sum_weight_abovePrime]

variable [R.Grouping] [R.GroupingEval]

lemma pick_eq_iff (p : Nat.Primes) (e : P.Eval p) (v : FinPlace F) :
    A.pick P p e = v ↔ e.Picks (A.place v) :=
  epsilon_eq_iff_pick h.groups h.coprime ..

lemma picks (p : Nat.Primes) (e : P.Eval p) :
    e.Picks (A.place (A.pick P p e)) :=
  (h.pick_eq_iff ..).mp rfl

lemma p_pick (p : Nat.Primes) (e : P.Eval p) :
    (A.pick P p e).p = p :=
  fiber_of_pick h.groups h.coprime (h.picks p e)

lemma isLocallyConstant (p : Nat.Primes) : IsLocallyConstant (A.pick P p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro e
  simp only [h.pick_eq_iff]
  exact ((h.groups p).sector ⟨_, h.p_pick p e⟩).eval.clopen.isOpen.mem_nhds (h.picks p e)

lemma continuous_h (p : Nat.Primes) : Continuous ((A.artin P).h p) :=
  ((h.isLocallyConstant p).comp (fun v => v.arFrob ℚ)).continuous

lemma prob (p : Nat.Primes) (v : AbovePrime F p) :
    (P.law p).real {e | A.pick P p e = v} = v.val.toPlace.weight := by
  simp only [h.pick_eq_iff]
  simpa only [h.weight_prime, h.weight, div_one] using ((h.groups p).sector v).eval.prob

lemma mass (p : Nat.Primes) (v : AbovePrime F p) :
    P.law p {e | A.pick P p e = v} = (Nat.card (AbovePrime F p) : ℝ≥0∞)⁻¹ := by
  have pos : 0 < Nat.card (AbovePrime F p) :=
    letI : Nonempty (AbovePrime F p) := ⟨v⟩
    Nat.card_pos
  have wt : v.val.toPlace.weight = (Nat.card (AbovePrime F p) : ℝ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      ← FinPlace.sum_weight_abovePrime F p]
    exact Finset.sum_congr rfl fun w _ => FinPlace.weight_eq_of_p_eq (v.2.trans w.2.symm)
  rw [← ofReal_measureReal (measure_ne_top (P.law p) _), h.prob, wt,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr pos), ENNReal.ofReal_natCast]

lemma law (p : Nat.Primes) : (A.artin P).law p = frobLaw F p := by
  classical
  ext s hs
  rw [(A.artin P).law_eq_map p (h.continuous_h p).measurable.aemeasurable, Measure.map_apply (h.continuous_h p).measurable hs,
      frobLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  let fiber (v : AbovePrime F p) :=
    {e | A.pick P p e = v} ∩ ((A.artin P).h p ⁻¹' s)
  have union : (A.artin P).h p ⁻¹' s = ⋃ v, fiber v := by
    ext e
    rw [Set.mem_iUnion]
    exact ⟨fun he => ⟨⟨_, h.p_pick p e⟩, rfl, he⟩, fun ⟨_,he⟩ => he.2⟩
  have disj : Pairwise (Function.onFun Disjoint fiber) := fun _ _ ne =>
    Set.disjoint_left.mpr (fun e hv hw => ne (Subtype.ext (hv.1.symm.trans hw.1)))
  have meas (v) : MeasurableSet (fiber v) :=
    ((h.isLocallyConstant p) {v.val}).measurableSet.inter ((h.continuous_h p).measurable hs)
  rw [union, measure_iUnion disj meas, tsum_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Measure.dirac_apply' _ hs]
  have eqn : fiber v = {e | A.pick P p e = v ∧ v.val.arFrob ℚ ∈ s} := by
    ext e
    simp +contextual [fiber, artin]
  rw [eqn]
  by_cases hv : v.val.arFrob ℚ ∈ s <;> simp [hv, h.mass]

end ArtinColors
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Chebotarev horizon theorem. -/
class HaveHorizonFrob : Prop where
  finite (K : Type) [Field K] [NumberField K] : (ramPrimes K).Finite
  law (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : HorizonLaw (frobLaw K)
  law_good (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    HorizonLaw ((ramPrimes K)ᶜ.indicator (frobLaw K))

namespace Palette.ArtinColors

variable {R : Arith} {F : GField} {A : Palette R F} {P : PrimePlaces R}
  (h : A.ArtinColors P)
  [R.Grouping] [R.GroupingEval]

include h

lemma measure :
    (A.artin P).measure = (ramPrimes F)ᶜ.indicator (frobLaw F) := by
  ext p : 1
  by_cases hp : p ∈ (ramPrimes F)ᶜ
  · rw [Set.indicator_of_mem hp, (A.artin P).measure_of_mem hp, h.law]
  · rw [Set.indicator_of_notMem hp, (A.artin P).measure_of_notMem hp]

lemma horizon [HaveHorizonFrob] : (A.artin P).Horizon := by
  rw [PrimeMotion.Horizon, h.measure]
  exact HaveHorizonFrob.law_good F

lemma valid [HaveHorizonFrob] (hp : P.Valid) : (A.artin P).Valid where
  places := hp.mono (Set.subset_univ _)
  sparse := by
    change IsSparse ((ramPrimes F)ᶜ)ᶜ
    rw [compl_compl]
    let := (HaveHorizonFrob.finite F).fintype
    exact fun _ => (hasSum_fintype _).summable
  continuous _ := h.continuous_h _
  measurable _ := (h.continuous_h _).measurable

end Palette.ArtinColors
end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

variable (B : Base) [B.Regular]

lemma valid_P [∀ p, (B.prime p).canSpec.Good] : B.P.Valid where
  weight _ := B.weight_prime _
  coprime _ _ ne := B.coprime_prime ne
  spec _ := inferInstanceAs (B.prime _).canSpec.Good

lemma artinColors (F : GField) : (B.pal F).ArtinColors B.P :=
  ⟨fun _ => Regular.weight .., B.coprime_fin F, B.groups_prime F⟩

variable [B.R.Grouping] [B.R.GroupingEval]

lemma horizon_artin [HaveHorizonFrob] (F : GField) : (B.artin F).Horizon :=
  (B.artinColors F).horizon

lemma valid_artin [HaveHorizonFrob] [∀ p, (B.prime p).canSpec.Good] (F : GField) :
    (B.artin F).Valid :=
  (B.artinColors F).valid B.valid_P

lemma res_artin {F E : GField} (h : F ≤ E) {p : Nat.Primes} (hp : p ∈ (B.artin F).retained)
    (e : B.P.Eval p) :
    GField.res h ((B.artin E).h p e) = (B.artin F).h p e := by
  rw [B.artin_h, B.artin_h]
  have hv := B.restrict_sector p e (show F.toLField ≤ E.toLField from h)
  have hr := (notMem_ramPrimes F p).mp hp _ (B.p_sector p e F)
  apply FinPlace.eq_arFrob_restrict (GField.incl h) (Subsingleton.elim ..) hv hr
  exact fun x => (GField.incl_res ..).symm

end OAI.NumberTheory.Langlands.Base
