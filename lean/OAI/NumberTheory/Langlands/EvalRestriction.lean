module

public import OAI.NumberTheory.Langlands.LocalExactTensor

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.MeasureTheory.Langlands.CoordSimplex

/-!
# Every evaluation restricts along a local extension

Paper 1, `calculus:extensions`. We show the length coordinates have the
same joint law by approximating their products, then use compactness
and full support.
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open _root_.MeasureTheory Set Depths
open scoped Ac

section
variable {C : Ac} [Abel C] [TauDepth C]

-- To "fold" X down to depth d, take the sum of X and its repeated shifts.
-- Its first d-strip has length ℓ(X); the drop in profile across it is
-- the initial profile of X, i.e. bounded independently of d.
private theorem fold {d : ℝ} (hd : 0 < d) (n : ℕ) (X : C) (hx : Killed (n * d) X) :
    ∃ U : C, ∀ ℓ : Length C ℝ, ℓ.DepthBounded →
      ℓ.h U d = ℓ X ∧ ℓ.profile U 0 = ℓ.profile X 0 + ℓ.profile U d := by
  induction n generalizing X with
  | zero =>
    have hx' : Killed d X := hx.mono (by simpa using hd.le)
    exact ⟨X, fun ℓ h => ⟨ℓ.h_killed hx', by rw [ℓ.profile_killed hx', add_zero]⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, killed_add_D (by positivity) hd.le] at hx
    obtain ⟨U, hU⟩ := ih _ hx
    refine ⟨bip X U, fun ℓ h => ?_⟩
    obtain ⟨h₁, h₂⟩ := hU ℓ h
    rw [ℓ.profile_D X hd.le le_rfl, add_zero] at h₂
    rw [ℓ.h_bip, h₁, add_comm,
      ℓ.profile_bip, h₂, ℓ.profile_bip]
    exact ⟨ℓ.sb_D_add_h X d, rfl⟩

end

variable {C E : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C]

-- Approximate products using the first strip of the tensor of the two folds.
private theorem foldedProduct (X Y : C) {d : ℝ} (hd : 0 < d) :
    ∃ Z : C, ∀ ℓ : Length C ℝ, ℓ.DepthBounded →
      (∀ A B t, ℓ.profile (A ⊗ₒ B) t = ℓ.profile A t * ℓ.profile B t) →
      ‖ℓ X * ℓ Y - d * ℓ Z‖ ≤ d * ℓ.profile X 0 * ℓ Y := by
  have tors (A : C) : ∃ n : ℕ, Killed (n * d) A := by
    obtain ⟨b, h⟩ := LocalCore.torsion A
    obtain ⟨n, hn⟩ := exists_nat_gt (b / d)
    exact ⟨n, (killed_iff_tau.mpr h).mono ((div_lt_iff₀ hd).mp hn).le⟩
  obtain ⟨U, hu⟩ := fold hd _ _ (tors X).choose_spec
  obtain ⟨V, hv⟩ := fold hd _ _ (tors Y).choose_spec
  refine ⟨T d (U ⊗ₒ V), fun ℓ h hm => ?_⟩
  change ‖ℓ X * ℓ Y - d * ℓ.h (U ⊗ₒ V) d‖ ≤ _
  rw [← (hv ℓ h).1, ← ℓ.integral_profile_zero _ hd.le,
    ← ℓ.integral_profile_zero _ hd.le]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_sub
    ((ℓ.intervalIntegrable_profile ..).const_mul _)
    ((ℓ.intervalIntegrable_profile ..).const_mul _)]
  refine intervalIntegral.norm_integral_le_of_norm_le hd.le (Filter.Eventually.of_forall ?_)
    ((ℓ.intervalIntegrable_profile ..).const_mul _)
  rintro t ⟨ht, htd⟩
  rw [hm, ← mul_assoc, ← sub_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (ℓ.profile_nonneg V t)]
  apply mul_le_mul_of_nonneg_right _ (ℓ.profile_nonneg V t)
  obtain ⟨h₁, h₂⟩ := hu ℓ h
  rw [← h₁, eq_sub_iff_add_eq.mpr h₂.symm, abs_sub_le_iff]
  constructor
  · have e := ℓ.h_le_profile_mul U d
    rw [max_eq_left hd.le] at e
    linarith only [e, mul_le_mul_of_nonneg_left (ℓ.profile_anti U htd) hd.le]
  · linarith only [ℓ.profile_mul_le_h U hd.le,
      mul_le_mul_of_nonneg_left (ℓ.profile_anti U ht.le) hd.le]

omit [SemTensor C] in
private theorem mixedBound (X Y : C) :
    ∃ M, ∀ e : Eval C, (evlen e).profile X 0 * evlen e Y ≤ M := by
  obtain ⟨K, hK⟩ := bounded_evlen_h X
  let f : C(Eval C, ℝ) := ⟨_, continuous_evlen Y⟩
  refine ⟨K * ‖f‖, fun e => ?_⟩
  have h := ((evlen e).profile_zero_le_iff X K).mpr (hK e)
  exact mul_le_mul h ((le_abs_self _).trans (f.norm_coe_le_norm e)) ((evlen e).nonneg _)
    (((evlen e).profile_nonneg ..).trans h)

variable [TailTensor C]
  [Abel E] [TauDepth E] [Measured E] [LocalCore E] [SemTensor E] [TailTensor E]
  {F : STFun C E}

-- The same approximation works for evaluations on the extension, since
-- evaluated lengths pull back to lengths with multiplicative profiles.
private theorem pairProduct (h : F.LocalTensor) (X Y : C) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, ∃ Z : C,
      (∀ e : Eval C, ‖evlen e X * evlen e Y - d * evlen e Z‖ ≤ ε) ∧
      ∀ e : Eval E, ‖evlen e (F X) * evlen e (F Y) - d * evlen e (F Z)‖ ≤ ε := by
  obtain ⟨k, hk⟩ := mixedBound X Y
  obtain ⟨j, hj⟩ := mixedBound (F X) (F Y)
  let m := max (max k j) 1
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let d := ε / m
  have hd : 0 < d := div_pos hε hm
  have bound {p q : ℝ} (hpq : p * q ≤ max k j) : d * p * q ≤ ε := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hpq.trans (le_max_left ..)) hd.le).trans
      (div_mul_cancel₀ _ hm.ne').le
  obtain ⟨Z, hZ⟩ := foldedProduct X Y hd
  refine ⟨d, Z, fun e => ?_, fun e => ?_⟩
  · exact (hZ _ inferInstance (profile_tensor e)).trans
      (bound ((hk e).trans (le_max_left ..)))
  · let ℓ := (evlen e).precomp h.exact
    have localH (A) (t) : ℓ.h A t = (evlen e).h (F A) t := by
      rw [← Length.sb_tau_ker, Length.precomp_sb, h.sub_tau_ker, Length.sb_tau_ker]
    have prof (A) (t) : ℓ.profile A t = (evlen e).profile (F A) t := by
      simp only [Length.profile, localH]
    have hℓ : ℓ.DepthBounded := {
      toBalanced := ℓ.balanced_of_tau
      bound A := by
        simp only [localH]
        exact Length.DepthBounded.bound _
    }
    refine (hZ ℓ hℓ ?_).trans (bound ?_)
    · intro A B t
      rw [prof, prof, prof, ← (evlen e).profile_iso (F.mul A B), profile_tensor]
    · rw [prof]
      exact (hj e).trans (le_max_right ..)

namespace STFun.LocalTensor

open MeasureTheory.Langlands.CoordSimplex

/-- Across an extension of local models preserving mean lengths and window
operations, every new evaluation restricts to an old one (for all lengths at once). -/
public theorem restrict_eval (h : F.LocalTensor) (hl : ∀ X : C, len E (F X) = len C X)
    (e : Eval E) : ∃ e' : Eval C, ∀ X, evlen e (F X) = evlen e' X := by
  -- Compare both laws on a common compact space of length functions.
  let p (x : Eval C) (X : C) := evlen x X
  let q (x : Eval E) (X : C) := evlen x (F X)
  have hp : Continuous p := continuous_pi continuous_evlen
  have hq : Continuous q := continuous_pi fun X => continuous_evlen _
  let K := range p ∪ range q
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp ((isCompact_range hp).union (isCompact_range hq))
  let c (X : C) : C(K, ℝ) := ⟨_, (continuous_apply X).comp continuous_subtype_val⟩

  -- Coordinates span densely.
  have g : Good c := by
    refine ⟨fun _ _ eq => Subtype.ext eq, ?_, ?_⟩
    · have a : 1 = c (win 1 (winUnit C)) := by
        refine ContinuousMap.ext fun ⟨z, hz⟩ => ?_
        rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact (TailTensor.evlen_unit x).symm
        · obtain ⟨i⟩ := h.unital
          exact (TailTensor.evlen_unit x).symm.trans ((evlen x).iso ((win 1).iso i))
      rw [a]
      exact mem_span c _
    · intro X Y
      refine (span_closed c).closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
      obtain ⟨d, Z, hC, hE⟩ := pairProduct h X Y (half_pos hε)
      refine ⟨d • c Z, (span c).smul_mem _ (mem_span c Z), ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
      rintro ⟨z, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
      · exact hC x
      · exact hE x

  -- Hence the laws agree.
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let u (x) : K := ⟨p x, Or.inl (mem_range_self _)⟩
  let v (x) : K := ⟨q x, Or.inr (mem_range_self _)⟩
  have hu : Continuous u := hp.subtype_mk _
  have hv : Continuous v := hq.subtype_mk _
  have eq : (evalLaw C).map u = (evalLaw E).map v := by
    have : IsProbabilityMeasure ((evalLaw C).map u) :=
      (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((evalLaw E).map v) :=
      (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
    have : ((evalLaw C).map u).InnerRegular :=
      Measure.InnerRegular.map_of_continuous hu
    have : ((evalLaw E).map v).InnerRegular :=
      Measure.InnerRegular.map_of_continuous hv
    apply g.ext
    funext X
    unfold bary
    rw [integral_map hu.aemeasurable (c X).continuous.aestronglyMeasurable,
      integral_map hv.aemeasurable (c X).continuous.aestronglyMeasurable]
    exact (integral_evlen X).trans (((integral_evlen (F X)).trans (hl X)).symm)

  have mem : v e ∈ range u := by
    by_contra he
    have ho := (isCompact_range hu).isClosed.isOpen_compl
    have pos := (ho.preimage hv).measure_pos (evalLaw E) ⟨e, he⟩
    rw [← Measure.map_apply hv.measurable ho.measurableSet, ← eq,
      Measure.map_apply hu.measurable ho.measurableSet] at pos
    simp at pos
  obtain ⟨x, hx⟩ := mem
  exact ⟨x, fun X => congrArg (c X) hx.symm⟩

end STFun.LocalTensor
end OAI.NumberTheory.Langlands
