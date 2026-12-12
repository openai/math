module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftCost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic

/-!
# The two row-shift bounds

* A shift by arbitrary signals, when the original system has a weight
  depending only on the unshifted rows. We leave the weight unchanged.
* A shift by signals with zero constant term, with arbitrary weight.
  We shift the weight as well (formal-series substitution).
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Slices

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  (P : Pricing R K) {t : ℝ}

/-! ## Shifts with independent weight -/

open MvPolynomial in
/-- Write a polynomial as a `Y` polynomial with series coefficients.
Translating it implements the substitution on the original polynomial. -/
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩

  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]

variable [Graded.Law] [Finite L] [Finite Y]

lemma shift_le_independent (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) :
    (T.shift z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t (BoseWeight.rename Sum.inl w) := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  obtain ⟨q, hq, htr⟩ := slice_polynomial
    (fun y => Signal.map P.map (z y)) l (Signal.map P.map p l)
  simp only [series_def, Signal.map_shift, Signal.shift_apply, BoseWeight.rename_apply]
  have hh := HasShift.of_poly
    (fun y => (Signal.map P.map (z y) l : MvPowerSeries X K))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  exact hh

/-! ## Positive-order shifts -/

open MvPowerSeries

open scoped MvPowerSeries.WithPiTopology in
lemma shift_le (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
    (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  have hzero' : ∀ y l, MvPolynomial.constantCoeff (Signal.map P.map (z y) l) = 0 := by
    simp [Signal.map_apply, hzero]
  have h := Signal.hasSubst_shiftVar hzero' l
  let f := (substAlgHom (R := K) h).toRingHom
  have hf : ⇑f = subst (fun i =>
      (↑(Signal.shiftVar (fun y => Signal.map P.map (z y)) i l) : MvPowerSeries (X ⊕ Y) K)) :=
    funext (substAlgHom_apply h)
  rw [BoseWeight.shift_apply, series_def P l (Signal.shift z p), Signal.map_shift,
    ← Signal.subst_shiftVar, ← hf, ← map_mul]
  refine HasShift.of_continuous f ?_ ?_ ?_ _
  · rw [hf]; exact continuous_subst h
  · intro q
    rw [hf]
    exact SeriesBlocks.subst_rename_of_eq Sum.inl h (fun x => MvPolynomial.coe_X _) _
  · intro y
    rw [hf, subst_X h]
    simp [Signal.shiftVar, Signal.var_apply, Signal.rename_apply, series_def, rename_coe]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
