module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Mono
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Shift
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Slices

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

/-!
# Pressure bound under row shifts: the cost calculation

Given compatibility at the coefficient level (the `HasShift` hypothesis), the
shift does not increase pressure if each shift signal is available at the
corresponding row.

To produce the shifted coefficients, we branch (`press_le_branch`),
requesting extra `Y`-degrees and matching shift powers. This is score-neutral
and local. Multipliers are products of binomials (free).
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded Slices

attribute [local implicit_reducible] shift addTaps

variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K)

lemma press_mono_same_rows [Graded.Law] [Finite L] [Finite X]
    {t : ℝ} (ht : 0 < t) {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using press_mono P ht h w

variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)

private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]
  rfl

private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl

/-- Row translation bound given compatibility on series. -/
lemma shift_cost [Graded.Law] [Finite L] [Finite X] [Finite Y]
    [TopologicalSpace K] [DiscreteTopology K] {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    {w v : BoseWeight K L (X ⊕ Y)}
    (hs : ∀ l p, HasShift (fun y => series P l (z y))
      (w l * series P l p) (v l * series P l (Signal.shift z p))) :
    (T.shift z).press P t v ≤ T.press P t w := by
  -- Freely add taps for the shifts.
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  refine le_trans ?_ (press_mono_same_rows P ht hu w)
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.entry P w l (req e j) * P.map (m e j)
  -- Single-copy coefficient identity.
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      HasSum (branch l e) ((T.shift z).entry P v l e) := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry, shift_powers]
    refine ((hs l (T.powers d.2)).coeff_formula d.1 k).congr_fun fun j => ?_
    simp only [branch, entry, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk,
      add_zero, splitTaps_symm]
    simp only [U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, series_rename, mul_assoc]
  have hf l e := (he l e).summable.hasFiniteSupport_of_discreteTopology _
  refine press_le_branch P t U (T.shift z) w v req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ hf
    (fun l e => (he l e).tsum_eq.symm.trans (tsum_eq_finsum (hf l e))) ?_
  · -- Locality of requests
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  · -- Multiplier splits over Y rows
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  · -- Extra tap and row scores cancel
    intro l e j _
    simp only [U, req, score_addTaps, map_add, shift_score, neg_div, neg_add_cancel_right]
    exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
