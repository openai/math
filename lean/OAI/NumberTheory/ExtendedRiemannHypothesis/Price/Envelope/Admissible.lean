module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

/-- Below the raw cost associated to H, on every tensor. -/
def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T

/-- Below cost and satisfying the sharp sum inequality at every nonempty finite site set. -/
def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)

/-- Space of admissible flexible prices. -/
abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}

instance : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))

variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]

/-- Being below cost implies domination by H on locally integral tensors. -/
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))

/-- Shared-label pricing formula for H. -/
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp

/-- Being below cost and some (arbitrarily crude) local sum bound
suffice for admissibility. -/
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)

private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))

/-- Split an inexpensive decomposition into cheap tensor plus small error. -/
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  -- Keep large-norm terms. Their costs cover H plus b, so their sum has H ≤ a.
  -- Discarding everything else is a small error, because of ultrametricity.
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›

/-- There exists an admissible flexible price witnessing a cheap
plus small decomposition along powers of the target tensor. -/
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  -- Pick w large enough that H can recombine on the support.
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
