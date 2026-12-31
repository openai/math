module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Closure and operations on uniformly integrable families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter

section

variable [DeviationAPI]

theorem Bundle.escape_tensor {S : Arith} [Compatible S] (X Y : S.Bundle) (s t : ℝ) :
    (X.tensor Y).escape (s + t) ≤ Y.rank * X.escape s + X.rank * Y.escape t := by
  have h₁ := DeviationAPI.dPlus_tensor_le X Y s t
  have h₂ := DeviationAPI.dNeg_tensor_le X Y (-s) (-t)
  unfold escape
  rw [neg_add]
  linarith

variable {I : Type} {U : UFrame I} {R : I → Arith} [∀ i, Compatible (R i)]
  {A B : ∀ i, (R i).Bundle}

theorem UI.tensor (ha : UI U A) (hb : UI U B) :
    UI U (fun i => (A i).tensor (B i)) := by
  obtain ⟨K, hK, h⟩ : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in U.f, (A i).rank ≤ K ∧ (B i).rank ≤ K := by
    obtain ⟨x, hx⟩ := ha.rank
    obtain ⟨y, hy⟩ := hb.rank
    refine ⟨max 1 (max x y), by positivity, ?_⟩
    filter_upwards [hx, hy] with i hx hy
    exact ⟨le_max_of_le_right (le_max_of_le_left hx), le_max_of_le_right (le_max_of_le_right hy)⟩
  apply of_escape
  · refine ⟨K * K, ?_⟩
    filter_upwards [h] with i hi
    exact ((R i).rank_tensor _ _).le.trans (mul_le_mul hi.1 hi.2 ((R i).rank_nonneg _) hK.le)
  intro ε hε
  obtain ⟨s, hs⟩ := (ha.eventually_escape (ε / 2 / K) (by positivity)).exists
  obtain ⟨t, ht⟩ := (hb.eventually_escape (ε / 2 / K) (by positivity)).exists
  refine ⟨s + t, ?_⟩
  filter_upwards [hs, ht, h] with i hs ht hi
  refine ((A i).escape_tensor (B i) s t).trans ?_
  exact (add_le_add (mul_le_mul hi.2 hs ((A i).escape_nonneg _) hK.le)
    (mul_le_mul hi.1 ht ((B i).escape_nonneg _) hK.le)).trans (by
      rw [mul_div_cancel₀ _ hK.ne', add_halves])

variable (U R)

theorem uiClosed : UIClosed U R := by
  have aux (A : ∀ i, (R i).Bundle) (c : ℝ) (hr : ∀ i, (A i).rank = c)
      (h : ∀ i, (A i).Neutral) : UI U A := by
    refine UI.of_escape ⟨c, Eventually.of_forall fun i => (hr i).le⟩
      fun ε hε => ⟨0, Eventually.of_forall fun i => ?_⟩
    rw [Bundle.escape, neg_zero, ← Bundle.dAbs, ((A i).neutral_iff_dAbs.mp (h i))]
    exact hε.le
  exact ⟨aux _ 0 (fun i => (R i).rank_zero) (fun i => .zero _),
    aux _ 1 (fun i => (R i).rank_unit) (fun i => NeutralTensor.unit),
    UI.bip, UI.tensor⟩

end

section

variable {I J : Type} {U : UFrame I} {V : UFrame J}
    {R S : I → Arith} {A : ∀ i, (R i).Bundle}

theorem UI.reindex (ha : UI U A) (r : V.Reindex U) :
    UI V (R := fun j => R (r j)) (fun j => A (r j)) where
  rank := ha.rank.imp fun _ => r.tendsto.eventually
  upper ε hε := (ha.upper ε hε).imp fun _ => r.tendsto.eventually
  lower ε hε := (ha.lower ε hε).imp fun _ => r.tendsto.eventually

theorem UI.congr (ha : UI U A) {B : ∀ i, (S i).Bundle}
    (h : ∀ᶠ i in U.f, (B i).rank = (A i).rank ∧ (B i).deg = (A i).deg ∧
      (B i).tiltSup [] = (A i).tiltSup []) : UI U B where
  rank := by
    obtain ⟨c, hc⟩ := ha.rank
    refine ⟨c, ?_⟩
    filter_upwards [h, hc] with i hi hc
    rwa [hi.1]
  upper ε hε := by
    obtain ⟨t, ht⟩ := ha.upper ε hε
    refine ⟨t, ?_⟩
    filter_upwards [h, ht] with i hi ht
    rwa [hi.2.2]
  lower ε hε := by
    obtain ⟨t, ht⟩ := ha.lower ε hε
    refine ⟨t, ?_⟩
    filter_upwards [h, ht] with i hi ht
    rwa [hi.2.2, hi.2.1, hi.1]

theorem UI.eventuallyEq (ha : UI U A) {B : ∀ i, (R i).Bundle}
    (h : ∀ᶠ i in U.f, A i = B i) : UI U B :=
  ha.congr (h.mono fun _ hi => by rw [hi]; exact ⟨rfl, rfl, rfl⟩)

theorem UI.map (ha : UI U A) (m : ∀ i, Map (R i) (S i)) (hm : ∀ᶠ i in U.f, (m i).Strong) :
    UI U (fun i => (m i).bundle (A i)) :=
  ha.congr (hm.mono fun i hi => ⟨(m i).rank_eq _, (m i).deg_eq _, funext (hi (A i) [])⟩)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

