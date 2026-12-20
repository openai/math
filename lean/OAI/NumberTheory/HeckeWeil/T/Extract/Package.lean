module
public import OAI.NumberTheory.HeckeWeil.T.Extract.Hull
public import OAI.NumberTheory.HeckeWeil.T.Extract.Descend

/-!
# A soft bid split in two
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft scaleBot)
open scoped Classical

namespace Pan

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

variable {X : Type} [Finite X]

/-- Low envelope price implies approximation: cheap terms (relative to
their soft-budget shares) make a globally cheap combination once coefficients
are descended; the others must be small instead, hence a small error. -/
lemma package (hd : v.IsInf → DenseRange k.emb) {s : Finset E} (hs : s.Nonempty)
    {w} (hw : (Tariff.cold K).pad s + ((C).c + (C).c) ≤ w)
    {L : Layout E X} (hL : L.supp ⊆ s) (T : X → K)
    {A B B' : ℝ}
    (h : (book H k ht w).val L (k.emb ∘ T) < ↑(A + B)) (hB : B < B') :
    ∃ Z, H.val L Z ≤ ↑A ∧ (C).mass (k.emb ∘ (T - Z)) ≤ ↑B' := by
  let := Fintype.ofFinite X
  let u := (Tariff.cold K).pad s
  let r := (C).c + (C).c
  have hf := H.fold hs
  have hr : 0 ≤ r := add_nonneg (C).c_nonneg (C).c_nonneg
  have wn := (add_nonneg hf.nonneg hr).trans hw
  obtain ⟨_, ⟨I, _, U, a, eq, rfl⟩, cost⟩ :=
    exists_lt_of_csInf_lt (offers_ne ..) h
  obtain ⟨p, hp, h⟩ := soft_budget wn (fun i => bid H k ht L (U i) (a i))
  let cheap (i : I) := H.val L (U i) ≤ ↑A + scaleBot u (p i)
  have low (i : I) (hi : ¬ cheap i) :
      (C).mass (piece k (U i) (a i)) ≤ ↑B + scaleBot r (p i) := by
    have hj : ↑A + scaleBot u (p i) < H.val L (U i) := not_le.mp hi
    by_contra! bad
    apply (h i).not_gt
    have nz : H.val L (U i) ≠ ⊥ := (bot_le.trans_lt hj).ne'
    apply lt_of_le_of_lt _ (WithBot.add_lt_add_left nz bad)
    apply le_trans _ (add_le_add hj.le le_rfl)
    rw [add_add_add_comm (↑A : WithBot ℝ), ← WithBot.coe_add, ← scale_add]
    exact add_le_add cost.le (scale_antitone (hp.nonpos i) hw)
  let V i := if cheap i then U i else 0
  let D i := piece k (U i) (a i) - a i • (k.emb ∘ V i)
  have dle : (C).mass (k.emb ∘ T - ∑ i, a i • (k.emb ∘ V i)) ≤ ↑B := by
    rw [← eq, ← Finset.sum_sub_distrib]
    refine ((C).mass_sum D).trans (hp.bound hr fun i => ?_)
    by_cases hi : cheap i
    · simp [D, V, piece, hi]
    · simpa [D, V, hi, show k.emb ∘ (0 : X → K) = 0 by ext; simp] using low i hi
  obtain ⟨b, hb⟩ := Descent.descend k ht hd T V a
    (dle.trans_lt (WithBot.coe_lt_coe.mpr hB))
  refine ⟨_, (hf.bound hL _).trans (hp.bound hf.nonneg fun i => ?_), hb.le⟩
  rw [Price.book_val, H.val_smul]
  by_cases hi : cheap i
  · exact le_trans (add_le_of_nonpos_left (Tariff.cold_scalar_nonpos _))
      (by rw [show V i = U i from ite_eq_left hi]; exact hi)
  · rw [show V i = 0 from ite_eq_right hi, H.val_eq_bot.mpr rfl, WithBot.add_bot]
    exact bot_le

end Pan

end OAI.NumberTheory.HeckeWeil.T
