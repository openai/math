module
public import OAI.NumberTheory.HeckeWeil.T.Score.Base

/-!
# Power lower bound and mono-cover upper bound
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X] [Fintype I]
variable {V : View E X} {s : X → ℝ}
variable {n : ℕ}

omit [Finite X] in
lemma tpi_ne {U : I → X → K} {x} : tpi U x ≠ 0 ↔ ∀ i, U i (x i) ≠ 0 := by
  rw [tpi, Finset.prod_ne_zero_iff]; simp

lemma sc_nsmul_le (V : View E X) (s : X → ℝ) (T : X → K) (hn : 0 < n) :
    n • P.score V s T ≤ P.score (V.pow n) (tsumScore s n) (tpow T n) := by
  let z := P.score (V.pow n) (tsumScore s n) (tpow T n)
  have : n • scaleBot (n : ℝ)⁻¹ z = z := by
    rw [nsmul_eq_scaleBot hn]
    cases z with
    | bot => rfl
    | coe => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, mul_inv_cancel_left₀ (by positivity)]
  change _ ≤ z
  rw [← this, nsmul_le hn]
  refine P.sc_le fun m hm B hB b hb => ?_
  let D : Set (Fin m → Fin n → X) := {x | ∀ i, Function.swap x i ∈ B}
  have hD : Box ((V.pow n).pow m) D := by
    intro x h i
    refine hB _ fun a => ?_
    obtain ⟨y, hy, r⟩ := h a
    exact ⟨_, hy i, fun j => r j i⟩
  let R := D.indicator (tpow (tpow T n) m)
  have e (x) : R x = tpow (B.indicator (tpow T m)) n (Function.swap x) := by
    simp only [R, D, Set.indicator, tpi_apply, tpow, Finset.prod_ite_zero,
      Function.swap, Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
    rw [Finset.prod_comm]
  rw [← nsmul_le hn, smul_comm n m, this, nsmul_add, ← WithBot.coe_nsmul, ← P.rules.vval_pow,
    ← P.rules.vval_iso (V := (V.pow n).pow m) (W := (V.pow m).pow n) (Equiv.piComm (fun _ _ => X))
      (fun _ _ _ => forall_comm) e]
  refine P.sector hm hD fun x hx => ?_
  have he := (e x).symm.trans_ne hx
  simp only [tsumScore]
  rw [Finset.sum_comm]
  have g (i : Fin n) : ∑ j, s (x j i) = b := hb _ (tpi_ne.mp he i)
  simp [g]

variable {u : Finset E} {w : ℝ}

omit [Finite X] in
lemma ind_sum (B : Set X) (U : I → X → K) : B.indicator (∑ i, U i) = ∑ i, B.indicator (U i) := by
  ext x; by_cases e : x ∈ B <;> simp [e]

/-- Monochromatic decomposition certificate. -/
lemma sc_cover (h : Fold P.book u w) (hv : V.supp ⊆ u)
    (U : I → X → K) (b : I → ℝ) (hu : ∀ i, Mono s (U i) (b i)) :
    P.score V s (∑ i, U i) ≤ soft w (fun i => P.book.vval V (U i) + ↑(b i)) := by
  refine P.sc_le fun n hn B hB c mc => ?_
  let D : Set (Fin n → X) := {x | x ∈ B ∧ tsumScore s n x = c}
  have eq : B.indicator (tpow (∑ i, U i) n) = D.indicator (tpow (∑ i, U i) n) := by
    ext x; by_cases hx : tpow (∑ i, U i) n x = 0
    · simp only [Set.indicator, hx, ite_self]
    · by_cases e : x ∈ B
      · simp [D, e, mono_indicator.mp mc x e hx]
      · simp [D, e]
  rw [eq, sum_word, ind_sum]
  refine (add_le_add (h.vbound ((V.supp_pow n).trans hv) _) le_rfl).trans ?_
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono h.nonneg fun f => ?_
  have m : Mono (tsumScore s n) (word U f) (∑ i, b (f i)) :=
    fun x hx => Finset.sum_congr rfl fun i _ => hu _ _ (tpi_ne.mp hx i)
  by_cases z : D.indicator (word U f) = 0
  · simp [z, P.rules.vval_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp z
  replace hx : x ∈ B ∧ tsumScore s n x = c ∧ word U f x ≠ 0 := by
    simpa [Set.indicator, D] using hx
  have mc' : ∑ i, b (f i) = c := (m x hx.2.2).symm.trans hx.2.1
  have e : D.indicator (word U f) = B.indicator (word U f) := by
    ext y; by_cases hy : word U f y = 0
    · simp only [Set.indicator, hy, ite_self]
    · simp [Set.indicator, D, m y hy, mc']
  rw [e, Finset.sum_add_distrib, ← WithBot.coe_sum, mc']
  refine add_le_add ((P.rules.vproject hB _).trans ?_) le_rfl
  exact le_of_eq (P.rules.vval_pi _ _)

end Price

end OAI.NumberTheory.HeckeWeil.T
