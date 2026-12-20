module
public import OAI.NumberTheory.HeckeWeil.T.Core.Fold

/-!
# Method of types for soft sums

Cf. OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct for nonarchimedean case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open Filter
open scoped Classical

lemma nsmul_bot {n : ℕ} (h : 0 < n) : n • (⊥ : WithBot ℝ) = ⊥ := by
  cases n with
  | zero => simp at h
  | succ n => rw [succ_nsmul, WithBot.add_bot]

lemma nsmul_eq_scaleBot {n : ℕ} (h : 0 < n) (x : WithBot ℝ) :
    n • x = scaleBot n x := by
  induction x with
  | bot => exact nsmul_bot h
  | coe x => rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma le_of_dilute {x y : WithBot ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ n • x ≤ n • y + ↑((n : ℝ) * ε)) :
    x ≤ y := by
  have h' (ε : ℝ) (he : 0 < ε) : x ≤ y + ↑ε := by
    obtain ⟨n, hn, hxy⟩ := h ε he
    rwa [nsmul_eq_scaleBot hn, nsmul_eq_scaleBot hn, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (by positivity)] at hxy
  cases y with
  | bot => simpa using h' 1 one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x => exact WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add
        (fun ε he => WithBot.coe_le_coe.mp (h' ε he)))

/-- Formal letter counts. -/
abbrev Counts (I : Type) (n : ℕ) := I → Fin (n + 1)

variable {I : Type} {n : ℕ}

/-- Words with those counts. -/
abbrev Cell (a : Counts I n) := {f // wordType f = a}

lemma slowCounts (I : Type) [Finite I] (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, c * Real.log (Nat.card (Counts I n)) ≤ n * ε := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_bits_types I
    (show 0 < ε / ((|c| + 1) * Real.log 2) by positivity)] with n hn
  apply (mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c])
    (log_natCard_nonneg _)).trans
  rw [bits, Real.logb, div_le_iff₀ hp] at hn
  refine (mul_le_mul_of_nonneg_left hn (show 0 ≤ |c| + 1 by positivity)).trans ?_
  apply le_of_eq; field_simp

lemma le_of_counts (I : Type) [Finite I] (c : ℝ) {x y : WithBot ℝ}
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Nat.card (Counts I n)))) :
    x ≤ y := by
  refine le_of_dilute fun ε he => ?_
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop 0).and (slowCounts I c he)).exists
  exact ⟨n, hn, (h n).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hle))⟩

variable [Fintype I] [DecidableEq I]

/-- Part of soft sum expansion at one type. -/
def bill (w : ℝ) (x : I → WithBot ℝ) (a : Counts I n) :=
  soft w (fun f : Cell a => ∑ i, x (f.val i))

lemma bills (w : ℝ) (x : I → WithBot ℝ) (n : ℕ) :
    n • soft w x = soft w (bill (n := n) w x) := by
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_fiberwise w wordType]; rfl

omit [Fintype I] [DecidableEq I] in
lemma Cell.sum_eq {M : Type*} [AddCommMonoid M] {a : Counts I n}
    (f g : Cell a) (x : I → M) :
    ∑ i, x (f.val i) = ∑ i, x (g.val i) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq (f.2.trans g.2.symm)
  exact Fintype.sum_equiv e _ _ fun i => congrArg x (he i).symm

omit [DecidableEq I] in
lemma bill_eq (w : ℝ) (x : I → WithBot ℝ) {a : Counts I n} (f : Cell a) :
    bill w x a = (∑ i, x (f.val i)) + ↑(w * Real.log (Nat.card (Cell a))) := by
  have : Nonempty (Cell a) := ⟨f⟩
  rw [Nat.card_eq_fintype_card, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const]
  exact soft_congr fun _ => Cell.sum_eq _ f x

variable {K X : Type} [Field K]

/-- Word tensor. -/
abbrev word (T : I → X → K) (f : Fin n → I) :=
  tpi (fun i => T (f i))

/-- Sum of word tensors at one type. -/
def groupWord (T : I → X → K) (a : Counts I n) :=
  ∑ f : Cell a, word T f.val

omit [DecidableEq I] in
lemma sum_word (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f : Fin n → I, word T f := by
  ext
  simp [word, tpow, Fintype.prod_sum]

lemma sum_groupWord (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ a, groupWord T a := by
  rw [sum_word]
  exact (Fintype.sum_fiberwise wordType _).symm

variable {E : Type}

omit [DecidableEq I] [Fintype I] in
lemma DisjointFamily.word_pow {s : Finset E} {V : View E X} {T : I → X → K}
    (hd : DisjointFamily s V T) (n : ℕ) :
    DisjointFamily s (V.pow n) (word T) := by
  intro a ha f g x y r hx hy
  exact funext fun i => hd a ha _ _ _ _ (r i)
    (fun z => hx (Finset.prod_eq_zero (Finset.mem_univ i) z))
    (fun z => hy (Finset.prod_eq_zero (Finset.mem_univ i) z))

omit [DecidableEq I] [Fintype I] in
lemma Cell.word_iso {a : Counts I n} (f g : Cell a)
    (V : View E X) (T : I → X → K) :
    ∃ e : (Fin n → X) ≃ (Fin n → X),
      (∀ b x y, (V.pow n).rel b x y ↔ (V.pow n).rel b (e x) (e y)) ∧
        ∀ x, word T f.val x = word T g.val (e x) := by
  obtain ⟨d, hd⟩ := perm_of_wordType_eq (g.2.trans f.2.symm)
  refine ⟨d.symm.arrowCongr (Equiv.refl X), fun b x y => ?_, fun x => ?_⟩
  · exact (d.forall_congr_right).symm
  · symm; exact Fintype.prod_equiv d _ _ fun i => by dsimp only; rw [hd]; rfl

end OAI.NumberTheory.HeckeWeil.T
