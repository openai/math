module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Mechanism
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Tempo

/-!
Lemma Y:record by descaling exact perfect-pattern estimates. We take k = N = n
in the argument: the diagonal overhang costs us O(n) instead of O_N(log k),
still negligible next to n².
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

set_option autoImplicit false

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable {p : Scene C H good}

open Real (log)

variable {s t : Finset (H × ℝ)} {I : Type} [Finite I]

lemma records_price_pi {n : ℕ} (z : Probe p.data I) :
    ((p.records (L := Fin n → I) s id).val *
      ∏ i : Fin n, z.pull (fun w : Fin n → I => w i)).price =
        n • ((p.records s id).val * z).price := by
  have e : p.records (L := Fin n → I) s id =
      ⨆ i : Fin n, (p.records (L := I) s id).pull (fun w : Fin n → I => w i) := by
    simp only [Scene.pull_records, id_eq]
    simp only [Scene.records, Scene.record_pi_id]
    apply le_antisymm
    · refine Finset.sup_le fun x hx => iSup_le fun i => ?_
      exact le_iSup_of_le i (Finset.le_sup (f := fun x => p.record x (fun w : Fin n → I => w i)) hx)
    · refine iSup_le fun i => Finset.sup_le fun x hx => ?_
      exact Finset.le_sup_of_le hx (le_iSup
        (fun j => p.record x (fun w : Fin n → I => w j)) i)
  rw [e, State.val_iSup_prod, ← Finset.prod_mul_distrib]
  simp only [State.val_pull, ← Probe.pull_mul]
  refine (Probe.price_pi (X := fun _ : Fin n => I)
    (fun _ => (p.records s id).val * z)).trans ?_
  change ∑ _ : Fin n, ((p.records s id).val * z).price = _
  simp


lemma unscale {n : ℕ} (hn : 0 < n) {c : ℝ}
    (h : (p.records (L := Fin n → I) t id).val ≤
      (p.records s id).val.shift (n • c : ℝ)) :
    (p.records (L := I) t id).val ≤ (p.records s id).val.shift c := by
  have mono : ∀ a b : EReal, n • a ≤ n • b → a ≤ b := by
    intro a b hab
    simp only [EReal.nsmul_eq_mul, ← EReal.coe_natCast] at hab
    have hn' : (0 : ℝ) < n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hab
      (EReal.coe_nonneg.mpr (inv_pos.mpr hn').le)
    rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
      inv_mul_cancel₀ hn'.ne', EReal.coe_one, one_mul, one_mul] at hmul
  refine Probe.le_iff_price.mpr fun z => mono _ _ ?_
  rw [Probe.shift_mul, Probe.price_shift, smul_add, ← EReal.coe_nsmul,
    ← records_price_pi, ← records_price_pi, ← Probe.price_shift, ← Probe.shift_mul]
  exact Probe.price_mono (mul_le_mul_left h _)


variable [QLinear C] [Nonempty I]

lemma insert_records [DecidableEq (H × ℝ)] (h : Cheap p) (hs : s.Nonempty) (x : H × ℝ) :
    (p.records (L := I) (insert x s) id).val ≤
      (p.records s id).val.shift
        ((p.width (insert x s) - p.width s) * log (Nat.card I) : ℝ) := by
  refine Probe.le_of_le_shift fun ε hε => ?_
  rw [Probe.shift_shift, ← EReal.coe_add]
  let m := Nat.card I
  let B := p.width (insert x s) * (log (2 * m) + log (s.card + 2))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B / ε))
  rw [max_lt_iff, div_lt_iff₀ hε] at hn
  have hn' : 0 < n := by exact_mod_cast hn.1
  apply unscale hn'
  apply unscale hn'
  have hm : 0 < m := Nat.card_pos
  let := Fintype.ofFinite I
  have hI : Fintype.card I = m := Nat.card_eq_fintype_card.symm
  let J := (s.card + 2) * m ^ n
  let D := (2 * m) ^ n
  obtain ⟨o,ho⟩ := hs
  obtain ⟨P,ok⟩ := exists_perfect (I := Fin n → I) (K := Fin n)
    (J := Fin J) (D := Fin D) (⟨o,ho⟩ : s)
    (by
      simpa [hI, J] using Nat.mul_lt_mul_of_pos_right
        (show s.card + 1 < s.card + 2 by omega) (pow_pos hm n))
    (by
      simpa [hI, D, mul_pow] using
        Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := n)) (pow_pos hm n))

  have : NeZero J := ⟨by unfold J; positivity⟩
  have : NeZero D := ⟨by unfold D; positivity⟩
  refine (ok.extend ⟨o,ho⟩ h x).trans (Probe.shift_mono le_rfl (EReal.coe_le_coe ?_))
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, J, D, nsmul_eq_mul]
  rw [show Nat.card I = m by rfl]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (x := (s.card : ℝ) + 2) (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  unfold B at hn
  linarith only [mul_lt_mul_of_pos_left hn.2 hn.1]


/-- **Record extension** (measurements:Y:record), in probe order. This applies
even across apartments. Requires rational-linear ambient category and cheap
rationals (holds in every LocalScene). -/
theorem records {L : Type} [Finite L] (h : Cheap p) (hs : s.Nonempty)
    (ht : s ⊆ t) (x : L → I) :
    (p.records t x).val ≤ (p.records s x).val.shift
      ((p.width t - p.width s) * log (Nat.card I) : ℝ) := by
  classical
  suffices H : ∀ u, (p.records (L := I) (u ∪ s) id).val ≤
      (p.records s id).val.shift ((p.width (u ∪ s) - p.width s) * log (Nat.card I) : ℝ) by
    simpa only [Finset.union_eq_left.mpr ht, Probe.pull_shift,
      ← State.val_pull, Scene.pull_records, id_eq] using! Probe.pull_mono x (H t)
  intro u
  induction u using Finset.induction with
  | empty => simp
  | @insert y u _ ih =>
    rw [Finset.insert_union]
    simpa only [← EReal.coe_add, ← add_mul, sub_add_sub_cancel] using
      Probe.le_shift_trans (insert_records h (hs.mono Finset.subset_union_right) y) ih

/-- `x` is already held in a probe at `s` if charging the old records does not
increase that probe. E.g. it suffices to have recorded, at each of these sites,
a tuple determining `x`, by `Scene.record_le` and the join rules for states. -/
def Held {L : Type} [Finite L] (p : Scene C H good) (z : Probe p.data L)
    (s : Finset (H × ℝ)) (x : L → I) : Prop :=
  z * (p.records s x).val ≤ z


theorem Held.extend {L : Type} [Finite L] {x : L → I} {z : Probe p.data L}
    (hx : Held p z s x) (h : Cheap p) (hs : s.Nonempty) (ht : s ⊆ t) :
    z ≤ z * (p.records t x).val ∧
    z * (p.records t x).val ≤ z.shift
      ((p.width t - p.width s) * log (Nat.card I) : ℝ) := by
  refine ⟨le_mul_of_one_le_right' (State.one_le _), ?_⟩
  refine (mul_le_mul_right (records h hs ht x) z).trans ?_
  rw [Probe.mul_shift]
  exact Probe.shift_mono hx le_rfl


end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
