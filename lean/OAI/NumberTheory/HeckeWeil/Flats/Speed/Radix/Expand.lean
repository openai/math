module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Fold

/-!
# The two fixed graphs for greedy + sparse packing

`rich_exists` and `fan_exists` use elementary probabilistic method:
random iid edge data; union bound over pairs of masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J : Type}

/-- What counts as sparse. -/
@[oom_hint] def sparse (I : Type) := Nat.card I / 2 ^ 256

@[oom_hint] def richSize (I : Type) := 2 ^ shield 520 * Nat.card I

/-- No large rectangle avoiding these edges. -/
def Rich (edges : Fin (richSize I) → I × I) : Prop :=
  ∀ a b, sparse I < pop a → sparse I < pop b →
    ∃ e, a (edges e).1 ∧ b (edges e).2

section Rich
variable [Finite I]

open Real

-- for evaluating the literal-richness factor 2^520
set_option exponentiation.threshold 520 in
private lemma prob_bad [Nonempty I] (a b : I → Prop) :
    prob (fun edges : Fin (richSize I) → I × I =>
      sparse I < pop a ∧ sparse I < pop b ∧
      ∀ e, ¬ (a (edges e).1 ∧ b (edges e).2)) ≤ exp (-8 * Nat.card I) := by
  by_cases he : sparse I < pop a ∧ sparse I < pop b
  case neg =>
    rcases not_and_or.mp he with h | h <;>
      (simp only [h, false_and, and_false]
       simpa [prob, pop] using (exp_pos (-8 * (Nat.card I : ℝ))).le)
  simp only [he.1, he.2, true_and]
  rw [prob_const (b := fun p : I × I => ¬ (a p.1 ∧ b p.2)), Nat.card_fin]
  let x := prob (fun p : I × I => a p.1 ∧ b p.2)
  calc
    _ ≤ exp (-x) ^ richSize I := by
      apply pow_le_pow_left₀ (by unfold prob; positivity)
      rw [prob_not]
      change 1 - x ≤ _
      linarith [add_one_le_exp (-x)]
    _ ≤ _ := by
      rw [← exp_nat_mul, exp_le_exp]
      dsimp [x, prob, richSize]
      rw [pop_prod, Nat.card_prod]
      unfold sparse at he
      rw [shield_eq]
      money [Nat.card_pos (α := I)]

lemma rich_exists : ∃ edges, @Rich I edges := by
  cases isEmpty_or_nonempty I
  · have z : Nat.card I = 0 := Nat.card_of_isEmpty
    have : richSize I = 0 := by simp [richSize]
    refine ⟨fun i => False.elim (by have := i.isLt; omega), ?_⟩
    intro a b ha
    have := pop_le a
    omega
  let bad (p : (I → Prop) × (I → Prop)) (edges : Fin (richSize I) → I × I) :=
    sparse I < pop p.1 ∧ sparse I < pop p.2 ∧
      ∀ e, ¬ (p.1 (edges e).1 ∧ p.2 (edges e).2)
  have : prob (fun f => ∃ p, bad p f) < 1 := by
    refine lt_of_le_of_lt (prob_ex_le bad (fun p => prob_bad p.1 p.2)) ?_
    rw [Nat.card_prod, Nat.card_fun,
        show Nat.card Prop = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_prop]]
    money [Nat.card_pos (α := I)]
  obtain ⟨f, hf⟩ := prob_lt this
  refine ⟨f, fun a b ha hb => ?_⟩
  by_contra h
  exact hf ⟨(a, b), ha, hb, not_exists.mp h⟩

end Rich

/-- Length for recursive child. -/
@[oom_hint] def children (I : Type) := Nat.card I / 2 ^ 100

/-- Degree-16 fan into shorter row; sparse neighborhoods almost
16 times as big. -/
def Fan (f : (I × Fin 16) → J) : Prop :=
  ∀ a : I → Prop, pop a ≤ sparse I →
    13 * pop a ≤ pop (hits f (fun e => a e.1))

/-- Bad event for size `s+1`: images trapped in a small mask. -/
private def dimBad (s : Fin (sparse I)) (f : (I × Fin 16) → J) :=
  ∃ p : {a : I → Prop // pop a = s.val + 1} × {b : J → Prop // pop b ≤ 13 * (s.val + 1)},
    ∀ e, p.1.val e.1 → p.2.val (f e)

/-- Source mask count × target mask count × trapping probability. -/
private lemma sparse_rate (n m k : ℕ) (hm : m = n / 2 ^ 100)
    (hk : 0 < k) (le : k ≤ n / 2 ^ 256) :
    ((4 * n / k : ℝ) ^ k * ((4 * m : ℝ) / (13 * k)) ^ (13 * k)) *
      ((13 * k : ℝ) / m) ^ (k * 16) ≤ (1 / 2) ^ k := by
  rw [mul_comm k 16, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  money

private lemma dimBad_prob [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I)
    (s : Fin (sparse I)) :
    prob (dimBad (J := J) s) ≤ (1 / 2) ^ (s.val + 1) := by
  let k := s.val + 1
  have le : k ≤ sparse I := s.isLt
  apply le_trans _ (sparse_rate (Nat.card I) (Nat.card J) k hm (by omega) le)
  unfold dimBad
  apply le_trans (prob_ex_le _ (b := ((13 * k : ℝ) / (Nat.card J)) ^ (k * 16)) ?_)
  · rw [Nat.card_prod, Nat.cast_mul]
    gcongr
    · exact card_masks _ k (fun _ h => le_of_eq h) (by omega) (by oom)
    · have := card_masks (fun b : J → Prop => pop b ≤ 13 * k) (13 * k) (fun _ h => h)
        (by omega) (by oom)
      push_cast at this
      exact this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp
    rw [prob_cut (fun e : I × Fin 16 => a e.1) b, pop_lift, ha, Nat.card_fin]
    unfold prob
    gcongr
    exact_mod_cast hb

lemma fan_exists [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I) :
    ∃ f, @Fan I J f := by
  have h : prob (fun f => ∃ s, @dimBad I J s f) < 1 := by
    refine lt_of_le_of_lt ((prob_ex _).trans (Finset.sum_le_sum (fun s _ => dimBad_prob hm s))) ?_
    rw [Fin.sum_univ_eq_sum_range (f := fun k => (1 / 2 : ℝ) ^ (k + 1))]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    money
  obtain ⟨f, hf⟩ := prob_lt h
  refine ⟨f, fun a ha => ?_⟩
  by_contra! bad
  let s : Fin (sparse I) := ⟨pop a - 1, by omega⟩
  have hs : pop a = s.val + 1 := by dsimp [s]; omega
  apply hf
  exact ⟨s, (⟨a, hs⟩, ⟨hits f (fun e => a e.1), by rw [← hs]; exact bad.le⟩),
    fun e h => ⟨e, rfl, h⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
