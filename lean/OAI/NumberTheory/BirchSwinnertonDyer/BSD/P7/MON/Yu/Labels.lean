module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic

/-!
# Labels for decorated partitions

The nth label's fee is chosen so that a block's total fee is a power of the base,
encoding its size. Hence for each color a sum of fees reads off block counts by size
and is independent of the particular tight labeling.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open Classical Finset

variable {I : Type*} [Fintype I] {E F : Setoid I} {m : I → ℕ}

def Valid (E : Setoid I) (m : I → ℕ) : Prop :=
  ∀ ⦃i j⦄, E.r i j → m i = m j → i = j

def FullLabels (E : Setoid I) (m : I → ℕ) : Prop :=
  Valid E m ∧ ∀ i, ∀ k < m i, ∃ j, E.r i j ∧ m j = k

lemma Valid.full (h : Valid E m)
    (low : ∀ n, Valid E n → ∑ i, m i ≤ ∑ i, n i) : FullLabels E m := by
  refine ⟨h, ?_⟩
  intro i k lt
  by_contra! hn
  let n (j) := if j = i then k else m j
  have v : Valid E n := by
    intro a b r e
    unfold n at e
    split_ifs at e with ha hb hb
    · exact ha.trans hb.symm
    · exact (hn b (ha ▸ r) e.symm).elim
    · exact (hn a (hb ▸ E.iseqv.symm r) e).elim
    · exact h r e
  apply (low n v).not_gt
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, by simpa [n]⟩
  unfold n; split <;> grind

def base (I : Type*) [Fintype I] := Fintype.card I + 3

def fee (I : Type*) [Fintype I] : ℕ → ℕ
  | 0 => base I
  | n + 1 => (base I - 1) * base I ^ (n + 1)

lemma fee_mono : StrictMono (fee I) := by
  have b : 1 < base I := by unfold base; omega
  apply strictMono_nat_of_lt_succ
  rintro (_ | n)
  · simpa only [fee, zero_add, pow_one] using
      lt_mul_of_one_lt_left (by omega : 0 < base I)
        (by unfold base; omega : 1 < base I - 1)
  · exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ b (Nat.lt_succ_self _)) (by omega)

lemma fee_pos (n : ℕ) : 0 < fee I n :=
  lt_of_lt_of_le (show 0 < base I by unfold base; omega) (fee_mono.monotone (Nat.zero_le n))

lemma fee_sum {n : ℕ} (p : 0 < n) : ∑ k ∈ range n, fee I k = base I ^ n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases n with _ | n
    · simp [fee]
    · rw [sum_range_succ, ih (by omega), fee, pow_succ (base I) (n + 1)]
      have e : base I = (base I - 1) + 1 := by unfold base; omega
      nth_rw 5 [e]
      ring

def fiber (t : Quotient E) := univ.filter (fun i => Quotient.mk E i = t)

lemma fiber_nonempty (t : Quotient E) : (fiber t).Nonempty :=
  t.exists_rep.elim fun i e => ⟨i, by simpa [fiber]⟩

lemma FullLabels.inj (h : FullLabels E m) (t : Quotient E) :
    Set.InjOn m (fiber t) := by
  intro i hi j hj
  simp only [mem_coe, fiber, mem_filter] at hi hj
  exact h.1 (Quotient.exact (hi.2.trans hj.2.symm))

lemma FullLabels.image (h : FullLabels E m) (t : Quotient E) :
    (fiber t).image m = range (fiber t).card := by
  obtain ⟨i, hi, top⟩ := exists_max_image _ m (fiber_nonempty t)
  have e : (fiber t).image m = range (m i + 1) := by
    ext k
    simp only [mem_image, mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact top j hj
    · intro le
      rcases le.eq_or_lt with rfl | lt
      · exact ⟨i, hi, rfl⟩
      obtain ⟨j, r, q⟩ := h.2 i k lt
      have ej := (Quotient.sound r).symm.trans (mem_filter.mp hi).2
      exact ⟨j, by simpa [fiber], q⟩
  rw [← card_image_of_injOn (h.inj t), e, card_range]

variable {c d : I → ℕ}

def Solid (E : Setoid I) (c : I → ℕ) : Prop := ∀ ⦃i j⦄, E.r i j → c i = c j

def tally (m : I → ℕ) (c : I → ℕ) (a : ℕ) : ℕ :=
  ∑ i, if c i = a then fee I (m i) else 0

omit [Fintype I] in
lemma Solid.out (hc : Solid E c) {t : Quotient E} {i : I} (e : Quotient.mk E i = t) :
    c t.out = c i :=
  hc (Quotient.exact (t.out_eq.trans e.symm))

lemma FullLabels.tally_eq (h : FullLabels E m) (hc : Solid E c) (a : ℕ) :
    tally m c a = ∑ t : Quotient E, if c t.out = a then base I ^ (fiber t).card else 0 := by
  unfold tally
  rw [← sum_fiberwise_of_maps_to (g := Quotient.mk E) (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun t _ => ?_)
  have e :
      ∑ i ∈ fiber t, (if c i = a then fee I (m i) else 0) =
        ∑ i ∈ fiber t, (if c t.out = a then fee I (m i) else 0) := by
    exact sum_congr rfl (fun i hi => by rw [hc.out (mem_filter.mp hi).2])
  apply e.trans
  by_cases aeq : c t.out = a
  · simp only [aeq, ↓reduceIte]
    rw [← fee_sum (card_pos.mpr (fiber_nonempty t)), ← h.image t,
      sum_image (h.inj t)]
  · simp [aeq]

lemma FullLabels.tally_invariant (h : FullLabels E m) (k : FullLabels F m)
    (hc : Solid E c) (hd : Solid F d) (σ : Equiv.Perm I)
    (e : ∀ i j, E.r i j ↔ F.r (σ i) (σ j))
    (col : ∀ i, c i = d (σ i)) : tally m c = tally m d := by
  funext a
  rw [h.tally_eq hc, k.tally_eq hd]
  let f := Quotient.congr σ e
  apply Fintype.sum_equiv f
  intro t
  have card : (fiber t).card = (fiber (f t)).card := by
    refine card_bijective σ σ.bijective (fun i => ?_)
    simp [fiber, ← show f (Quotient.mk E i) = Quotient.mk F (σ i) from rfl]
  have out : Quotient.mk F (σ t.out) = f t := congrArg f t.out_eq
  rw [card, col, hd.out out]

private lemma digit {J : Type*} (b n : ℕ) (l : J → ℕ) (s : Finset J)
    (h : s.card < b) :
    (∑ j ∈ s, b ^ l j) / b ^ n % b = #{j ∈ s | l j = n} := by
  have split (l : J → ℕ) (s : Finset J) :
      ∑ j ∈ s, b ^ l j =
        #{j ∈ s | l j = 0} + b * ∑ j ∈ s with l j ≠ 0, b ^ (l j - 1) := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not s (fun j => l j = 0)]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl (fun j hj => ?_))
    · exact (sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2, pow_zero])).trans (by simp)
    · have ne := (mem_filter.mp hj).2
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  induction n generalizing l s with
  | zero =>
    rw [pow_zero, Nat.div_one, split, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le ..) h)]
  | succ n ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, split, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (lt_of_le_of_lt (card_filter_le ..) h), zero_add,
      ih _ _ (lt_of_le_of_lt (card_filter_le ..) h)]
    congr 1
    ext j
    simp only [mem_filter, and_assoc]
    exact and_congr_right (fun _ => by omega)

def key (c : I → ℕ) (t : Quotient E) : ℕ × ℕ := (c t.out, (fiber t).card)

lemma FullLabels.key_count (h : FullLabels E m) (hc : Solid E c) (p : ℕ × ℕ) :
    Fintype.card {t : Quotient E // key c t = p} =
      tally m c p.1 / (base I ^ p.2) % base I := by
  obtain ⟨a, n⟩ := p
  have lt : Fintype.card (Quotient E) < base I := by
    have := Fintype.card_le_of_surjective (Quotient.mk E) Quotient.exists_rep
    unfold base; omega
  simp only [Fintype.card_subtype, h.tally_eq hc]
  rw [← sum_filter, digit _ _ _ _ (lt_of_le_of_lt (card_le_univ _) lt), filter_filter]
  simp only [key, Prod.mk.injEq]

lemma FullLabels.block_match (h : FullLabels E m) (k : FullLabels F m)
    (hc : Solid E c) (hd : Solid F d)
    (e : tally m c = tally m d) :
    ∃ f : Quotient E ≃ Quotient F, ∀ t, key d (f t) = key c t := by
  have card (p) : Fintype.card {t : Quotient E // key c t = p} =
      Fintype.card {t : Quotient F // key d t = p} := by
    rw [h.key_count hc, k.key_count hd, e]
  exact ⟨_, Equiv.ofFiberEquiv_map (fun p => Fintype.equivOfCardEq (card p))⟩

lemma FullLabels.matching (h : FullLabels E m) (k : FullLabels F m)
    (hc : Solid E c) (hd : Solid F d)
    (e : tally m c = tally m d) :
    ∃ σ : Equiv.Perm I, (∀ i j, E.r i j ↔ F.r (σ i) (σ j)) ∧
      (∀ i, c i = d (σ i)) ∧ ∀ i, m (σ i) = m i := by
  obtain ⟨f, hf⟩ := h.block_match k hc hd e
  have send (i) : ∃ j, Quotient.mk F j = f (Quotient.mk E i) ∧ m j = m i := by
    let t := Quotient.mk E i
    have r : m i ∈ (fiber (f t)).image m := by
      have eq : (fiber (f t)).card = (fiber t).card := congrArg Prod.snd (hf t)
      rw [k.image, eq, ← h.image]
      exact mem_image_of_mem _ (by simp [t, fiber])
    simpa [fiber] using r
  choose g hg lab using send
  have block (i j) : E.r i j ↔ F.r (g i) (g j) := by
    rw [← Quotient.eq, ← Quotient.eq, hg, hg, f.injective.eq_iff]
  have inj : Function.Injective g := by
    intro i j eq
    apply h.1 ((block _ _).mpr (by rw [eq]))
    rw [← lab i, ← lab j, eq]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), block, fun i => ?_, lab⟩
  change _ = d (g i)
  rw [← hd.out (hg i), ← hc.out (show Quotient.mk E i = _ from rfl)]
  exact congrArg Prod.fst (hf _).symm

lemma FullLabels.plain (h : FullLabels E m) (k : FullLabels F m) :
    ∃ σ : Equiv.Perm I, (∀ i j, E.r i j ↔ F.r (σ i) (σ j)) ∧ ∀ i, m (σ i) = m i := by
  obtain ⟨σ, q, -, r⟩ := h.matching k (c := fun _ => 0) (d := fun _ => 0)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl
  exact ⟨σ, q, r⟩

theorem choose_labels {J : Type*} (A : Set J) (ne : A.Nonempty) (p : J → Setoid I) :
    ∃ m, (∃ j ∈ A, Valid (p j) m) ∧
      ∀ j ∈ A, Valid (p j) m → FullLabels (p j) m := by
  let P (k : ℕ) := ∃ m, ∑ i, m i = k ∧ ∃ j ∈ A, Valid (p j) m
  have ex : ∃ k, P k := by
    obtain ⟨j, h⟩ := ne
    exact ⟨_, fun i => (Fintype.equivFin I i).val, rfl, j, h,
      fun _ _ _ e => (Fintype.equivFin I).injective (Fin.ext e)⟩
  obtain ⟨m, e, h⟩ := Nat.find_spec ex
  refine ⟨m, h, fun j hj v => v.full (fun n vn => ?_)⟩
  rw [e]
  exact Nat.find_min' ex ⟨n, rfl, j, hj, vn⟩

/-- Charge for colors above a threshold. -/
def rate (m c : I → ℕ) (k : ℕ) : ℕ := ∑ i, if k < c i then fee I (m i) else 0

lemma rate_total (m c : I → ℕ) :
    tally m c 0 + rate m c 0 = ∑ i, fee I (m i) := by
  rw [tally, rate, ← sum_add_distrib]
  exact sum_congr rfl (by intros; split_ifs <;> omega)

lemma rate_step (m c : I → ℕ) (k : ℕ) :
    tally m c (k + 1) + rate m c (k + 1) = rate m c k := by
  rw [tally, rate, rate, ← sum_add_distrib]
  exact sum_congr rfl (by intros; split_ifs <;> omega)

lemma tally_iff : tally m c = tally m d ↔ rate m c = rate m d := by
  constructor
  · intro h
    funext k
    induction k with
    | zero =>
      apply Nat.add_left_cancel (n := tally m c 0)
      rw [rate_total, h, rate_total]
    | succ k ih =>
      apply Nat.add_left_cancel (n := tally m c (k + 1))
      rw [rate_step, h, rate_step, ih]
  · intro h
    funext k
    cases k with
    | zero =>
      apply Nat.add_right_cancel (m := rate m c 0)
      rw [rate_total, h, rate_total]
    | succ k =>
      apply Nat.add_right_cancel (m := rate m c (k + 1))
      rw [rate_step, h, rate_step]

lemma rate_zero {k : ℕ} (h : ∀ i, c i ≤ k) : rate m c k = 0 :=
  sum_eq_zero (fun i _ => _root_.ite_eq_right (h i).not_gt)

lemma tally_recover (hc : ∀ i, c i ≤ 2) (hd : ∀ i, d i ≤ 2)
    (h₀ : rate m c 0 = rate m d 0) (h₁ : rate m c 1 = rate m d 1) :
    tally m c = tally m d := by
  rw [tally_iff]
  funext k
  rcases k with _ | _ | k
  · exact h₀
  · exact h₁
  · rw [rate_zero (fun i => (hc i).trans (by omega)), rate_zero (fun i => (hd i).trans (by omega))]

lemma rate_binary (m : I → ℕ) {a : ℕ} (h : ∀ i, c i ≠ 0 → c i = a) (k : ℕ) :
    rate m c k = if k < a then rate m c 0 else 0 := by
  split
  · exact sum_congr rfl (fun i _ => by
      have := h i
      split_ifs <;> omega)
  · exact rate_zero (fun i => by have := h i; omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
