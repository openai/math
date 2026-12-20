module
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Auxiliary finite-sum lemmas for search planner
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round.PlanAux

open Finset Function
open scoped BigOperators

export EllipticRank.Inv.Palette (expect_update expect_prod)

variable {ι : Type*}

section Pi

variable [Fintype ι] [DecidableEq ι] {η : ι → Type*}
  (s : (i : ι) → Finset (η i)) (i : ι) (c : η i)

/-- Base of the fibers of a pi-Finset, using a fixed reference coordinate. -/
def piBase : Finset ((j : ι) → η j) :=
  Fintype.piFinset (update s i {c})

variable {s i c} {m : (i : ι) → η i}

lemma mem_piBase :
    m ∈ piBase s i c ↔ m i = c ∧ ∀ j, j ≠ i → m j ∈ s j := by
  simp only [piBase, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun j hji ↦ ?_⟩
    simpa [hji] using h j
  · rintro ⟨h, hs⟩ j
    obtain rfl | hji := eq_or_ne j i
    · simpa
    · simpa [hji] using hs j hji

lemma update_mem_piFinset_of_mem_piBase (hm : m ∈ piBase s i c)
    {d : η i} (hd : d ∈ s i) :
    update m i d ∈ Fintype.piFinset s := by
  rw [Fintype.mem_piFinset]
  intro j
  obtain rfl | h := eq_or_ne j i
  · simpa
  · simpa [h] using (mem_piBase.mp hm).2 j h

lemma piBase_congr {t : (i : ι) → Finset (η i)} (h : ∀ j, j ≠ i → s j = t j) :
    piBase s i c = piBase t i c := by
  ext
  rw [mem_piBase, mem_piBase]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [h j hj]

variable (s i c)

lemma sum_pi_fiber {M : Type*} [AddCommMonoid M] (f : ((i : ι) → η i) → M) :
    ∑ m ∈ Fintype.piFinset s, f m =
    ∑ m ∈ piBase s i c, ∑ d ∈ s i, f (update m i d) := by
  symm
  rw [← sum_product']
  refine sum_nbij' (fun p ↦ update p.1 i p.2) (fun x ↦ (update x i c, x i))
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact update_mem_piFinset_of_mem_piBase h1 h2
  · intro x hx
    simp only [mem_product, mem_piBase, update_self, true_and]
    rw [Fintype.mem_piFinset] at hx
    refine ⟨fun j hj ↦ ?_, hx i⟩
    simpa [hj] using hx j
  · intro p hp
    rw [← (mem_piBase.mp (mem_product.mp hp).1).1]
    simp
  · simp

variable {s}
variable (u : (i : ι) → η i → ℝ)

lemma prod_update (m : (i : ι) → η i) :
    ∏ j, u j (update m i c j) = (∏ j ∈ univ.erase i, u j (m j)) * u i c := by
  rw [← prod_erase_mul _ _ (mem_univ i), update_self]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (mem_erase.mp hj).1]

variable (s)

lemma sum_piBase_prod :
    (∑ m ∈ piBase s i c, ∏ j ∈ univ.erase i, u j (m j)) =
    ∏ j ∈ univ.erase i, ∑ d ∈ s j, u j d := by
  let v := update u i (fun _ ↦ 1)
  let t := update s i {c}
  calc
    _ = ∑ m ∈ Fintype.piFinset t, ∏ j, v j (m j) :=
      sum_congr rfl fun x _ ↦ by
        rw [← mul_prod_erase _ _ (mem_univ i)]
        simp only [v, update_self, one_mul]
        exact prod_congr rfl (fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1])
    _ = _ := by
      rw [← prod_univ_sum, ← mul_prod_erase _ _ (mem_univ i)]
      simp only [v, t, update_self, sum_singleton, one_mul]
      exact prod_congr rfl (fun j hj ↦ by simp only [update_of_ne (mem_erase.mp hj).1])

end Pi

section Partial

variable [LinearOrder ι]

/-- Bound a weighted sum by bounds on a cumulative potential for prefixes. -/
lemma le_of_prefix
    (s : Finset ι) (w f : ι → ℝ) (ψ : Finset ι → ℝ) (B : ℝ)
    (hw : ∀ x ∈ s, w x ∈ Set.Icc (0:ℝ) 1)
    (anti : ∀ x ∈ s, ∀ y ∈ s, x < y → w y ≤ w x)
    (hB : 0 ≤ B)
    (h0 : 0 ≤ ψ ∅)
    (hstep : ∀ x ∈ s,
      let p := {y ∈ s | y < x}
      ψ p + f x ≤ ψ (insert x p) ∧ ψ (insert x p) ≤ B) :
    ∑ x ∈ s, w x * f x ≤ B := by
  suffices ∀ c ∈ Set.Icc (0:ℝ) 1, (∀ x ∈ s, c ≤ w x) →
      ∑ x ∈ s, w x * f x + c * (B - ψ s) ≤ B by
    simpa using this 0 ⟨le_rfl, zero_le_one⟩ (fun x hx ↦ (hw x hx).1)
  induction s using induction_on_max with
  | empty =>
    rintro c ⟨hc,hc'⟩ -
    rw [sum_empty]
    cash
  | insert x s hmax ih =>
    intro c hc hc'
    have hwm := hw x (mem_insert_self ..)
    have hi := ih (fun y hy ↦ hw y (mem_insert_of_mem hy))
      (fun y hy z hz ↦ anti y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
      (by
        intro y hy
        simpa [filter_insert, (hmax y hy).not_gt] using hstep y (mem_insert_of_mem hy))
      (w x) hwm (fun y hy ↦
        anti y (mem_insert_of_mem hy) x (mem_insert_self ..) (hmax y hy))
    have h := hstep x (mem_insert_self ..)
    simp only [filter_insert, lt_self_iff_false, ↓reduceIte, filter_true_of_mem hmax] at h
    have hx : x ∉ s := fun hx ↦ lt_irrefl _ (hmax x hx)
    rw [sum_insert hx]
    cash only [hi, h.1, h.2, hwm.1, hc' x (mem_insert_self ..)]

end Partial

section Pack

variable [LinearOrder ι]

/-- Summed widths of intervals dispersed in order fit in the outer interval.
We use both geometrically and to bound the sum of gaps of optimized values. -/
lemma sum_gaps_le (s : Finset ι) (f g : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (ha : ∀ x ∈ s, a ≤ f x) (hb : ∀ x ∈ s, g x ≤ b)
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → g x ≤ f y) :
    ∑ x ∈ s, (g x - f x) ≤ b - a := by
  induction s using induction_on_max generalizing b with
  | empty => simpa
  | insert x s hmax ih =>
    have mx := mem_insert_self x s
    have hi := ih (f x) (ha x mx)
      (fun y hy ↦ ha y (mem_insert_of_mem hy))
      (fun y hy ↦ h y (mem_insert_of_mem hy) x mx (hmax y hy))
      (fun y hy z hz ↦ h y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    rw [sum_insert (fun hx ↦ lt_irrefl _ (hmax x hx))]
    cash only [hi, hb x mx]

end Pack

section Trim

lemma exists_trim (s : Finset ι) (f : ι → ℕ) (C : ℕ)
    (h : C ≤ ∑ x ∈ s, f x) :
    ∃ g : ι → ℕ, g ≤ f ∧ ∑ x ∈ s, g x = C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    simp at h
    exact ⟨f, le_rfl, by simp [h]⟩
  | @insert x s hx ih =>
    rw [sum_insert hx] at h
    obtain ⟨g, hgf, hg⟩ := ih (C - f x) (by omega)
    refine ⟨update g x (min C (f x)), ?_, ?_⟩
    · intro y
      obtain rfl | hy := eq_or_ne y x
      · simp
      · simpa [hy] using hgf y
    rw [sum_insert hx, update_self]
    have h' : ∀ y ∈ s, update g x (min C (f x)) y = g y :=
      fun y hy ↦ update_of_ne (by rintro rfl; exact hx hy) _ _
    rw [sum_congr rfl h', hg]
    omega

def trim [Fintype ι] (f : ι → ℕ) (C : ℕ) : ι → ℕ :=
  Classical.epsilon (fun g ↦ g ≤ f ∧ ∑ x, g x = C)

lemma trim_spec [Fintype ι] (f : ι → ℕ) (C : ℕ)
    (h : C ≤ ∑ x, f x) : trim f C ≤ f ∧ ∑ x, trim f C x = C :=
  Classical.epsilon_spec (exists_trim univ f C h)

end Trim

section Discount

variable {k : ℕ}

private lemma poly_four (m : ℕ) (hm : 16 ≤ m) : (m : ℝ)^4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, Nat.cast_succ]
    cash

/-- Priority objective over k+1 blocks; earlier dominates later by k³ per block.
We leave a large normalization constant in the objective (final weight = 1). -/
def priority (f : Fin (k+1) → ℝ) : ℝ :=
  ∑ u, ((k:ℝ)^3)^(k-u.val) * f u

lemma priority_bounds (hk : 16 ≤ k) (f : Fin (k+1) → ℝ)
    (hf : ∀ u, f u ∈ Set.Icc (0:ℝ) 1) :
    priority f ∈ Set.Icc 0 ((2:ℝ)^(k^2) / (k:ℝ)^2) := by
  have hk' : 16 ≤ (k:ℝ) := by exact_mod_cast hk
  refine ⟨sum_nonneg fun u _ ↦ mul_nonneg (by positivity) (hf u).1, ?_⟩
  calc
    _ ≤ ∑ _ : Fin (k+1), ((k:ℝ)^3)^k := by
      refine sum_le_sum fun u _ ↦ ?_
      refine (mul_le_of_le_one_right (by positivity) (hf u).2).trans ?_
      exact pow_le_pow_right₀ (by cash) (Nat.sub_le _ _)
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        le_div_iff₀ (by cash), pow_two k, pow_mul (2:ℝ)]
      have h := pow_le_pow_left₀ (by positivity) (poly_four k hk) k
      rw [pow_succ (k:ℝ) 3, mul_pow] at h
      have hp : (k:ℝ)^4 ≤ (k:ℝ)^k := pow_le_pow_right₀ (by cash) (by omega)
      have h0 : 0 ≤ ((k:ℝ)^3)^k := by positivity
      cash

lemma priority_step (hk : 2 ≤ k) (f g : Fin (k+1) → ℝ)
    (hf : ∀ u, f u ≤ 1)
    (hg : ∀ u, 0 ≤ g u)
    (gap : ℝ) (h0 : 0 ≤ gap)
    (h : priority g - priority f ≤ gap)
    (u : Fin (k+1)) (he : ∀ t < u, g t = f t) :
    g u ≤ f u + (2 / (k:ℝ)^2 + gap) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  let w (t : Fin (k+1)) := ((k:ℝ)^3)^(k-t.val)
  have hw (t) : 1 ≤ w t := one_le_pow₀ (by cash)
  let d := w u / (k:ℝ)^3
  have hd : 0 ≤ d := div_nonneg (zero_le_one.trans (hw u)) (by positivity)
  have hb : w u * (g u - f u) ≤ priority g - priority f + (k+1 : ℝ) * d := by
    calc
      _ = ∑ t : Fin (k+1), if t = u then w t * (g t - f t) else 0 := by simp
      _ ≤ ∑ t, (w t * g t - w t * f t + d) := by
        refine sum_le_sum fun t _ ↦ ?_
        split
        · cash only [hd]
        rename_i htu
        rcases lt_or_gt_of_ne htu with htu|hut
        · rw [he t htu, sub_self, zero_add]; exact hd
        · have ht : w t ≤ d := by
            unfold d w
            rw [le_div_iff₀ (by cash), ← pow_succ]
            exact pow_le_pow_right₀ (by cash) (by omega)
          cash -zeta only [hf t, hg t, ht, hw t]
      _ = _ := by simp [sum_add_distrib, sum_sub_distrib, priority, w]
  have hc : (k+1 : ℝ) * d ≤ w u * (2 / (k:ℝ)^2) := by cash only [hk', hw u]
  cash -zeta only [hc, hb, h, hk', h0, hw u]

lemma sum_fin_succ_diff (f : Fin (k+1) → ℝ) :
    ∑ u : Fin k, (f u.succ - f u.castSucc) = f (Fin.last k) - f 0 := by
  rw [sum_sub_distrib]
  cash only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

lemma avg_bill (hk : 2 ≤ k) (f : Fin (k+1) → ℝ) (charge : Fin k → ℝ)
    (m num price gap : ℝ)
    (hm : 0 < m)
    (hnum : 1 / (k+2 : ℝ) ≤ num * m)
    (hp : price ≤ 1)
    (hgap : 0 ≤ gap)
    (hf : ∀ u, f u ∈ Set.Icc 0 price)
    (hstep : ∀ u : Fin k, f u.castSucc + num * charge u ≤
      f u.succ + (2 / (k:ℝ)^2 + gap)) :
    𝔼 u, charge u ≤ m * (price + (6 / (k:ℝ) + (2*k:ℝ)*gap)) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hprice := (hf (Fin.last k)).2
  have hp0 := (hf 0).1.trans (hf 0).2
  have hsum : num * ∑ u, charge u ≤ price + k * (2 / (k:ℝ)^2 + gap) := by
    calc
      _ ≤ ∑ u : Fin k, ((f u.succ - f u.castSucc) + (2 / (k:ℝ)^2 + gap)) := by
        rw [mul_sum]
        exact sum_le_sum fun u _ ↦ by cash only [hstep u]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_fin_succ_diff, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        cash only [hprice, (hf 0).1]
  have hnum0 : 0 < num := by cash only [hm, hk', hnum]
  apply le_of_mul_le_mul_left _ hnum0
  calc
    _ ≤ price / k + (2 / (k:ℝ)^2 + gap) := by cash only [hsum, hk']
    _ ≤ (1 / (k+2 : ℝ)) * (price + (6 / (k:ℝ) + (2*k:ℝ)*gap)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      field_simp
      cash only [hk', hp, hgap]
    _ ≤ _ := by rw [← mul_assoc]; gcongr


end Discount

/-- Solve a fixed point equation for a triangular system. -/
lemma exists_causal_fixed {n : ℕ} {η : Fin n → Type*} [∀ i, Nonempty (η i)]
    (f : ((i : Fin n) → η i) → ((i : Fin n) → η i))
    (h : ∀ i x y, (∀ j < i, x j = y j) → f x i = f y i) :
    ∃ x, f x = x := by
  let x : (i : Fin n) → η i := Classical.ofNonempty
  have stable (a : ℕ) : ∀ i : Fin n, i.val < a → f (f^[a] x) i = f^[a] x i := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro i hi
      rw [iterate_succ_apply']
      exact h _ _ _ fun j hj ↦ ih j (by omega)
  exact ⟨_, funext fun i ↦ stable n i i.isLt⟩

def best [Nonempty ι] (s : Set ι) (f : ι → ℝ) : ι :=
  Classical.epsilon fun a ↦ a ∈ s ∧ ∀ b ∈ s, f b ≤ f a

lemma best_spec [Finite ι] [Nonempty ι] (s : Set ι) (f : ι → ℝ) (hs : s.Nonempty) :
    best s f ∈ s ∧ ∀ b ∈ s, f b ≤ f (best s f) :=
  Classical.epsilon_spec (s.exists_max_image f (Set.toFinite _) hs)

/-- Summing costs when the push-forward of the weights is uniform. -/
lemma pay_flat [Fintype ι] {α : Type*} [Fintype α] [DecidableEq α]
    (g : ι → α) (w : ι → ℝ) (m : ℝ)
    (h : ∀ a, ∑ i with g i = a, w i = m) (f : α → ℝ) :
    ∑ i, w i * f (g i) = (m * Fintype.card α) * 𝔼 a, f a := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ ↦ mem_univ _),
    mul_assoc, ← card_univ, card_mul_expect, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← h a, sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

lemma fiber_flat [Fintype ι] {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : ι → α) (p : α → β) (w : ι → ℝ) (m : ℝ)
    (h : ∀ a, ∑ i with g i = a, w i = m) (b : β) :
    ∑ i with p (g i) = b, w i = m * #{a | p a = b} := by
  have hmap : ∀ i ∈ ({i | p (g i) = b} : Finset ι), g i ∈ ({a | p a = b} : Finset α) :=
    by simp
  rw [← sum_fiberwise_of_maps_to hmap, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← h a, filter_filter]
  refine sum_congr ?_ (by intros; rfl)
  ext i
  simp +contextual [(mem_filter.mp ha).2]

end OAI.NumberTheory.BSD.C04.G.Round.PlanAux
