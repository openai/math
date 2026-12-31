module

public import OAI.Geometry.Langlands.EF.Template.Lemmas

/-!
Pack sums by readable selectors along a connected reserve.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

variable {V D S I : Type} {p : D → Bool → V} {q : S → Bool → V} {L : Set S}
    {x : D → ℕ} {y z : S → ℕ}

theorem Linked.const (link : Linked q L) (f : V → I)
    (h : ∀ e ∈ L, f (q e false) = f (q e true)) (u v : V) : f u = f v := by
  classical
  have r := link (fun w => decide (f u = f w)) (fun e he => by rw [h e he]) u v
  simpa using r

theorem Linked.touches (link : Linked q L) (ne : L.Nonempty) (v : V) :
    ∃ e ∈ L, ∃ b, q e b = v := by
  classical
  by_contra! h
  rcases ne with ⟨i, hi⟩
  have r := link (fun w => decide (w = v)) (fun e he => by simp [h e he]) v (q i false)
  simp [h i hi] at r

open Function

def embedding {A B : Type} [Finite A] [Finite B] (h : Nat.card A ≤ Nat.card B) : A ↪ B :=
  Classical.choice (by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact Embedding.nonempty_of_card_le h)

theorem sum_emb {A B R : Type} [AddCommMonoid R]
    {f : A → R} {g : B → R}
    (u : A → B) (hu : Injective u)
    (hout : ∀ b, g b ≠ 0 → b ∈ Set.range u)
    (h : ∀ a, g (u a) = f a) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  rw [← finsum_mem_support g]
  rw [← Set.inter_eq_self_of_subset_right (show support g ⊆ Set.range u from hout)]
  rw [finsum_mem_inter_support, finsum_mem_range hu]
  exact finsum_congr h

theorem swap_sums {A B R : Type} [Finite A] [Finite B] [AddCommMonoid R] (f : A → B → R) :
    ∑ᶠ a, ∑ᶠ b, f a b = ∑ᶠ b, ∑ᶠ a, f a b := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

theorem factor_ne [Finite V] {R : Type} [CommMonoidWithZero R] {t : V → R}
    (h : ∏ᶠ v, t v ≠ 0) (v : V) : t v ≠ 0 :=
  fun e => h (finprod_eq_zero _ v e (Set.toFinite _))

theorem widen [Finite V] (g : Gates p q x y)
    (m : ∀ e, (Fin (y e) → Bool) ↪ (Fin (z e) → Bool)) :
    ∃ g' : Gates p q x z, g'.value = g.value ∧
    ∀ a b e d, g'.table (q e d) a b ≠ 0 → b e d ∈ Set.range (m e) := by
  classical
  let good (v : V) (b : Pegs z) := ∀ e d, q e d = v → b e d ∈ Set.range (m e)
  have gm {v b b'} (h : Agree q v b b') : good v b → good v b' :=
    fun t e d e' => (h e d e') ▸ (t e d e')
  let r (b : Pegs z) : Pegs y := fun e d => invFun (m e) (b e d)
  let g' : Gates p q x z :=
    { table := fun v a b => if good v b then g.table v a (r b) else 0
      bound := by intro; intros; split; exact g.bound ..; simp
      agree := by
        intro v a a' b b' ha hb
        have : good v b ↔ good v b' :=
          ⟨gm hb, gm (fun e d h => (hb e d h).symm)⟩
        rw [this]
        congr 1
        exact g.agree ha (fun e d h => congrArg (invFun (m e)) (hb e d h)) }
  have gn (a b e d) (h : g'.table (q e d) a b ≠ 0) : b e d ∈ Set.range (m e) := by
    simp only [g', ne_eq, ite_eq_right_iff] at h
    push Not at h
    exact h.1 _ _ rfl
  refine ⟨g', ?_, gn⟩
  funext a
  let u (b : Strings y) : Strings z := fun e => m e (b e)
  apply sum_emb u (fun b b' h => funext fun e => (m e).injective (congrFun h e))
  · intro b h
    have hb (e) : b e ∈ Set.range (m e) := gn a (paired b) e false (factor_ne h _)
    choose w hw using hb
    exact ⟨w, funext hw⟩
  · intro b
    apply finprod_congr
    intro v
    have h : good v (paired (u b)) := fun e d _ => ⟨_, rfl⟩
    have hr : r (paired (u b)) = paired b :=
      funext fun e => funext fun d => leftInverse_invFun (m e).injective _
    simp only [g', ite_eq_left h, hr]

private theorem fuse_prod [Finite V] [Nonempty V]
    (t : V → I → ℤ)
    (hs : ∀ v {i j}, t v i ≠ 0 → t v j ≠ 0 → i = j)
    (sync : ∀ f : V → I, (∀ v, t v (f v) ≠ 0) → ∀ u v, f u = f v) :
    ∏ᶠ v, ∑ᶠ i, t v i = ∑ᶠ i, ∏ᶠ v, t v i := by
  by_cases h : ∀ v, ∃ i, t v i ≠ 0
  · choose f hf using h
    inhabit V
    let a : V := default
    have tz (v i) (n : i ≠ f a) : t v i = 0 := by
      by_contra hi
      exact n ((hs v hi (hf v)).trans (sync f hf v a))
    rw [finsum_eq_single _ (f a) (fun i n => finprod_eq_zero _ a (tz a i n) (Set.toFinite _))]
    exact finprod_congr fun v => finsum_eq_single _ (f a) (tz v)
  · push Not at h
    rcases h with ⟨v, hv⟩
    have hr (i) : ∏ᶠ w, t w i = 0 := finprod_eq_zero _ v (hv _) (Set.toFinite _)
    simp_rw [hr]
    simp only [finsum_zero]
    exact finprod_eq_zero _ v (by simp [hv]) (Set.toFinite _)

theorem pack [Finite V] [Finite S] [Finite I]
    (ne : L.Nonempty) (link : Linked q L) (g : I → Gates p q x y)
    (k : ℕ) (hk : Nat.card I ≤ 2 ^ k) (hz : ∀ e, y e ≤ z e)
    (hz' : ∀ e ∈ L, k + y e ≤ z e) :
    ∃ g' : Gates p q x z, ∀ a, g'.value a = ∑ᶠ i, (g i).value a := by
  classical
  have vw : Nonempty V := ⟨q ne.choose false⟩
  have make (e : S) :
      ∃ m : I → (Fin (y e) → Bool) ↪ (Fin (z e) → Bool),
      e ∈ L → ∀ b i j, b ∈ Set.range (m i) → b ∈ Set.range (m j) → i = j := by
    by_cases h : e ∈ L
    · let f : (I × (Fin (y e) → Bool)) ↪ (Fin (z e) → Bool) :=
        embedding (by
          simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, show Nat.card Bool = 2 by simp]
          refine le_trans (Nat.mul_le_mul_right _ hk) ?_
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (hz' e h))
      refine ⟨fun i => ⟨fun a => f (i, a), fun _ _ he => congrArg Prod.snd (f.injective he)⟩, ?_⟩
      rintro _ b i j ⟨a, rfl⟩ ⟨c, hc⟩
      exact congrArg Prod.fst (f.injective hc.symm)
    · exact ⟨fun _ => embedding (by
        simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (hz e)), fun he => (h he).elim⟩
  choose m hm using make
  choose w val cond using fun i => widen (g i) (fun e => m e i)
  have hs (a b v) {i j} (hi : (w i).table v a b ≠ 0) (hj : (w j).table v a b ≠ 0) :
      i = j := by
    rcases link.touches ne v with ⟨e, he, d, rfl⟩
    exact hm e he _ i j (cond _ _ _ _ _ hi) (cond _ _ _ _ _ hj)
  refine ⟨⟨fun v a b => ∑ᶠ i, (w i).table v a b, ?_, ?_⟩, ?_⟩
  · intro v a b
    by_cases h : ∀ i, (w i).table v a b = 0
    · simp [h]
    · push Not at h
      rcases h with ⟨i, hi⟩
      rw [finsum_eq_single _ i]
      · exact (w i).bound ..
      · intro j n
        by_contra hj
        exact n (hs _ _ _ hj hi)
  · intro v a a' b b' ha hb
    exact finsum_congr fun i => (w i).agree ha hb
  · intro a
    simp_rw [← val, Gates.value]
    rw [swap_sums (A := I)]
    refine finsum_congr fun b => fuse_prod _ (fun v => hs a (paired b) v) (fun f hf => link.const f ?_)
    intro e he
    exact hm e he (b e) _ _ (cond _ _ (paired b) e false (hf _))
      (cond _ _ (paired b) e true (hf _))

private theorem delta [Finite V] [Nonempty V] (a : Pegs x) (c : ℤ) (hc : |c| ≤ 1) :
    ∃ g : Gates p q x (fun _ => 0), ∀ b, g.value b = ({a} : Set (Pegs x)).indicator (fun _ => c) b := by
  classical
  inhabit V
  let o : V := default
  refine ⟨⟨fun v b _ => if Agree p v b a then (if v = o then c else 1) else 0, ?_, ?_⟩, ?_⟩
  · intro v b s
    split
    · split <;> simp [hc]
    · simp
  · intro v b b' _ _ h _
    have : Agree p v b a ↔ Agree p v b' a :=
      ⟨fun e i d h' => (h i d h').symm.trans (e i d h'), fun e i d h' => (h i d h').trans (e i d h')⟩
    rw [this]
  · intro b
    rw [Gates.value, finsum_eq_single _ (fun _ _ => true)]
    · dsimp
      by_cases h : ∀ v, Agree p v b a
      · have e : b = a := funext fun i => funext fun d => h _ i d rfl
        rw [finprod_eq_single _ o (fun v hv => by simp [h, hv])]
        simp [h, show b ∈ ({a} : Set _) from e]
      · have n : b ≠ a := by rintro rfl; exact h fun _ _ _ _ => rfl
        push Not at h
        rcases h with ⟨v, hv⟩
        rw [finprod_eq_zero _ v (by simp [hv]) (Set.toFinite _)]
        simp [n]
    · intro b h
      exact (h (funext fun i => funext fun d => Fin.elim0 d)).elim

theorem sum_sigma {A : Type} {B : A → Type} {R : Type} [Finite A] [∀ a, Finite (B a)]
    [AddCommMonoid R] (f : (Σ a, B a) → R) :
    ∑ᶠ i, f i = ∑ᶠ a, ∑ᶠ b, f ⟨a, b⟩ := by
  let := Fintype.ofFinite A
  let := fun a => Fintype.ofFinite (B a)
  simp only [finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma f

theorem dense [Finite V] [Finite S] [Finite D]
    (ne : L.Nonempty) (link : Linked q L) (k : ℕ)
    (hz : ∀ e ∈ L, 2 * (∑ᶠ i, x i) + k ≤ z e)
    (c : Pegs x → ℤ) (hc : ∀ a, |c a| ≤ 2 ^ k) :
    ∃ g : Gates p q x z, ∀ a, g.value a = c a := by
  classical
  have vw : Nonempty V := ⟨q ne.choose false⟩
  choose g hg using fun a => delta (p := p) (q := q) a (Int.sign (c a)) (by
    rcases lt_trichotomy (c a) 0 with h|h|h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [h]
    · simp [Int.sign_eq_one_of_pos h])
  let T := Σ a, Fin (c a).natAbs
  let := Fintype.ofFinite (Pegs x)
  have ht : Nat.card T ≤ 2 ^ (2 * (∑ᶠ i, x i) + k) := by
    rw [pow_add, ← card_pegs, Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Pegs x, 2 ^ k := Finset.sum_le_sum fun a _ => by
        rw [Nat.card_fin]
        rw [← Int.ofNat_le]
        simpa using hc a
      _ = _ := by simp [Nat.card_eq_fintype_card]
  obtain ⟨w, hw⟩ := pack (z := z) ne link (fun i : T => g i.1) _ ht (fun _ => Nat.zero_le _) hz
  refine ⟨w, fun a => ?_⟩
  rw [hw, sum_sigma, finsum_eq_single _ a]
  · simp only [hg]
    rw [finsum_eq_sum_of_fintype]
    simpa [mul_comm] using Int.sign_mul_natAbs (c a)
  · intro b hb
    simp [hg, hb.symm]

end OAI.Geometry.Langlands.EF.Template
