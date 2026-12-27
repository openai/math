module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Diagonal

/-! Direct-sum law by histogram grouping. Take powers `n=2^k−1`:
the number of histogram slots is exactly `2^(k*|L|)`, allowing
binary-tree error linear in k. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

section LSE

variable {α β : Type*} [Finite α] [Finite β] (w : ℝ)

@[simp] theorem lse_eq_bot (f : α → WithBot ℝ) : lse w f = ⊥ ↔ ∀ i, f i = ⊥ := by
  constructor
  · intro h i
    exact le_bot_iff.mp ((le_lse w f i).trans_eq h)
  intro h
  rcases le_or_gt w 0 with hw|hw
  · exact le_bot_iff.mp ((lse_nonpos_le hw ..).mpr (fun i => (h i).le))
  exact le_bot_iff.mp ((lse_le hw.le (fun i => (h i).le)).trans (by simp))

@[simp] theorem lse_empty [IsEmpty α] (f : α → WithBot ℝ) : lse w f = ⊥ :=
  (lse_eq_bot ..).mpr isEmptyElim

theorem lse_singleton [Subsingleton α] (f : α → WithBot ℝ) (i : α) :
    lse w f = f i := by
  rcases le_or_gt w 0 with hw|hw
  · exact le_antisymm ((lse_nonpos_le hw ..).mpr fun j => by rw [Subsingleton.elim j i])
      (le_lse ..)
  let : Unique α := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
  apply (wbExpScaled w hw).injective
  simp [wbExpScaled_lse,finsum_eq_sum_of_fintype,Subsingleton.elim default i]

theorem lse_equiv (f : α → WithBot ℝ) (g : β → WithBot ℝ)
    (e : α ≃ β) (h : ∀ i, f i = g (e i)) :
    lse w f = lse w g := by
  rcases le_or_gt w 0 with hw|hw
  · exact le_antisymm
      ((lse_nonpos_le hw ..).mpr fun i => (h i).trans_le (le_lse ..))
      ((lse_nonpos_le hw ..).mpr fun j => by obtain ⟨i,rfl⟩ := e.surjective j; rw [← h]; exact le_lse ..)
  apply (wbExpScaled w hw).injective
  rw [wbExpScaled_lse,wbExpScaled_lse, ← finsum_comp_equiv e (f := fun j => wbExpScaled w hw (g j))]
  exact finsum_congr fun i => congrArg _ (h i)

theorem lse_sigma {γ : α → Type*} [∀ i, Finite (γ i)] (f : (Σ i, γ i) → WithBot ℝ) :
    lse w f = lse w (fun i => lse w (fun j => f ⟨i,j⟩)) := by
  rcases le_or_gt w 0 with hw|hw
  · exact eq_of_forall_ge_iff (fun x => by simp [lse_nonpos_le hw, Sigma.forall])
  let := Fintype.ofFinite α
  let : ∀ i, Fintype (γ i) := fun _ => Fintype.ofFinite _
  apply (wbExpScaled w hw).injective
  simp [wbExpScaled_lse,finsum_eq_sum_of_fintype,Fintype.sum_sigma]

theorem lse_prod (f : α × β → WithBot ℝ) :
    lse w f = lse w (fun i => lse w (fun j => f (i,j))) :=
  (lse_equiv w f (fun x : Σ _ : α, β => f (x.1,x.2))
    (Equiv.sigmaEquivProd ..).symm (fun _ => rfl)).trans (lse_sigma ..)

theorem exists_lse_nonpos [Nonempty α] {w : ℝ} (hw : w ≤ 0) (f : α → WithBot ℝ) :
    ∃ i, lse w f = f i := by
  let := Fintype.ofFinite α
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,le_antisymm ((lse_nonpos_le hw ..).mpr fun j => h j (Finset.mem_univ _)) (le_lse ..)⟩

theorem lse_add (f : α → WithBot ℝ) (x) :
    lse w (fun i => f i + x) = lse w f + x := by
  cases isEmpty_or_nonempty α
  · simp
  rcases le_or_gt w 0 with hw|hw
  · obtain ⟨i,hi⟩ := exists_lse_nonpos hw f
    refine le_antisymm ((lse_nonpos_le hw ..).mpr fun j => ?_) ?_
    · exact add_le_add (le_lse ..) le_rfl
    rw [hi]; exact le_lse w (fun i => f i + x) i
  let := Fintype.ofFinite α
  apply (wbExpScaled w hw).injective
  simp [wbExpScaled_lse,wbExpScaled_add,finsum_eq_sum_of_fintype,Finset.sum_mul]

theorem add_lse (f : α → WithBot ℝ) (x) :
    lse w (fun i => x + f i) = x + lse w f := by simpa [add_comm x] using lse_add w f x

theorem lse_words (f : α → WithBot ℝ) (n : ℕ) :
    lse w (fun x : Fin n → α => ∑ i, f (x i)) = n • lse w f := by
  induction n with
  | zero => rw [lse_singleton _ _ (fun i => Fin.elim0 i)]; simp
  | succ n ih =>
    rw [lse_equiv w _ (fun z : α × (Fin n → α) => f z.1 + ∑ i, f (z.2 i))
      (Fin.consEquiv _).symm (fun x => Fin.sum_univ_succ (fun i => f (x i))), lse_prod]
    simp only [add_lse,ih,lse_add,succ_nsmul']

end LSE

/-- Propagate a binary loss through sums over a power of two. -/
theorem binary_loss {G : Type*} [AddCommMonoid G]
    (f : G → WithBot ℝ) (C : ℝ)
    (h : ∀ x y, f (x+y) ≤ max (f x) (f y) + C)
    {L : Type*} [Finite L] (n : ℕ) (hn : Nat.card L = 2^n)
    {x : L → G} {A} (hx : ∀ i, f (x i) ≤ A) :
    f (∑ᶠ i, x i) ≤ A + ↑(n * C) := by
  suffices base : ∀ k : ℕ, ∀ v : Fin (2^k) → G, (∀ i, f (v i) ≤ A) →
      f (∑ i, v i) ≤ A + ↑(k * C) by
    rw [← finsum_comp_equiv (Finite.equivFinOfCardEq hn).symm,
      finsum_eq_sum_of_fintype]
    exact base n _ (fun _ => hx _)
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    intro v hv
    simpa using hv 0
  | succ k ih =>
    rw [pow_succ,mul_two]
    intro v hv
    rw [Fin.sum_univ_add,Nat.cast_succ,add_one_mul,WithBot.coe_add,← add_assoc]
    exact (h ..).trans (add_le_add (max_le (ih _ (fun _ => hv _)) (ih _ (fun _ => hv _))) le_rfl)

theorem le_of_binary_loss {x y : WithBot ℝ} (C : ℝ)
    (h : ∀ k n : ℕ, n+1 = 2^k → n • x ≤ n • y + ↑(k*C)) :
    x ≤ y := by
  induction y with
  | bot => simpa using h 1 1 (by decide)
  | coe y =>
    induction x with
    | bot => exact bot_le
    | coe x =>
      rw [WithBot.coe_le_coe]
      by_contra! e
      obtain ⟨j,hj⟩ := exists_nat_gt (max 0 (2*C/(x-y)))
      have ⟨hj,hj'⟩ := max_lt_iff.mp hj
      let n := 2^(j+j)-1
      have hn : n+1 = 2^(j+j) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
      have jn : (j:ℝ)^2 ≤ n := by
        have he : j+1 ≤ 2^j := Nat.lt_two_pow_self
        rw [pow_add] at hn
        exact_mod_cast show j^2 ≤ n by nlinarith only [hn, Nat.mul_le_mul he he]
      have a := h (j+j) n hn
      rw [← WithBot.coe_nsmul,← WithBot.coe_nsmul,← WithBot.coe_add,
        WithBot.coe_le_coe,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add] at a
      have b := mul_le_mul_of_nonneg_right jn (sub_nonneg.mpr e.le)
      have c := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr e)).mp hj') hj
      linarith only [a,b,c]

namespace TF

variable [Field K] (F : TF P K) [Finite L] {s : Finset P} {u : Ten P K}

theorem repeat_stack {v : Ten P K} (hu : Ten.IsStack s (fun _ : L => v) u) :
    F u = lse (F.width s) (fun _ : L => F v) := by
  cases isEmpty_or_nonempty L
  · rw [lse_empty,eq_bot_iff,hu.nz_iff]
    simp
  rw [F.stack_eq hu (Ten.isStack_repeat hu.ne v (hu.on_src Classical.ofNonempty) _),
    F.mul, F.diag, lse_const L (F.width_nonneg s)]

private theorem grouped {M : L → Type} [∀ l, Finite (M l)]
    (t : L → Ten P K) (hu : Ten.IsStack s (fun z : Σ l, M l => t z.1) u)
    (n : ℕ) (hn : Nat.card L = 2^n)
    (C : ℝ) (hC : ∀ b : Box P, b.On s → ∀ x y : b.I → K,
      F (b.tensor (x+y)) ≤ max (F (b.tensor x)) (F (b.tensor y)) + C) :
    let z := lse (F.width s) (fun x : Σ l, M l => F (t x.1))
    F u ≤ z + ↑(n*C) ∧ z ≤ F u + ↑(F.width s * (n * Real.log 2)) := by
  obtain ⟨k,hk,hs,he⟩ := hu.partition F.logVal.gate
  dsimp only
  rw [lse_sigma]
  simp only [← show ∀ l, F (u.tensor ((k l).act u.val)) =
    lse (F.width s) (fun _ : M l => F (t l)) from fun l => F.repeat_stack (hs l)]
  constructor
  · change F (u.tensor u.val) ≤ _
    exact (F.apply_mk_congr he).trans_le <|
      binary_loss (fun x => F (u.tensor x)) C (hC _ hu.on) n hn
        (fun l => le_lse _ (fun i => F (u.tensor ((k i).act u.val))) l)
  · have := lse_le (F.width_nonneg s) (fun l => F.act_le _ (hk l) u.val)
    rwa [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at this

private theorem histogram_price (t : L → Ten P K) (w : ℝ) (n : ℕ) :
    lse w (fun x : Σ m : L → Fin (n+1), Ten.WordsOf m =>
      F (Ten.pi fun l => t l ^ (x.1 l : ℕ))) =
      n • lse w (fun l => F (t l)) := by
  rw [← lse_words]
  refine lse_equiv _ _ _ (Equiv.sigmaFiberEquiv hist) (fun z => ?_)
  rw [← F.iso (Ten.Iso.histogram t z.2.1 z.1 z.2.2), F.pi, finsum_eq_sum_of_fintype]
  rfl

/-- Exact direct-sum law. -/
theorem stack {t : L → Ten P K} (hu : Ten.IsStack s t u) :
    F u = lse (F.width s) (fun l => F (t l)) := by
  obtain ⟨C,hC⟩ := F.add_bound s
  let z := lse (F.width s) (fun l => F (t l))
  have both (k n : ℕ) (h : n+1 = 2^k) :
      n • F u ≤ n • z + ↑(k * (Nat.card L * C)) ∧
      n • z ≤ n • F u + ↑(k * (F.width s * (Nat.card L * Real.log 2))) := by
    have e : Nat.card (L → Fin (n+1)) = 2^(k * Nat.card L) := by
      rw [Nat.card_fun,Nat.card_fin,h,pow_mul]
    have H := F.grouped (fun m => Ten.pi fun l => t l ^ (m l : ℕ))
      (hu.histogram n) _ e C hC
    dsimp only at H
    rw [F.pow,F.histogram_price,Nat.cast_mul,mul_assoc,mul_assoc,mul_left_comm (F.width s)] at H
    exact H
  exact le_antisymm (le_of_binary_loss _ fun _ _ h => (both _ _ h).1)
    (le_of_binary_loss _ fun _ _ h => (both _ _ h).2)

theorem dsum (hs : s.Nonempty) (t : L → Ten P K) (ht : ∀ l, (t l).On s) :
    F (Ten.dsum s t) = lse (F.width s) (fun l => F (t l)) :=
  F.stack (Ten.isStack_dsum hs t ht)

variable [Finite P] [Nonempty P]

theorem add (t u : Ten P K) :
    F (t+u) = lse (F.width (full P)) (fun i : Bool => cond i (F t) (F u)) := by
  rw [F.stack (Ten.isStack_add ..)]
  exact congrArg _ (funext (by rintro (_|_) <;> rfl))

end TF

theorem wbExpScaled_one (x) : wbExpScaled 1 one_pos x = wbExp x := by
  change wbExp (wbScale 1⁻¹ x) = _
  simp

theorem wbExp_lse {L : Type*} [Finite L] (f : L → WithBot ℝ) :
    wbExp (lse 1 f) = ∑ᶠ l, wbExp (f l) := by
  simpa [wbExpScaled_one] using wbExpScaled_lse one_pos f

namespace TF.Normalized

variable [Field K] [Finite P] {F : TF P K} (h : F.Normalized)

include h

theorem exp_add [Nonempty P] (t u : Ten P K) :
    wbExp (F (t+u)) = wbExp (F t) + wbExp (F u) := by
  rw [F.add,h.2,wbExp_lse,finsum_eq_sum_of_fintype,Fintype.sum_bool]
  rfl

theorem exp_diag (L : Type) [Finite L] :
    wbExp (F (Ten.diag K (full P) L)) = Nat.card L := by
  cases isEmpty_or_nonempty L
  · rw [(F.eq_bot_iff _).mpr (by rwa [Ten.diag_nz_iff, not_nonempty_iff])]
    simp
  rw [F.diag,h.2,← wbExpScaled_one]
  exact wbExpScaled_log_nat _ Nat.card_pos.ne'

end TF.Normalized
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
