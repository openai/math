module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitSpace

/-!
# Splitting off observed digits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs

variable {α β : Type}

theorem ListBound.prod {o p : Obs α} {o' p' : Obs β} {d d' : ℕ}
    (h : o.ListBound p d) (h' : o'.ListBound p' d') :
    (o.prod o').ListBound (p.prod p') (d * d') := by
  rintro ⟨a, a'⟩
  obtain ⟨s, hs, h⟩ := h a
  obtain ⟨s', hs', h'⟩ := h' a'
  refine ⟨s ×ˢ s', (Finset.card_product ..).le.trans (Nat.mul_le_mul hs hs'), ?_⟩
  rintro ⟨b, b'⟩ ⟨hb, hb'⟩
  obtain ⟨c, hc, h⟩ := h b hb
  obtain ⟨c', hc', h'⟩ := h' b' hb'
  exact ⟨(c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, h, h'⟩

/-- Discard all information. -/
def blank : Obs α where
  rel _ _ := True
  equivalence := by constructor <;> simp
  balanced _ _ := rfl

@[simp] theorem blank_rel (a b : α) : blank a b := trivial

theorem digits_blank (q : ℕ) : (blank (α := α)).Digits q 0 := fun _ => by simp

theorem prod_blank (o : Obs α) :
    o.prod blank = o.fst (β := β) := by ext; simp

attribute [local instance] FinAlphabet.finite FinAlphabet.nonempty

theorem FinAlphabet.of_dvd [FinAlphabet α] (h : Nat.card β ∣ Nat.card α) : FinAlphabet β :=
  ⟨Nat.pos_of_dvd_of_pos h pos⟩

variable (o : Obs α)

theorem out_surj : Function.Surjective o.out := Quotient.mk_surjective

variable [FinAlphabet α]

theorem ListBound.pos {o p : Obs α} {d : ℕ} (h : o.ListBound p d) : 0 < d := by
  obtain ⟨a⟩ := FinAlphabet.nonempty α
  obtain ⟨s, hs, h⟩ := h a
  obtain ⟨b, hb, -⟩ := h a (p.refl a)
  exact (Finset.card_pos.mpr ⟨_, hb⟩).trans_le hs

private theorem split_out (a : α) :
    ∃ e : α ≃ o.Output × {b // o a b}, ∀ x, (e x).1 = o.out x := by
  have h (y : o.Output) : Nonempty ({b // o.out b = y} ≃ {b // o a b}) := by
    apply Finite.card_eq.mp
    obtain ⟨c, rfl⟩ := o.out_surj y
    rw [o.balanced a c]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => eq_comm.trans (o.out_eq ..)))
  exact ⟨(Equiv.sigmaFiberEquiv o.out).symm.trans
    ((Equiv.sigmaCongrRight (fun y => (h y).some)).trans (Equiv.sigmaEquivProd ..)),
    fun _ => rfl⟩

theorem card_output (a : α) :
    Nat.card α = Nat.card o.Output * Nat.card {b // o a b} :=
  (Nat.card_congr (o.split_out a).choose).trans (Nat.card_prod ..)

theorem finAlphabet_output : FinAlphabet o.Output :=
  FinAlphabet.of_dvd (α := α) ⟨_, o.card_output (Classical.ofNonempty)⟩

theorem exists_split :
    ∃ (U V : Type) (_ : FinAlphabet U) (_ : FinAlphabet V) (e : α ≃ U × V),
      o = full.fst.comap e := by
  obtain ⟨a⟩ := FinAlphabet.nonempty α
  obtain ⟨e, he⟩ := o.split_out a
  refine ⟨_, _, o.finAlphabet_output, FinAlphabet.of_dvd (α := α)
    ⟨_, (o.card_output a).trans (mul_comm ..)⟩, e, ?_⟩
  ext
  simp [he]

theorem digits_iff (q k : ℕ) : o.Digits q k ↔ Nat.card o.Output = q ^ k := by
  constructor
  · obtain ⟨a⟩ := FinAlphabet.nonempty α
    intro h
    have : Nonempty {b // o a b} := ⟨a, o.refl a⟩
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
      (((o.card_output a).trans (mul_comm ..)).symm.trans (h a).symm)
  · intro h a
    rw [← h, mul_comm, ← card_output]

theorem length : o.Digits (Nat.card o.Output) 1 :=
  (o.digits_iff _ _).mpr (by simp)

theorem output_pos : 0 < Nat.card o.Output := @FinAlphabet.card_pos _ o.finAlphabet_output

theorem Digits.entropy {o : Obs α} {q k : ℕ} (h : o.Digits q k) :
    o.entropy = k * Real.log q := by
  simp [Obs.entropy, (o.digits_iff q k).mp h]

@[simp] theorem entropy_blank : (blank (α := α)).entropy = 0 := by
  simp [(digits_blank 2).entropy]

theorem entropy_nonneg : 0 ≤ o.entropy := by
  exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr o.output_pos)

theorem entropy_le : o.entropy ≤ Real.log (Nat.card α) := by
  apply Real.log_le_log
  · exact_mod_cast @FinAlphabet.card_pos _ o.finAlphabet_output
  · exact_mod_cast Nat.card_le_card_of_surjective _ o.out_surj

theorem entropy_full : (full (α := α)).entropy = Real.log (Nat.card α) := by
  simpa using (digits_full (pow_one (Nat.card α)).symm).entropy

variable [FinAlphabet β]

@[simp] theorem entropy_comap (e : β ≃ α) : (o.comap e).entropy = o.entropy := by
  exact ((o.length.comap e).entropy).trans o.length.entropy.symm

@[simp] theorem entropy_prod (p : Obs β) :
    (o.prod p).entropy = o.entropy + p.entropy := by
  have h : (o.prod p).Digits (Nat.card o.Output * Nat.card p.Output) 1 := fun a => by
    simp only [prod_rel, card_prod]
    conv_rhs => rw [Nat.card_prod]
    rw [pow_one, mul_mul_mul_comm, mul_comm _ (Nat.card o.Output),
      mul_comm _ (Nat.card p.Output), ← card_output, ← card_output]
  rw [h.entropy, Nat.cast_one, one_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast o.output_pos.ne') (by exact_mod_cast p.output_pos.ne')]
  rfl

@[simp] theorem entropy_fst : (o.fst (β := β)).entropy = o.entropy := by
  rw [← prod_blank, entropy_prod, entropy_blank, add_zero]

omit [FinAlphabet α] in
/-- If only the first coordinate was used, descend to it. -/
theorem exists_fst (p : Obs (α × β)) (h : ∀ x y, x.1 = y.1 → p x y) :
    ∃ q : Obs α, p = q.fst := by
  obtain ⟨b⟩ := FinAlphabet.nonempty β
  let r (x y : α) := p (x, b) (y, b)
  have w (x y : α × β) : p x y ↔ r x.1 y.1 :=
    ⟨fun e => p.trans (h _ x rfl) (p.trans e (h _ _ rfl)),
     fun e => p.trans (h x (x.1, b) rfl) (p.trans e (h _ _ rfl))⟩
  have card (x : α) :
      Nat.card {y // r x y} * Nat.card β = Nat.card {y // p (x, b) y} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
      (Equiv.subtypeEquivRight (fun y => (w (x, b) y).symm)))
  have bal (x y : α) : Nat.card {z // r x z} = Nat.card {z // r y z} := by
    apply Nat.eq_of_mul_eq_mul_right (FinAlphabet.card_pos β)
    rw [card, card, p.balanced (x, b) (y, b)]
  exact ⟨⟨r, ⟨fun _ => p.refl _, p.symm, p.trans⟩, bal⟩, by ext; exact w ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs
