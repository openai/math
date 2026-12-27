module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs

/-!
# Digits
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs

variable {α β : Type} (o : Obs α) {δ : Sort*} {q : ℕ}

/-- The observation reveals k base-q digits. -/
def Digits (q k : ℕ) : Prop :=
  ∀ a, Nat.card {b // o a b} * q ^ k = Nat.card α

theorem Digits.comap {o : Obs α} {k : ℕ} (h : o.Digits q k) (e : β ≃ α) : (o.comap e).Digits q k :=
  fun a => by
    simp only [comap_rel]
    rw [Nat.card_congr e,
      Nat.card_congr (e.subtypeEquiv (q := o (e a)) (fun _ => Iff.rfl)), h (e a)]

theorem Digits.fst {o : Obs α} {k : ℕ} (h : o.Digits q k) : (o.fst (β := β)).Digits q k :=
  fun a => by
    simp only [fst_rel]
    rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod,
      mul_right_comm, h a.1, Nat.card_prod]

theorem digits_ofFun (f : α → δ) (num q k : ℕ) (h)
    (hk : num * q ^ k = Nat.card α) : (ofFun f num h).Digits q k := fun a => by
  simpa only [ofFun_rel, h a] using hk

theorem digits_full {k : ℕ} (h : Nat.card α = q ^ k) : (full (α := α)).Digits q k :=
  digits_ofFun _ _ _ _ _ (by rw [one_mul, h])

/-- An encoding by base-q strings indexed by ι. -/
abbrev DigitCode (α ι : Type) (q : ℕ) := α ≃ (ι → Fin q)

/-- Observation of positions S (a union of time blocks) in an encoding preserving
the partition into prefixes at each block boundary. -/
def DigitEncoded {ι : Type} (base : DigitCode α ι q) (time : ι → ℕ) (o : Obs α) (S : Finset ι) :
    Prop :=
  (∀ i j, time i = time j → i ∈ S → j ∈ S) ∧
  ∃ e : DigitCode α ι q,
    (∀ a b, o a b ↔ ∀ i ∈ S, e a i = e b i) ∧
    ∀ t a b, (∀ i, time i < t → e a i = e b i) ↔
      ∀ i, time i < t → base a i = base b i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs
