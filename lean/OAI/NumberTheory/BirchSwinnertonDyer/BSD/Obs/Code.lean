module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.Digits

/-!
# Observations read from an encoding
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs

variable {α ι : Type} {q : ℕ}

theorem DigitCode.card [Fintype ι] (e : DigitCode α ι q) : Nat.card α = q ^ Fintype.card ι := by
  rw [Nat.card_congr e, Nat.card_fun]
  simp

/-- Observation of the digits indexed by S in encoding e. -/
noncomputable def ofCode (e : DigitCode α ι q) (S : Finset ι) : Obs α := by
  classical
  exact full.fst.comap (e.trans (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin q)))

@[simp] theorem ofCode_rel (e : DigitCode α ι q) (S : Finset ι) (a b : α) :
    ofCode e S a b ↔ ∀ i ∈ S, e a i = e b i := by
  classical
  simp [ofCode, funext_iff]

theorem digits_ofCode (e : DigitCode α ι q) (S : Finset ι) : (ofCode e S).Digits q S.card := by
  classical
  unfold ofCode
  apply Digits.comap
  apply Digits.fst
  apply digits_full
  rw [Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

variable {base : DigitCode α ι q} {time : ι → ℕ} {o : Obs α} {S : Finset ι}

theorem DigitEncoded.exists_eq_ofCode (h : DigitEncoded base time o S) :
    ∃ e : DigitCode α ι q, o = ofCode e S ∧
      ∀ t a b, (∀ i, time i < t → e a i = e b i) ↔
        ∀ i, time i < t → base a i = base b i := by
  obtain ⟨_, e, h, hpre⟩ := h
  refine ⟨e, ?_, hpre⟩
  ext a b
  rw [ofCode_rel, h]

theorem DigitEncoded.digits (h : DigitEncoded base time o S) : o.Digits q S.card := by
  obtain ⟨e, rfl, _⟩ := h.exists_eq_ofCode
  exact digits_ofCode _ _

theorem digitEncoded_full [Fintype ι] (base : DigitCode α ι q) (time : ι → ℕ) :
    DigitEncoded base time full Finset.univ := by
  refine ⟨by simp, base, ?_, by simp⟩
  simp [← funext_iff]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs
