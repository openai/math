import OAI.NumberTheory.Beal.SmallSignatures

set_option autoImplicit false
namespace OAI.NumberTheory.Beal

private lemma shrink (a : ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∃ i b : ℕ, ReducedExponent i ∧ a^x = b^i := by
  have d : ∃ i, ReducedExponent i ∧ i ∣ x := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hx with h | ⟨p,hp,d,z,hz⟩
    · exact ⟨4, ⟨by decide, Or.inr rfl⟩, h⟩
    · exact ⟨p, ⟨by have := hp.two_le; omega, Or.inl hp⟩, d⟩
  obtain ⟨i,hi,q,e⟩ := d
  exact ⟨i,a^q,hi, by rw [← pow_mul, e, Nat.mul_comm]⟩

/-- Beal's conjecture follows if every sorted triple of reduced exponents excludes
primitive sums in all orders. -/
theorem conjecture_of_sorted_exclusions
    (H : ∀ i j k, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → Exclude i j k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  intro a b c x y z ha hb hc hx hy hz e
  by_contra fail
  have hab : (a^x).Coprime (b^y) := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have pc : p ∣ c^z := e ▸ dvd_add pa pb
    exact fail ⟨p,hp,hp.dvd_of_dvd_pow pa, hp.dvd_of_dvd_pow pb, hp.dvd_of_dvd_pow pc⟩
  have h : PrimitiveSum (a^x) (b^y) (c^z) :=
    ⟨pow_pos ha _, pow_pos hb _, pow_pos hc _, hab,
     by rw [← e]; exact Nat.coprime_add_self_right.mpr hab.symm,
     by rw [← e, Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hab,
     Or.inr (Or.inr e.symm)⟩
  obtain ⟨i, a', hi, ei⟩ := shrink a hx
  obtain ⟨j, b', hj, ej⟩ := shrink b hy
  obtain ⟨k, c', hk, ek⟩ := shrink c hz
  rw [ei, ej, ek] at h
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact H i j k hi hj hk ij jk h
    rcases le_total i k with ik | ki
    · exact H i k j hi hk hj ik kj h.acb
    · exact H k i j hk hi hj ki ij h.cab
  rcases le_total i k with ik | ki
  · exact H j i k hj hi hk ji ik h.bac
  rcases le_total j k with jk | kj
  · exact H j k i hj hk hi jk ki h.bca
  · exact H k j i hk hj hi kj ji h.cba

/-- Beal's conjecture follows by excluding four families of sorted reduced signatures.
They are `i ≥ 4 ∨ j ≥ 5`, `(3,3,p)` for primes `p ≥ 5`, `(3,4,5)` and `(3,4,p)`
for primes `p ≥ 7`. The exclusions for `(3,3,3)`, `(3,3,4)` and `(3,4,4)` are in
`SmallSignatures`. -/
theorem conjecture_of_signature_families
    (hbulk : ∀ ⦃i j k⦄, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → (i ≥ 4 ∨ j ≥ 5) → Exclude i j k)
    (h33 : ∀ ⦃k : ℕ⦄, k.Prime → 5 ≤ k → Exclude 3 3 k)
    (h345 : Exclude 3 4 5)
    (h34 : ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  apply conjecture_of_sorted_exclusions
  intro i j k hi hj hk ij jk
  by_cases hb : i≥4 ∨ j≥5
  · exact hbulk hi hj hk ij jk hb
  have hi3 : i=3 := by have := hi.1; omega
  subst i
  rcases (show j=3 ∨ j=4 by omega) with rfl | rfl
  · rcases (show k=3 ∨ k=4 ∨ k≥5 by omega) with rfl | rfl | hk5
    · exact exclude333
    · exact exclude334
    · exact h33 (hk.2.resolve_right (by omega)) hk5
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k≥7 by omega) with rfl | rfl | rfl | hk7
  · exact exclude344
  · exact h345
  · exact ((by decide : ¬ Nat.Prime 6) (hk.2.resolve_right (by decide))).elim
  · exact h34 (hk.2.resolve_right (by omega)) hk7

end OAI.NumberTheory.Beal
