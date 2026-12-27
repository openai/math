module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Arith.Field

/-!
# Primes of small norm in the octic field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Arith.Frame

set_option autoImplicit false

open NumberField

variable {L : Type} [Field L] [NumberField L] (s : Frame L)

/-- Coordinates of Dⁿ. -/
private def orbit : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => let z := orbit n; (z.1 * 5 - z.2 * 10, z.1 * 10 + z.2 * 5)

private def A (n : ℕ) : ℤ := (orbit n).1 - 1
private def B (n : ℕ) : ℤ := (orbit n).2

private lemma identity (n : ℕ) :
    s.t ^ (4 * n) - 1 = (A n : 𝓞 L) + (B n : 𝓞 L) * s.i := by
  induction n with
  | zero => simp [A, B, orbit]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, s.fourth, sub_eq_iff_eq_add.mp ih]
    simp only [A, B, orbit]
    push_cast
    linear_combination (10 * ((orbit n).2 : 𝓞 L)) * s.sq

private lemma test : ∀ n : Fin 23, 0 < n.val →
    4 * n.val+1 ∣ (A n ^ 2 + B n ^ 2).toNat ^ 4 →
    n.val = 3 ∨ n.val = 4 ∨ n.val = 7 ∨ n.val = 22 := by
  decide +kernel

variable {P : Ideal (𝓞 L)}

lemma norm_dvd {x} (hx : x ∈ P) : P.absNorm ∣ size x := by
  rw [← absNorm]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)

private lemma fermat (hp : P.IsPrime) (hn : P ≠ ⊥) (h : 10 ∉ P) :
    ∃ n, 0 < n ∧ P.absNorm = 4 * n+1 ∧ s.t ^ (4 * n) - 1 ∈ P := by
  have : P.IsMaximal := hp.isMaximal hn
  have : Finite (𝓞 L ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 L ⧸ P)
  let f := Ideal.Quotient.mk P
  have nz : (10 : 𝓞 L ⧸ P) ≠ 0 := by
    rw [← map_ofNat f]
    exact Ideal.Quotient.eq_zero_iff_mem.not.mpr h
  have ei := congrArg f s.sq
  have et := congrArg f s.fourth
  simp only [map_pow, map_neg, map_one, map_add, map_ofNat, map_mul] at ei et
  have qi : orderOf (f s.i) = 4 := by
    change _ = 2 ^ (1+1 : ℕ)
    exact orderOf_eq_prime_pow (by grind) (by grind)
  have hi : f s.i ≠ 0 := by grind
  have ht : f s.t ≠ 0 := by
    intro z
    rw [z] at et
    apply pow_ne_zero 3 nz
    linear_combination -(40 - 80 * f s.i) * et + 800 * ei
  have d := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hi)
  rw [qi] at d
  obtain ⟨n, hn⟩ := d
  have e : P.absNorm = Fintype.card (𝓞 L ⧸ P) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  have l := Fintype.one_lt_card (α := 𝓞 L ⧸ P)
  exact ⟨n, by omega, by omega, Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, map_pow, map_one, ← hn, FiniteField.pow_card_sub_one_eq_one _ ht, sub_self])⟩

def Allowed (q c : ℕ) : Prop :=
  c = 4 ∨ c = 20 ∨ c = 100 ∨ (c = 884 ∧ q = 89)

def Witness (P : Ideal (𝓞 L)) : Prop :=
  ∃ x ∈ P, ∃ c, Allowed P.absNorm c ∧ size x = P.absNorm * c

private lemma row (hp : P.IsPrime) (n) (he : P.absNorm = 4 * n+1)
    (hm : (A n : 𝓞 L) + (B n : 𝓞 L) * s.i ∈ P)
    (a b g : ℤ) (u v : 𝓞 L) (c : ℕ)
    (hu : s.r u = u) (hv : s.r v = v)
    (ha : (4 * (n:ℤ)+1) ∣ a-g * A n)
    (hb : (4 * (n:ℤ)+1) ∣ b-g * B n)
    (hc : Allowed (4 * n+1) c)
    (hn : (a ^ 2+b ^ 2).toNat = (4 * n+1) * c)
    (hf : v ^ 4 - (5 + 10 * s.i) * u ^ 4 = (a : 𝓞 L) + (b : 𝓞 L) * s.i) :
    Witness P := by
  have div (z : ℤ) (hz : 4 * (n:ℤ)+1 ∣ z) : (z : 𝓞 L) ∈ P := by
    apply P.mem_of_dvd _ (Ideal.absNorm_mem P)
    rw [he]
    obtain ⟨y, rfl⟩ := hz; push_cast; exact dvd_mul_right ..
  let x := u * s.t-v
  have hx : x * s.r x * s.r (s.r x) * s.r (s.r (s.r x)) ∈ P := by
    rw [s.four_product hu hv, hf]
    have e : (a : 𝓞 L) + (b : 𝓞 L) * s.i =
        (g : 𝓞 L) * ((A n : 𝓞 L) + (B n : 𝓞 L) * s.i) +
        (algebraMap ℤ (𝓞 L) (a-g * A n) + algebraMap ℤ (𝓞 L) (b-g * B n) * s.i) := by
      simp
      ring
    rw [e]
    exact P.add_mem (P.mul_mem_left _ hm)
      (P.add_mem (div _ ha) (P.mul_mem_right _ (div _ hb)))
  have sx : size x = P.absNorm * c := by rw [s.linear_size hu hv a b hf, hn, ← he]
  rw [← he] at hc
  simp only [hp.mul_mem_iff_mem_or_mem] at hx
  rcases hx with ((h|h)|h)|h <;> exact ⟨_, h, c, hc, by simpa only [s.size_r]⟩

include s in
lemma small (hp : P.IsPrime) (hn : P ≠ ⊥) (h : 10 ∉ P) (hq : P.absNorm < 91) :
    Witness P := by
  obtain ⟨n, hn, he, hm⟩ := s.fermat hp hn h
  rw [s.identity] at hm
  have hd := norm_dvd hm
  rw [s.gauss, he] at hd
  have few : n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 22 := test ⟨n, by omega⟩ hn hd
  rcases few with rfl|rfl|rfl|rfl
  case' inl => apply s.row hp _ he hm (-12) (-34) 7 1 (1+2 * s.i) 100
  case' inr.inl => apply s.row hp _ he hm (-12) 14 9 1 (1-2 * s.i) 20
  case' inr.inr.inl => apply s.row hp _ he hm (-4) (-10) 4 1 1 4
  case' inr.inr.inr => apply s.row hp _ he hm 276 (-50) 80 (2+s.i) (-s.i) 884
  all_goals first
    | unfold Allowed; decide
    | decide
    | solve | simp [map_ofNat]
    | push_cast; grind [s.sq]

include s in
lemma over_nat (n : ℕ) (hn : (n : 𝓞 L) ∈ P) :
    P.absNorm ∣ n ^ 8 := by
  apply dvd_trans (norm_dvd hn)
  have e := s.gauss n 0
  have z : ((n : ℤ) ^ 2).toNat = n ^ 2 := by rw [← Nat.cast_pow, Int.toNat_natCast]
  simpa [z, ← pow_mul] using e.dvd

include s in
lemma lower (hp : P.IsPrime) (h : 10 ∉ P)
    {q c} (hc : Allowed q c) (hd : P.absNorm ∣ c) :
    P.absNorm < q := by
  have hm : (c : 𝓞 L) ∈ P := P.mem_of_dvd (Nat.cast_dvd_cast hd) (Ideal.absNorm_mem _)
  have h100 : 100 ∉ P := by
    rw [show (100 : 𝓞 L) = 10 * 10 by norm_num, hp.mul_mem_iff_mem_or_mem]
    simp [h]
  have h4 : 4 ∉ P := by
    intro e
    apply h100
    rw [show (100 : 𝓞 L) = 25 * 4 by norm_num]
    exact P.mul_mem_left _ e
  rcases hc with rfl|rfl|rfl|⟨rfl, rfl⟩ <;> push_cast at hm
  · exact (h4 hm).elim
  · exfalso; apply h100
    rw [show (100 : 𝓞 L) = 5 * 20 by norm_num]
    exact P.mul_mem_left _ hm
  · exact (h100 hm).elim
  rw [show (884 : 𝓞 L) = 4 * (13 * 17) by norm_num] at hm
  rcases hp.mem_or_mem ((hp.mem_or_mem hm).resolve_left h4) with h'|h'
  · have e : P.absNorm ∣ 13 := Nat.dvd_gcd hd (s.over_nat 13 (by simpa))
    exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) e) (by decide)
  · have e : P.absNorm ∣ 17 := Nat.dvd_gcd hd (s.over_nat 17 (by simpa))
    exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) e) (by decide)

private lemma exists_factor (I : Ideal (𝓞 L)) (hd : 29 ∣ I.absNorm) (hn : I.absNorm ∣ 116) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ 29 ∣ P.absNorm ∧ P.absNorm ∣ 116 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hn
  | h₂ I hu =>
    have e : I.absNorm = 1 := Nat.isUnit_iff.mp (hu.map Ideal.absNorm)
    simp [e] at hd
  | h₃ I P _ hp ih =>
    rw [map_mul] at hd hn
    rcases (by decide : Nat.Prime 29).dvd_mul.mp hd with h|h
    · exact ⟨P, (Ideal.prime_iff_isPrime hp.ne_zero).mp hp,
        h, dvd_trans (dvd_mul_right ..) hn⟩
    · exact ih h (dvd_trans (dvd_mul_left ..) hn)

include s in
private lemma norm29 :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.absNorm = 29 := by
  have hx : (Ideal.span {s.t-1}).absNorm = 116 := by rw [absNorm, s.size_t_sub_one]
  obtain ⟨P, hp, h₁, h₂⟩ := exists_factor _ (by rw [hx]; decide) hx.dvd
  have hm : (4:𝓞 L) * 29 ∈ P := by
    rw [show (4:𝓞 L) * 29 = (116:ℕ) by norm_num]
    exact P.mem_of_dvd (Nat.cast_dvd_cast h₂) (Ideal.absNorm_mem _)
  rcases hp.mem_or_mem hm with h|h
  · exact (by decide : ¬ 29 ∣ 4 ^ 8) (dvd_trans h₁ (s.over_nat 4 (by simpa))) |>.elim
  exact ⟨P, hp, Nat.dvd_antisymm (Nat.dvd_gcd h₂ (s.over_nat 29 (by simpa))) h₁⟩

include s in
lemma no_mu (x : L) (hx : x ^ 5 = 1) : x = 1 := by
  obtain ⟨P, hp, he⟩ := s.norm29
  have hn : P.absNorm ≠ 0 := by omega
  have : P.IsMaximal := hp.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp hn)
  have : Finite (𝓞 L ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp hn
  let := Ideal.Quotient.field P
  let := Fintype.ofFinite (𝓞 L ⧸ P)
  let f := Ideal.Quotient.mk P
  let y : 𝓞 L := ⟨x, IsIntegral.of_pow (n:=5) (by decide) (by rw [hx]; exact isIntegral_one)⟩
  have hy : y ^ 5 = 1 := Subtype.ext hx
  have h1 : f y = 1 := by
    have hc : Fintype.card (𝓞 L ⧸ P) = 29 := by rw [← Nat.card_eq_fintype_card]; exact he
    have hf : f y ^ 5 = 1 := by rw [← map_pow, hy, map_one]
    have hg := FiniteField.pow_card_sub_one_eq_one (f y) (by intro e; simp [e] at hf)
    rw [hc] at hg
    have h : f y ^ 56 = 1 := by rw [show (56:ℕ) = (29-1) * 2 by decide, pow_mul, hg, one_pow]
    rwa [show (56:ℕ) = 5 * 11+1 by decide, pow_succ, pow_mul, hf, one_pow, one_mul] at h
  have hz : (y-1) * (y ^ 4+y ^ 3+y ^ 2+y+1) = 0 := by linear_combination hy
  rcases mul_eq_zero.mp hz with h|h
  · exact congrArg (fun z : 𝓞 L => (z:L)) (sub_eq_zero.mp h)
  · have h5 : ((5:ℕ):𝓞 L) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change f _ = _
      have := congrArg f h
      rw [map_natCast]
      norm_num [h1] at this ⊢
      exact this
    have := s.over_nat 5 h5
    rw [he] at this
    contradiction

def turn : Ideal (𝓞 L) ≃o Ideal (𝓞 L) := s.r.idealComapOrderIso.symm

lemma turn_mem (x : 𝓞 L) : s.r x ∈ s.turn P ↔ x ∈ P := Ideal.apply_mem_of_equiv_iff

lemma turn_mul (I J) : s.turn (I * J) = s.turn I * s.turn J := Ideal.map_mul ..

lemma turn_span (x : 𝓞 L) : s.turn (Ideal.span {x}) = Ideal.span {s.r x} := by
  simp [turn, Ideal.map_span]

lemma period_turn (I) : s.turn (s.turn (s.turn (s.turn I))) = I :=
  Ideal.ext fun x => by
    conv_lhs => rw [← s.rperiod x]
    simp [turn_mem]

private lemma fixed_aux (hp : P.IsPrime) (hn : P ≠ ⊥)
    (p : ℕ) (hp' : p.Prime) (h : (p : 𝓞 L) ∈ P) (x : 𝓞 L)
    (always : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (p : 𝓞 L) ∈ Q → x ∈ Q)
    (small : ¬ p ^ 4 ∣ size x) :
    s.turn (s.turn P) = P := by
  by_contra hf
  let Q (i : Fin 4) := s.turn^[i.val] P
  have hq (i : ℕ) : (s.turn^[i] P).IsMaximal ∧ (p : 𝓞 L) ∈ s.turn^[i] P := by
    induction i with
    | zero => exact ⟨hp.isMaximal hn, h⟩
    | succ i hi =>
      rw [Function.iterate_succ_apply']
      exact ⟨(Ideal.isMaximal_map_iff_of_bijective _ s.r.bijective).mpr hi.1,
        by simpa using (s.turn_mem _).mpr hi.2⟩
  have hqm (i) : (Q i).IsMaximal := (hq i).1
  have per : Function.minimalPeriod s.turn P = 4 := by
    have h₄ : Function.minimalPeriod s.turn P ∣ 4 :=
      Function.IsPeriodicPt.minimalPeriod_dvd (s.period_turn P)
    have h₂ : ¬Function.minimalPeriod s.turn P ∣ 2 :=
      fun h' => hf (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h')
    have b := Nat.le_of_dvd (by decide) h₄
    interval_cases Function.minimalPeriod s.turn P <;> omega
  have inj : Function.Injective Q := by
    intro i j e
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [per]; exact i.isLt) (by rw [per]; exact j.isLt)).mp e)
  have d : ∏ i, Q i ∣ Ideal.span {x} := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Ideal.isCoprime_of_isMaximal (inj.ne hij)
    · intro i _
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact always _ (hqm i).isPrime (hq i).2
  replace d := map_dvd Ideal.absNorm d
  rw [absNorm, map_prod] at d
  have d' : ∏ _ : Fin 4, p ∣ ∏ i, (Q i).absNorm := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    obtain ⟨k, _, e⟩ := (Nat.dvd_prime_pow hp').mp (s.over_nat p (hq i).2)
    cases k with
    | zero => exact ((hqm i).ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using e))).elim
    | succ k => rw [e, pow_succ]; exact dvd_mul_left ..
  exact small (by simpa using dvd_trans d' d)

lemma fixed (hp : P.IsPrime) (hn : P ≠ ⊥) (h : 10 ∈ P) :
    s.turn (s.turn P) = P := by
  rw [show (10 : 𝓞 L) = 2 * 5 by norm_num] at h
  rcases hp.mem_or_mem h with h|h
  · apply s.fixed_aux hp hn 2 Nat.prime_two (by simpa) (s.t-1)
    · intro Q hQ he
      push_cast at he
      apply hQ.mem_of_pow_mem 4
      rw [show (s.t-1) ^ 4 = 2 * (3 + 5 * s.i - 2 * s.t ^ 3 + 3 * s.t ^ 2 - 2 * s.t) by
        linear_combination s.fourth]
      exact Q.mul_mem_right _ he
    · rw [s.size_t_sub_one]; decide
  · apply s.fixed_aux hp hn 5 (by decide) (by simpa) s.t
    · intro Q hQ he
      push_cast at he
      apply hQ.mem_of_pow_mem 4
      rw [s.fourth, show 5 + 10 * s.i = 5 * (1+2 * s.i) by ring]
      exact Q.mul_mem_right _ he
    · rw [s.size_t]; decide

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Arith.Frame
