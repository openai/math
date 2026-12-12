module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main

/-!
# Standard natural numbers

In worlds of the Nonstandard API.

In particular:
* `standard_fixed` : at any fixed natural n,
  in sufficiently good worlds, its internal symbol denotes a
  standard natural.
* `standard_pow` : in sufficiently good worlds, power with
  standard base and exponent is standard.

Most other lemmas already work with just the `Arith` snapshot.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

section

variable [M : World]

@[expose] def Standard (n : ★ ℕ) : Prop := ∃ m : ℕ, (m : ★ ℕ) = n

theorem standard_natCast (m : ℕ) : Standard (m : ★ ℕ) := ⟨m,rfl⟩

variable [Arith M] {x y : ★ ℕ}

theorem standard_zero : Standard 0 := ⟨0, Nat.cast_zero⟩

theorem standard_one : Standard 1 := ⟨1, Nat.cast_one⟩

omit [Arith M] in
theorem standard_ofNat (n : ℕ) [n.AtLeastTwo] : Standard ofNat(n) :=
  ⟨n, Nat.cast_ofNat⟩

theorem Standard.add (hx : Standard x) (hy : Standard y) : Standard (x + y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n, Nat.cast_add ..⟩

theorem Standard.mul (hx : Standard x) (hy : Standard y) : Standard (x * y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n, Nat.cast_mul ..⟩

theorem Standard.pow (hx : Standard x) (n : ℕ) : Standard (x ^ n) := by
  obtain ⟨m,rfl⟩ := hx
  exact ⟨m^n, Nat.cast_pow ..⟩

theorem Standard.max (hx : Standard x) (hy : Standard y) : Standard (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Standard.of_le (hy : Standard y) (le : x ≤ y) : Standard x := by
  obtain ⟨n,rfl⟩ := hy
  induction n with
  | zero =>
    rw [Nat.cast_zero, nonpos_iff_eq_zero] at le
    exact le.symm ▸ standard_zero
  | succ n ih =>
    rcases le.eq_or_lt with e|l
    · exact ⟨_, e.symm⟩
    · apply ih
      rw [Nat.cast_succ, NumFacts.discN] at l
      exact le_of_add_le_add_right l

theorem standard_iff : Standard x ↔ ∃ n : ℕ, x ≤ n :=
  ⟨by rintro ⟨n,rfl⟩; exact ⟨_,le_rfl⟩,
   by rintro ⟨n,h⟩; exact (standard_natCast n).of_le h⟩

theorem Standard.sub (hx : Standard x) (y : ★ ℕ) : Standard (x - y) :=
  hx.of_le tsub_le_self

theorem Standard.finite_Iic (hx : Standard x) : (Set.Iic x).Finite := by
  obtain ⟨n,rfl⟩ := hx
  apply ((Set.finite_Iic n).image (fun m : ℕ => (m : ★ ℕ))).subset
  intro y hy
  obtain ⟨i,rfl⟩ := (standard_natCast n).of_le hy
  exact ⟨i, Nat.cast_le.mp (Set.mem_Iic.mp hy), rfl⟩

theorem Standard.lt_of_not (hx : Standard x) (hy : ¬ Standard y) : x < y :=
  lt_of_not_ge fun h => hy (hx.of_le h)

@[elab_as_elim] theorem Standard.induction {P : ★ ℕ → Prop} (h0 : P 0)
    (step : ∀ x, Standard x → P x → P (x+1)) (hx : Standard x) : P x := by
  obtain ⟨n,rfl⟩ := hx
  induction n with
  | zero => rwa [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ]; exact step _ (standard_natCast _) ih

@[elab_as_elim] theorem Standard.strong_induction {P : ★ ℕ → Prop}
    (step : ∀ x, Standard x → (∀ y < x, P y) → P x) (hx : Standard x) : P x := by
  obtain ⟨n,rfl⟩ := hx
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine step _ (standard_natCast _) (fun y hy => ?_)
    obtain ⟨m,rfl⟩ := (standard_natCast n).of_le hy.le
    exact ih m (Nat.cast_lt.mp hy)

end

theorem natCast_fixed (n : ℕ) : ∀ᵂ M, (n : ★ ℕ) = ☆n := by
  induction n with
  | zero =>
    eventually M =>
    transfer; rfl
  | succ n ih =>
    eventually M =>
    have h := ‡ih
    rw [Nat.cast_succ, h]
    transfer; rfl

theorem standard_fixed (n : ℕ) : ∀ᵂ M, Standard ☆n := by
  eventually M =>
  exact ⟨n, ‡(natCast_fixed n)⟩

theorem standard_pow : ∀ᵂ M, ∀ {x y : ★ ℕ}, Standard x → Standard y → Standard (x ^ y) := by
  eventually M =>
  rintro x y hx ⟨n,rfl⟩
  have h : x ^ (n : ★ ℕ) = x ^ n := by transfer; rfl
  rw [h]
  exact hx.pow n

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
