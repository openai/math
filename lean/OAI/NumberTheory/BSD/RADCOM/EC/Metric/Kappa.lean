module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
public import OAI.NumberTheory.BSD.RADCOM.Prime
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Uniform costs in elliptic metric bounds

`kCost r N` is a simple envelope used to specify a finite-support
bound for costs, multiplicative in a positive integer parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter

/-- Archimedean `N`; nonarchimedean `|N|⁻¹`. -/
def kCost : RP → ℕ → ℝ
  | none, n => n
  | some p, n => ‖(n : ℚ_[p.val])‖⁻¹

variable (r : RP) (n m : ℕ)

@[simp] theorem kCost_none : kCost none n = n := rfl

theorem kCost_some (p : Nat.Primes) : kCost (some p) n = ‖(n : ℚ_[p.val])‖⁻¹ := rfl

@[simp] theorem kCost_zero : kCost r 0 = 0 := by cases r <;> simp [kCost]
@[simp] theorem kCost_one : kCost r 1 = 1 := by cases r <;> simp [kCost]

theorem kCost_mul : kCost r (n*m) = kCost r n * kCost r m := by
  cases r <;> simp [kCost, norm_mul, mul_comm]

theorem kCost_pow : kCost r (n^m) = kCost r n ^ m := by
  cases r <;> simp [kCost, norm_pow, inv_pow]

theorem kCost_nonneg : 0 ≤ kCost r n := by cases r <;> unfold kCost <;> positivity

theorem kCost_le : kCost r n ≤ n := by
  rcases n.eq_zero_or_pos with h | h
  · simp [h]
  cases r with
  | none => exact le_refl _
  | some p =>
    rw [kCost_some, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr h.ne'),
      zpow_neg, inv_inv, Padic.valuation_natCast, zpow_natCast]
    exact_mod_cast Nat.le_of_dvd h (pow_padicValNat_dvd (p := p.val))

variable {n m}

theorem one_le_kCost (hn : 0 < n) : 1 ≤ kCost r n := by
  cases r with
  | none => rw [kCost_none]; exact_mod_cast hn
  | some p =>
    rw [kCost_some, one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn.ne'))]
    simpa using Padic.norm_int_le_one (p := p.val) n

theorem kCost_pos (hn : 0 < n) : 0 < kCost r n := zero_lt_one.trans_le (one_le_kCost _ hn)

theorem kCost_mono (hm : 0 < m) (h : n ∣ m) : kCost r n ≤ kCost r m := by
  obtain ⟨k,rfl⟩ := h
  rw [kCost_mul]
  exact le_mul_of_one_le_right (kCost_nonneg ..) (one_le_kCost _ (Nat.pos_of_mul_pos_left hm))

theorem kCost_cofinite (hn : 0 < n) :
    ∀ᶠ p in cofinite, kCost (some p) n = 1 := by
  filter_upwards [OAI.NumberTheory.RankCircuits.cofinite_nat_unit hn.ne'] with p h
  rw [OAI.NumberTheory.RankCircuits.cp_norm_nat] at h
  rw [kCost_some, h, inv_one]

theorem kCost_p (p : Nat.Primes) : kCost (some p) p.val = p.val := by
  rw [kCost_some, Padic.norm_p, inv_inv]

theorem lt_kCost (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x < kCost r n := by
  cases r with
  | none =>
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact ⟨n+1,by omega, hn.trans (by rw [kCost_none]; exact_mod_cast Nat.lt_succ_self n)⟩
  | some p =>
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt x hp
    exact ⟨p.val^m, pow_pos p.prop.pos _, by rw [kCost_pow, kCost_p]; exact hm⟩

/-- Package a family of finite-support bounds. -/
theorem exists_le_kCost {ι : RP → Sort*} (f : (r : RP) → ι r → ℝ)
    (hb : ∀ r, ∃ x : ℝ, ∀ i, f r i ≤ x)
    (hs : ∀ᶠ p in cofinite, ∀ i, f (some p) i ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ r i, f r i ≤ kCost r n := by
  classical
  have h (r : RP) : ∀ᶠ m : ℕ in atTop, ∀ i, f r i ≤ kCost r m.factorial := by
    obtain ⟨x,hx⟩ := hb r
    obtain ⟨n,hn,hx'⟩ := lt_kCost r x
    filter_upwards [eventually_ge_atTop n] with m hm i
    exact (hx i).trans (hx'.le.trans
      (kCost_mono _ m.factorial_pos (Nat.dvd_factorial hn hm)))
  let S := {p | ¬∀ i, f (some p) i ≤ 1}
  have hS : S.Finite := eventually_cofinite.mp hs
  have h' : ∀ᶠ m : ℕ in atTop, ∀ p ∈ S, ∀ i, f (some p) i ≤ kCost (some p) m.factorial :=
    (eventually_all_finite hS).mpr fun _ _ => h _
  obtain ⟨m,h₁,h₂⟩ := ((h none).and h').exists
  refine ⟨m.factorial, m.factorial_pos, ?_⟩
  rintro (_|p)
  · exact h₁
  · by_cases hp : ∀ i, f (some p) i ≤ 1
    · exact fun i => (hp i).trans (one_le_kCost _ m.factorial_pos)
    · exact h₂ p hp

/-- Archimedean cost factor, replaced with one at finite places. -/
def archLoss (r : RP) (x : ℝ) : ℝ := if r = none then x else 1

@[simp] theorem archLoss_none (x : ℝ) : archLoss none x = x := ite_eq_left rfl

@[simp] theorem archLoss_some (p : Nat.Primes) (x : ℝ) :
    archLoss (some p) x = 1 := ite_eq_right (by simp)

@[simp] theorem archLoss_one : archLoss r 1 = 1 := by cases r <;> simp

theorem archLoss_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ archLoss r x := by
  cases r <;> simp [hx]

theorem archLoss_pos {x : ℝ} (hx : 0 < x) : 0 < archLoss r x := by
  cases r <;> simp [hx]

theorem archLoss_mono : Monotone (archLoss r) := by
  intro x y h
  cases r <;> simp [h]

theorem one_le_archLoss {x : ℝ} (hx : 1 ≤ x) : 1 ≤ archLoss r x := by
  simpa using archLoss_mono r hx

theorem archLoss_le {x : ℝ} (hx : 1 ≤ x) : archLoss r x ≤ x := by cases r <;> simp [hx]

theorem archLoss_mul (x y : ℝ) :
    archLoss r (x*y) = archLoss r x * archLoss r y := by cases r <;> simp

theorem archLoss_pow (x : ℝ) (n : ℕ) :
    archLoss r (x^n) = archLoss r x ^ n := by cases r <;> simp

theorem archLoss_le_kCost (hn : 0 < n) : archLoss r n ≤ kCost r n := by
  cases r <;> simp [one_le_kCost _ hn]

namespace AV

variable {r} {p : Nat.Primes} {K : Type*} [Field K]

theorem nonarch (v : AV K (some p)) : IsNonarchimedean v.abs := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  intro x y
  rw [hσ, map_add, hσ, hσ]
  exact PadicComplex.isNonarchimedean ..

theorem add_le (v : AV K r) (x y : K) :
    v.abs (x+y) ≤ archLoss r 2 * max (v.abs x) (v.abs y) := by
  cases r with
  | none =>
    rw [archLoss_none, two_mul]
    exact (v.abs.add_le _ _).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | some p =>
    rw [archLoss_some, one_mul]
    exact v.nonarch x y

theorem sub_le (v : AV K r) (x y : K) :
    v.abs (x-y) ≤ archLoss r 2 * max (v.abs x) (v.abs y) := by
  simpa [sub_eq_add_neg] using v.add_le x (-y)

theorem sum_le (v : AV K r) {ι : Type*} (s : Finset ι) {f : ι → K} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v.abs (f i) ≤ B) :
    v.abs (∑ i ∈ s, f i) ≤ archLoss r s.card * B := by
  cases r with
  | none =>
    obtain ⟨σ,hσ⟩ := v.isEmb
    simp_rw [hσ] at h ⊢
    rw [map_sum, archLoss_none]
    simpa using norm_sum_le_of_le s (n := fun _ => B) h
  | some p =>
    rw [archLoss_some, one_mul]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa
    exact (v.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

section
variable (v : AV K none)

theorem nat_none (n : ℕ) : v.abs n = n := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_natCast]
  change ‖(n : ℂ)‖ = _
  simp

theorem int_none (z : ℤ) : v.abs z = |(z : ℝ)| := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_intCast]
  change ‖(z : ℂ)‖ = _
  simp

theorem rat_none [CharZero K] (q : ℚ) : v.abs q = |(q : ℝ)| := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_ratCast]
  change ‖(q : ℂ)‖ = _
  simp

end

section
variable (v : AV K (some p))

theorem nat_some (n : ℕ) : v.abs n = ‖(n : ℚ_[p.val])‖ := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_natCast]
  exact OAI.NumberTheory.RankCircuits.cp_norm_nat ..

theorem int_some (z : ℤ) : v.abs z = ‖(z : ℚ_[p.val])‖ := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_intCast]
  exact OAI.NumberTheory.RankCircuits.cp_norm_int ..

theorem rat_some [CharZero K] (q : ℚ) : v.abs q = ‖(q : ℚ_[p.val])‖ := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ, map_ratCast]
  exact OAI.NumberTheory.RankCircuits.cp_norm_rat ..

theorem nat_unit (n : ℕ) : v.abs n = 1 ↔ ¬ p.val ∣ n := by
  rw [v.nat_some, ← OAI.NumberTheory.RankCircuits.cp_norm_nat]
  exact OAI.NumberTheory.RankCircuits.cp_norm_nat_unit

theorem int_unit (z : ℤ) : v.abs z = 1 ↔ ¬ (p.val : ℤ) ∣ z := by
  rw [v.int_some, ← OAI.NumberTheory.RankCircuits.cp_norm_int]
  exact OAI.NumberTheory.RankCircuits.cp_norm_int_unit

theorem nat_le_one (n : ℕ) : v.abs n ≤ 1 := v.nonarch.apply_natCast_le_one (by simp) (map_one _)

theorem int_le_one (z : ℤ) : v.abs z ≤ 1 := v.nonarch.apply_intCast_le_one (by simp) (map_one _) v.abs.map_neg

theorem kCost_eq (n : ℕ) : kCost (some p) n = (v.abs n)⁻¹ := by rw [kCost_some, v.nat_some]

theorem abs_p : v.abs p.val = (p.val : ℝ)⁻¹ := by rw [v.nat_some, Padic.norm_p]

end

theorem nat_le (v : AV K r) (n : ℕ) : v.abs n ≤ archLoss r n := by
  cases r
  · rw [archLoss_none, v.nat_none]
  · rw [archLoss_some]; exact v.nat_le_one _

theorem int_le (v : AV K r) (z : ℤ) : v.abs z ≤ archLoss r |(z : ℝ)| := by
  cases r
  · rw [archLoss_none, v.int_none]
  · rw [archLoss_some]; exact v.int_le_one _

theorem integral_le_one (v : AV K (some p)) {x : K} (h : IsIntegral ℤ x) :
    v.abs x ≤ 1 := by
  obtain ⟨σ,hσ⟩ := v.isEmb
  rw [hσ]
  exact OAI.NumberTheory.RankCircuits.finEmb_norm_le_one σ ⟨x,h⟩

variable [NumberField K]

theorem integral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ p (v : AV K (some p)), v.abs x ≤ 1 := by
  refine ⟨fun h _ v => v.integral_le_one h, fun h => ?_⟩
  exact OAI.NumberTheory.RankCircuits.integral_of_fin fun p σ => h p (Emb.av σ)

theorem exists_le_kCost (x : K) :
    ∃ n, 0 < n ∧ ∀ r (v : AV K r), v.abs x ≤ kCost r n := by
  apply OAI.NumberTheory.BSD.RADCOM.exists_le_kCost
  · intro r
    obtain ⟨v,h⟩ := Finite.exists_max fun v : AV K r => v.abs x
    exact ⟨_,h⟩
  · have h := OAI.NumberTheory.RankCircuits.cofinite_abs_le_one x
    rw [OAI.NumberTheory.RankCircuits.cofinite_place, OAI.NumberTheory.RankCircuits.cofinite_finPlace] at h
    filter_upwards [h] with p hp v
    obtain ⟨σ,rfl⟩ := Emb.av_surjective v
    have hs := hp σ
    rw [OAI.NumberTheory.RankCircuits.Place.fin_abs] at hs
    rw [Emb.abs_av]
    exact hs

end AV

namespace Abs

theorem exists_le_kCost (x : KB) :
    ∃ n, 0 < n ∧ ∀ r (v : Abs r), v.abs x ≤ kCost r n := by
  obtain ⟨F,hx⟩ := NF.exists_mem x
  obtain ⟨n,hn,h⟩ := AV.exists_le_kCost (⟨x,hx⟩ : F)
  exact ⟨n,hn,fun _ v => h _ (v.restr F)⟩

theorem cofinite_le_one (x : KB) :
    ∀ᶠ p in cofinite, ∀ v : Abs (some p), v.abs x ≤ 1 := by
  obtain ⟨n,hn,h⟩ := exists_le_kCost x
  filter_upwards [kCost_cofinite hn] with _ hp v
  exact (h _ v).trans_eq hp

theorem cofinite_eq_one {x : KB} (hx : x ≠ 0) :
    ∀ᶠ p in cofinite, ∀ v : Abs (some p), v.abs x = 1 := by
  filter_upwards [cofinite_le_one x, cofinite_le_one x⁻¹] with _ h h' v
  specialize h' v
  rw [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at h'
  exact (h v).antisymm h'

theorem integral_iff (x : KB) :
    IsIntegral ℤ x ↔ ∀ p (v : Abs (some p)), v.abs x ≤ 1 := by
  refine ⟨fun h _ v => v.integral_le_one h, fun h => ?_⟩
  obtain ⟨F,hx⟩ := NF.exists_mem x
  have hi : IsIntegral ℤ (⟨x,hx⟩ : F) :=
    (AV.integral_iff _).mpr fun p v => by rw [← v.abs_lift]; exact h _ _
  exact hi.map (algebraMap F KB).toIntAlgHom

end Abs
end OAI.NumberTheory.BSD.RADCOM
