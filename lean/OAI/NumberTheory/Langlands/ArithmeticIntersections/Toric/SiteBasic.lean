module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Basic lemmas about sites
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

local notation "K" => AlgClosure ℚ

namespace DyadRoot

theorem grid_mono : Monotone grid :=
  fun _ _ h _ hx ↦ rootsOfUnity_le_of_dvd (pow_dvd_pow 2 h) hx

@[simp]
theorem card_grid (m : ℕ) : Nat.card (grid m) = 2 ^ m := by
  have h : rootsOfUnity (2 ^ m) K ≤ dyadRoots := fun _ hx ↦ ⟨m, hx⟩
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K _)

instance (m : ℕ) : Finite (grid m) :=
  Nat.finite_of_card_ne_zero (by rw [card_grid]; positivity)

theorem mem_grid_iff {ζ : DyadRoot} {m : ℕ} :
    ζ ∈ grid m ↔ eval ζ ^ (2 ^ m : ℕ) = 1 := by
  rw [mem_grid, ← map_pow, ← map_one eval, eval_injective.eq_iff]

@[simp]
theorem galois_mem_grid (σ : K ≃ₐ[ℚ] K) {ζ : DyadRoot} {m : ℕ} :
    galois σ ζ ∈ grid m ↔ ζ ∈ grid m := by
  simp only [mem_grid_iff, eval_galois, ← map_pow]
  exact map_eq_one_iff σ σ.injective

instance : Infinite DyadRoot := by
  refine ⟨fun h ↦ ?_⟩
  let m := Nat.card DyadRoot
  have e := Nat.card_le_card_of_injective ((↑) : grid m → DyadRoot) Subtype.val_injective
  rw [card_grid] at e
  exact not_lt.mpr e (Nat.lt_two_pow_self)

instance : Countable DyadRoot := by
  let f : (Σ m, grid m) → DyadRoot := fun ⟨_, z⟩ ↦ z
  exact Function.Surjective.countable (f := f) fun z ↦ by
    obtain ⟨m, hm⟩ := exists_mem_grid z
    exact ⟨⟨m, z, hm⟩, rfl⟩

end DyadRoot

namespace Site

private theorem unit_ne_zero (q : {r : ℚ // 0 < r}) (ζ : DyadRoot) :
    (q.val : K) * DyadRoot.eval ζ ≠ 0 :=
  mul_ne_zero (by exact_mod_cast q.property.ne') (DyadRoot.eval_ne_zero ζ)

theorem value_injective : Function.Injective value := by
  rintro (_|_|⟨q, ζ⟩) (_|_|⟨r, η⟩) h <;> simp only [value, Option.some.injEq] at h
  · rfl
  · contradiction
  · exact (unit_ne_zero _ _ h.symm).elim
  · contradiction
  · rfl
  · contradiction
  · exact (unit_ne_zero _ _ h).elim
  · contradiction
  obtain ⟨m, hm⟩ := DyadRoot.exists_mem_grid ζ
  obtain ⟨n, hn⟩ := DyadRoot.exists_mem_grid η
  have e := congrArg (· ^ (2 ^ max m n : ℕ)) h
  rw [mul_pow, mul_pow, DyadRoot.mem_grid_iff.mp (DyadRoot.grid_mono (le_max_left m n) hm),
    DyadRoot.mem_grid_iff.mp (DyadRoot.grid_mono (le_max_right m n) hn), mul_one, mul_one] at e
  have eQ : q.val ^ (2 ^ max m n : ℕ) = r.val ^ (2 ^ max m n : ℕ) := by exact_mod_cast e
  have : q = r :=
    Subtype.ext ((pow_left_inj₀ q.property.le r.property.le (by positivity)).mp eQ)
  subst r
  exact congrArg (unit q) (DyadRoot.eval_injective
    (mul_left_cancel₀ (by exact_mod_cast q.property.ne' : (q.val : K) ≠ 0) h))


instance : Countable Site :=
  (show Function.Surjective (fun
    | none => infinity
    | some none => origin
    | some (some (q, ζ)) => unit q ζ) from fun
      | origin => ⟨some none, rfl⟩
      | infinity => ⟨none, rfl⟩
      | unit q ζ => ⟨some (some (q, ζ)), rfl⟩).countable

@[simp]
theorem den_eq_zero (P : Site) : P.den = 0 ↔ P = infinity := by
  cases P
  · simp [den]
  · simp [den]
  · simp [den]

theorem den_ne_zero {P : Site} (h : P ≠ infinity) : P.den ≠ 0 := mt (den_eq_zero _).mp h

theorem value_eq {P : Site} (h : P ≠ infinity) :
    P.value = some (P.num / P.den) := by
  cases P with
  | origin => simp [num, den, value]
  | infinity => exact False.elim (h rfl)
  | unit q ζ =>
    simp only [num, den, value, Option.some.injEq]
    rw [mul_div_right_comm, Rat.cast_def]

theorem det_self (P : Site) : P.det P = 0 := sub_self _

@[simp]
theorem det_eq_zero (P Q : Site) : P.det Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, det_self]⟩
  by_cases hP : P = infinity
  · subst P
    change 1 * Q.den - Q.num * 0 = 0 at h
    symm
    simpa using h
  by_cases hQ : Q = infinity
  · subst Q
    change P.num * 0 - 1 * P.den = 0 at h
    simpa using h
  apply value_injective
  rw [value_eq hP, value_eq hQ, Option.some.injEq,
    div_eq_div_iff (den_ne_zero hP) (den_ne_zero hQ)]
  exact sub_eq_zero.mp h

@[simp]
theorem value_ofDyad (ζ : DyadRoot) :
    (ofDyad ζ).value = some (DyadRoot.eval ζ) := by simp [value, ofDyad]

theorem ofDyad_injective : Function.Injective ofDyad := by
  intro _ _ h
  simpa only [value_ofDyad, Option.some.injEq, DyadRoot.eval_injective.eq_iff]
    using congrArg value h

instance : Infinite Site := Infinite.of_injective _ ofDyad_injective

@[simp]
theorem value_ofRat (q : ℚ) : (ofRat q).value = some (q : K) := by
  unfold ofRat
  split
  · simp [value]
  split
  · simp [value]
  next h₁ h₂ =>
    have : q = 0 := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    subst q
    simp [value]

theorem ofRat_injective : Function.Injective ofRat := by
  intro _ _ h
  simpa using congrArg value h

@[simp]
theorem num_ofRat (q : ℚ) : (ofRat q).num = q.num := by
  unfold ofRat
  split
  · simp [num]
  split
  · simp [num]
  next h₁ h₂ =>
    have : q = 0 := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    subst q
    simp [num]

@[simp]
theorem den_ofRat (q : ℚ) : (ofRat q).den = q.den := by
  unfold ofRat
  split
  · simp [den]
  split
  · simp [den]
  next h₁ h₂ =>
    have : q = 0 := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    subst q
    simp [den]

theorem height_nonneg (P : Site) : 0 ≤ P.height := by
  cases P with
  | origin | infinity => exact le_refl _
  | unit q ζ =>
    refine Real.log_nonneg (le_max_of_le_right ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr q.val.den_ne_zero

@[simp]
theorem height_ofDyad (ζ : DyadRoot) : (ofDyad ζ).height = 0 := by
  simp [ofDyad, height]

theorem height_ofRat (q : ℚ) :
    (ofRat q).height = Real.log (max |(q.num : ℝ)| q.den) := by
  unfold ofRat
  split
  next h =>
    have h' : 0 < (q.num : ℝ) := by exact_mod_cast Rat.num_pos.mpr h
    simp [height, abs_of_pos h']
  split
  next h =>
    have h' : (q.num : ℝ) < 0 := by exact_mod_cast Rat.num_neg.mpr h
    simp [height, abs_of_neg h']
  next h₁ h₂ =>
    have : q = 0 := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    subst q
    simp [height]

@[simp]
theorem height_rotate (P : Site) (ζ : DyadRoot) : (P.rotate ζ).height = P.height := by
  cases P <;> rfl

@[simp]
theorem height_galois (P : Site) (σ : K ≃ₐ[ℚ] K) : (P.galois σ).height = P.height := by
  cases P <;> rfl

theorem value_rotate (P : Site) (ζ : DyadRoot) :
    (P.rotate ζ).value = P.value.map (DyadRoot.eval ζ * ·) := by
  cases P <;> simp [rotate, value, mul_left_comm]

@[simp]
theorem num_galois (P : Site) (σ : K ≃ₐ[ℚ] K) : (P.galois σ).num = σ P.num := by
  cases P <;> simp [num, galois]

theorem den_galois (P : Site) (σ : K ≃ₐ[ℚ] K) : (P.galois σ).den = σ P.den := by
  cases P <;> simp [den, galois]

theorem det_galois (P Q : Site) (σ : K ≃ₐ[ℚ] K) :
    (P.galois σ).det (Q.galois σ) = σ (P.det Q) := by
  simp [det, den_galois]

theorem value_galois (P : Site) (σ : K ≃ₐ[ℚ] K) :
    (P.galois σ).value = P.value.map σ := by
  cases P <;> simp [value, galois]

theorem galois_mul (P : Site) (σ τ : K ≃ₐ[ℚ] K) :
    P.galois (σ * τ) = (P.galois τ).galois σ := by
  apply value_injective
  rw [value_galois, value_galois, value_galois]
  cases P.value <;> rfl

@[simp]
theorem galois_one (P : Site) : P.galois 1 = P := by
  apply value_injective
  rw [value_galois]
  cases P.value <;> rfl

theorem rotate_mul (P : Site) (ζ η : DyadRoot) :
    P.rotate (ζ * η) = (P.rotate η).rotate ζ := by
  cases P <;> simp [rotate, mul_assoc]

@[simp]
theorem rotate_one (P : Site) : P.rotate 1 = P := by
  cases P <;> simp [rotate]

end Site

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
