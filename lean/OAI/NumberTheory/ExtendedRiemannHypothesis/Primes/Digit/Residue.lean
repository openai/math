module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic

/-!
# Digit reductions

* The residue field is `ZMod P.q`.
* Reduction at one precision can be truncated to any earlier precision.
* Each new layer is an additive copy of the residue field by multiplication
  by the corresponding `β`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma surjective_red (j) : Function.Surjective (P.red j) :=
  fun x => ⟨_, P.red_rep j x⟩

lemma red_eq_zero {j} {x} : P.red j x = 0 ↔ P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red, ← P.span_β, Ideal.mem_span_singleton]

@[simp] lemma red_β (j) : P.red j (P.β j) = 0 := P.red_eq_zero.mpr (dvd_refl _)

/-! ### The residue field -/

@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]

lemma surjective_res : Function.Surjective P.res :=
  fun x => ⟨_, P.res_repOne x⟩

lemma res_eq_zero {x} : P.res x = 0 ↔ P.α ∣ x := by
  simp [res, α, P.red_eq_zero]

@[simp] lemma res_α : P.res P.α = 0 := P.res_eq_zero.mpr (dvd_refl _)

lemma ker_res : RingHom.ker P.res = P.p.asIdeal := by
  rw [← P.span_α]
  ext
  rw [RingHom.mem_ker, P.res_eq_zero, Ideal.mem_span_singleton]

/-- Residue-field isomorphism, matching `res`. -/
def equiv : 𝓞 K ⧸ P.p.asIdeal ≃+* ZMod P.q :=
  (Ideal.quotEquivOfEq P.ker_res.symm).trans
    (RingHom.quotientKerEquivOfSurjective P.surjective_res)

@[simp] lemma equiv_mk (x) : P.equiv (Ideal.Quotient.mk _ x) = P.res x := rfl

/-! ### Truncation -/

/-- Truncation ring hom to any lower precision. -/
def trunc {j n : ℕ} (hj : j ≤ n) : ZMod (P.q ^ n) →+* ZMod (P.q ^ j) :=
  ZMod.castHom (pow_dvd_pow P.q hj) _

lemma trunc_surjective {j n} (hj : j ≤ n) : Function.Surjective (P.trunc hj) :=
  ZMod.ringHom_surjective _

@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have d : P.β n ∣ k - x := P.red_eq_zero.mp (by rw [map_sub, map_intCast, hk, sub_self])
  have := P.red_eq_zero.mpr ((P.β_dvd_β hj).trans d)
  rw [map_sub, map_intCast] at this
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp this

@[simp] lemma trunc_trunc {i j n} (hi : i ≤ j) (hj : j ≤ n) (x) :
    P.trunc hi (P.trunc hj x) = P.trunc (hi.trans hj) x := by
  obtain ⟨x, rfl⟩ := P.surjective_red n x
  simp

/-! ### Layers -/

lemma red_β_mul_eq_zero {j} {x} : P.red (j + 1) (P.β j * x) = 0 ↔ P.res x = 0 := by
  rw [P.red_eq_zero, P.res_eq_zero,
    ← mul_dvd_mul_iff_left (c := x) (P.β_ne_zero j)]
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton, P.span_β, P.span_β, P.span_α, pow_succ]

lemma red_β_mul_eq {j} {x y} :
    P.red (j + 1) (P.β j * x) = P.red (j + 1) (P.β j * y) ↔ P.res x = P.res y := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, P.red_β_mul_eq_zero, map_sub, sub_eq_zero]

/-- Embed a fresh digit as the `j`th place using `β j`. -/
def layer (j : ℕ) : ZMod P.q →+ ZMod (P.q ^ (j + 1)) where
  toFun x := P.red (j + 1) (P.β j * P.repOne x)
  map_zero' := by rw [P.red_β_mul_eq_zero, P.res_repOne]
  map_add' x y := by rw [← map_add, ← mul_add, P.red_β_mul_eq, map_add]; simp

lemma layer_res (j x) : P.layer j (P.res x) = P.red (j + 1) (P.β j * x) :=
  P.red_β_mul_eq.mpr (P.res_repOne _)

lemma layer_injective (j) : Function.Injective (P.layer j) := by
  intro x y h
  have := P.red_β_mul_eq.mp h
  rwa [P.res_repOne, P.res_repOne] at this

lemma layer_exact (j) : Function.Exact (P.layer j) (P.trunc (Nat.le_succ j)) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := P.surjective_red _ y
    rw [P.trunc_red, P.red_eq_zero]
    rintro ⟨x, rfl⟩
    exact ⟨P.res x, P.layer_res j x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := P.surjective_res x
    rw [P.layer_res, P.trunc_red, map_mul, P.red_β, zero_mul]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
